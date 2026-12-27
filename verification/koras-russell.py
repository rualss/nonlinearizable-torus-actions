#!/usr/bin/env python3
"""Clean compilation, statement comparison and replay of the Koras–Russell library."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import tempfile

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
CONFIG = Path("verification/koras-russell.json")
REPORT = Path(".lake/verification/koras-russell")
STRICT = ["lean", "--trust=0", "-DwarningAsError=true"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CHECKERS = {"Lean default", "Lean paranoid", "nanoda", "lean4lean", "con-ron", "con-leche"}


def capture(args, **kw):
    try:
        return sp.check_output(args, text=True, **kw).strip()
    except sp.CalledProcessError as err:
        print(err.output)
        raise


def save(file, value):
    file.write_text(json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n")


def source(mod):
    return Path(*mod.split(".")).with_suffix(".lean")


def graph():
    """Compute the compiled closure from the two roots and reject unimported files."""
    deps, mathlib = {}, set()

    def visit(mod):
        if mod in deps:
            return
        deps[mod] = set()
        for name in re.findall(r"^(?:(?:public|meta|private) )*import (?:all )?([\w.]+)",
                               source(mod).read_text(), re.M):
            if source(name).is_file():
                deps[mod].add(name)
                visit(name)
            elif name.startswith("Mathlib."):
                mathlib.add(name)

    for mod in ("KorasRussell", "Statements"):
        visit(mod)
        for file in Path(mod).rglob("*.lean"):
            if ".".join(file.with_suffix("").parts) not in deps:
                raise RuntimeError(f"Unimported file {file}")
    return deps, sorted(mathlib)


def prepare(mathlib, skip_download):
    prefix = Path(capture(["lean", "--print-prefix"]))
    os.environ["PATH"] = str(prefix / "bin") + os.pathsep + os.environ["PATH"]
    if not skip_download:
        sp.run(["lake", "exe", "cache", "get", *mathlib], check=True)
    pkgs = Path(".lake/packages").resolve()
    for pkg in json.loads(Path("lake-manifest.json").read_text())["packages"]:
        loc = pkgs / pkg["name"]
        if capture(["git", "-C", loc, "rev-parse", "HEAD"]) != pkg["rev"]:
            raise RuntimeError(f"Dependency revision mismatch at {loc}")
        if capture(["git", "-C", loc, "status", "--porcelain", "--untracked-files=no"]):
            raise RuntimeError(f"Modified dependency at {loc}")
    return pkgs


def compile_all(deps, build, env, jobs):
    def compile_one(mod):
        out = build / source(mod)
        out.parent.mkdir(parents=True, exist_ok=True)
        sp.run([*STRICT, "-o", out.with_suffix(".olean"), "-i", out.with_suffix(".ilean"),
                source(mod)], check=True, env=env)
        print("OK", mod, flush=True)

    done = set()
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        while len(done) < len(deps):
            ready = [m for m in deps if m not in done and deps[m] <= done]
            if not ready:
                raise RuntimeError("Cyclic imports")
            list(pool.map(compile_one, ready))
            done.update(ready)
    sp.run([*STRICT, "verification/Presentations.lean"], env=env, check=True)


def inventory(mods, build, env, tmp, out):
    editor = set(capture([*STRICT, "--run", "verification/Inventory.lean",
                          *[(build / source(m)).with_suffix(".ilean") for m in mods]],
                         env=env).splitlines())
    compiled = capture([*STRICT, "--run", "verification/ModuleIndex.lean", *mods], env=env)
    names = {line.split("\t")[1] for line in compiled.splitlines()}
    if not editor or not names or editor - names:
        raise RuntimeError(f"Index disagreement {editor - names}")
    (out / "modules.tsv").write_text("\n".join(sorted(compiled.splitlines())) + "\n")
    public = sorted(x for x in editor if not x.startswith("_private."))
    queries = tmp / "Axioms.lean"
    queries.write_text("import KorasRussell\n" + "".join(f"#print axioms {n}\n" for n in public))
    printed = capture([*STRICT, queries], env=env).replace(",\n ", ", ")
    (out / "axioms.txt").write_text(printed + "\n")
    lines = printed.splitlines()
    if len(lines) != len(public):
        raise RuntimeError("Number of axiom reports differs from number of queries")
    for decl, line in zip(public, lines):
        if line == f"'{decl}' does not depend on any axioms":
            continue
        match = re.fullmatch(re.escape(f"'{decl}' depends on axioms: ") + r"\[([^]]*)\]", line)
        if not match or not set(match[1].split(", ")) <= ALLOWED:
            raise RuntimeError(line)
    return sorted(names), {"compiled": len(names), "editor": len(editor), "printed": len(public)}


def export_and_audit(names, tmp, out, env):
    index = tmp / "all"
    index.write_text("\n".join(names) + "\n")
    export = tmp / "export.ndjson"
    with export.open("wb") as stream:
        sp.run(["leanexport", "KorasRussell", "--", *names], env=env, stdout=stream, check=True)
    records = tmp / "records"
    with records.open("wb") as stream:
        sp.run(["grep", "-E", r'^\{"(in|axiom|inductive|def|thm|opaque|quot)":', export],
               env=dict(env, LC_ALL="C"), stdout=stream, check=True)
    with records.open("rb") as stream:
        audit = capture([*STRICT, "--run", "verification/Audit.lean", index], env=env, stdin=stream)
    print(audit, flush=True)
    (out / "audit.txt").write_text(audit + "\n")
    total = int(re.search(r"Declarations including dependencies: (\d+)", audit)[1])
    return export, total


def replay(export, tmp, out, local):
    nanoda = tmp / "nanoda.json"
    save(nanoda, {"use_stdin": False, "export_file_path": str(export),
                  "permitted_axioms": sorted(ALLOWED), "unpermitted_axiom_hard_error": True,
                  "num_threads": 4, "nat_extension": True, "string_extension": True})
    sp.run(["nanoda_bin", nanoda], check=True)
    flags = ["--paranoid", "--json"]
    if local:
        flags.append("--inadvisably-no-sandbox")
    for label, args in [("indexed", ["check", "--from-export", export]),
                        ("comparator", ["comparator", "--config", CONFIG])]:
        path = out / (label + ".json")
        print("Running", label, flush=True)
        with path.open("wb") as stream:
            result = sp.run(["lake", *args, *flags], stdout=stream)
        if result.returncode:
            print(path.read_text(), flush=True)
            result.check_returncode()
        data = json.loads(path.read_text())
        checks = data["report"]["kernel_reports"]
        if (data["judgement"] != "accepted" or data["sandboxed"] != (not local)
                or not CHECKERS <= checks.keys()
                or any(result["judgement"] != "success" for result in checks.values())):
            raise RuntimeError(f"Replay failure in {label}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernels", action="store_true", help="Run Comparator and six kernels")
    parser.add_argument("--local", action="store_true", help="Trusted local inputs without bwrap")
    parser.add_argument("--skip-download", action="store_true", help="Use prepared pinned packages")
    parser.add_argument("-j", type=int, default=4, help="Number of simultaneous elaborations")
    args = parser.parse_args()
    if args.local and not args.kernels:
        parser.error("--local applies only to --kernels")
    cfg = json.loads(CONFIG.read_text())
    if set(cfg["permitted_axioms"]) != ALLOWED or not cfg["theorem_names"]:
        raise RuntimeError("Malformed statement comparison configuration")
    deps, mathlib = graph()
    pkgs = prepare(mathlib, args.skip_download)
    REPORT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="kr-proof-") as directory:
        tmp = Path(directory)
        build, out = tmp / "modules", tmp / "reports"
        out.mkdir()
        paths = [build, *sorted(pkgs.glob("*/.lake/build/lib/lean"))]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
        compile_all(deps, build, env, args.j)
        mods = ["KorasRussell", *sorted(m for m in deps if m.startswith("KorasRussell."))]
        names, stats = inventory(mods, build, env, tmp, out)
        export, total = export_and_audit(names, tmp, out, env)
        if args.kernels:
            replay(export, tmp, out, args.local)
        files = [source(m) for m in deps] + [Path(p) for p in (
            "lean-toolchain", "lakefile.toml", "lake-manifest.json", "verification/ModuleIndex.lean",
            "verification/Inventory.lean", "verification/Audit.lean", "verification/Presentations.lean",
            "verification/koras-russell.py")] + [CONFIG]
        summary = {
            "lean": capture(["lean", "--version"]),
            "mathlib": capture(["git", "-C", pkgs / "mathlib", "rev-parse", "HEAD"]),
            "strict_flags": STRICT[1:], "solution_modules": len(mods),
            "strict_project_modules": len(deps), "declarations": stats,
            "including_dependencies": total, "permitted_axioms": sorted(ALLOWED),
            "kernels": sorted(CHECKERS) if args.kernels else [],
            "nanoda_hard_error_passed": args.kernels,
            "compared": cfg["theorem_names"] if args.kernels else [],
            "sha256": {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}}
        save(out / "summary.json", summary)
        if REPORT.exists():
            shutil.rmtree(REPORT)
        shutil.copytree(out, REPORT)
        print("Verified", stats, "Reports in", REPORT)


if __name__ == "__main__":
    main()
