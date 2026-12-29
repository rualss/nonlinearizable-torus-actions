# Affine varieties and torus actions · Аффинные многообразия и действия торов

[English volume (56 pages)](read-en.pdf) · [Русский сборник (63 страницы)](read-ru.pdf)

| Paper | English | Русский |
| --- | --- | --- |
| I | [Nonlinearizable torus actions of complexity two and three](I/en/main.pdf) · [TeX](I/en/main.tex) | [Нелинеаризуемые действия торов сложности два и три](I/ru/main.pdf) · [TeX](I/ru/main.tex) |
| IV | [What a cylinder remembers over a line](IV/en/main.pdf) · [TeX](IV/en/main.tex) | [Что сохраняет цилиндр над прямой](IV/ru/main.pdf) · [TeX](IV/ru/main.tex) |
| VIIa | [Common invariants and the choice of a cylinder variable](VIIa/en/main.pdf) · [TeX](VIIa/en/main.tex) | [Общие инварианты и выбор переменной цилиндра](VIIa/ru/main.pdf) · [TeX](VIIa/ru/main.tex) |

The volumes put the three main texts first, followed by their mathematical appendices. The individual papers keep each appendix with its paper. The identifiers I, IV and VIIa are retained for cross-references.

В сборниках сначала идут основные тексты трёх работ, а затем приложения. В отдельных файлах каждая статья помещена вместе со своим приложением. Для перекрёстных ссылок сохранены обозначения I, IV и VIIa.

## Reading guide · Как читать

**Russell cubic · Кубика Рассела** — [Paper I, §4, Theorem 4.1, pp. 5–13](I/en/main.pdf) · [Статья I, §4, теорема 4.1, с. 6–15](I/ru/main.pdf)

For the two main existence results, read I, §§1–4 and IV, §1 (pages 1–13 and 18–19 of the English volume). The comparison in I fixes the function $t$ and uses two free variables. The comparison in IV fixes $x$ and uses one. Paper I, §5 gives a separate construction on a fourfold.

Для двух основных теорем существования достаточно §§1–4 статьи I и §1 статьи IV (страницы 1–15 и 20–21 русского сборника). В статье I сравнение сохраняет функцию $t$ и использует две свободные переменные. В статье IV оно сохраняет $x$ и использует одну переменную. В §5 статьи I приведена отдельная конструкция на четырёхмерии.

| Start in the volume · Начало в сборнике | English | Русский |
| --- | ---: | ---: |
| I | 1 | 1 |
| IV | 18 | 20 |
| VIIa | 24 | 27 |
| I · Matrix corrections with three arguments / Поправки с тремя аргументами | 35 | 40 |
| IV · A direct change of exponent / Прямая замена показателя | 51 | 58 |
| VIIa · Direction schemes / Схемы направлений | 53 | 60 |

## Scope · Статус рукописей

These manuscripts give mathematical proofs based on [revision d93cbcde](https://github.com/rualss/nonlinearizable-torus-actions/tree/d93cbcde7266ea4421261533e1e294cb7cafc758), with revised arguments and some generalizations. The [Lean results and verification reports](../../README.md) specify the formal scope. In particular, the [threefold construction](../koras-russell/Actions.md) gives complexity two from dimension five. The independent [fourfold construction](../complexity-two/verification.md) is partially formalized. One stabilization of the Russell cubic remains undecided here.

Рукописи опираются на указанную ревизию и содержат переработанные доказательства и отдельные обобщения. Объём формальной проверки указан в [отчётах репозитория](../../README.md). Конструкция на трёхмерии даёт сложность два начиная с размерности пять. Независимая конструкция на четырёхмерии формализована частично. Вопрос об одной стабилизации кубики Рассела в этих работах остаётся открытым.

The earlier manuscripts on [complexity three](../torus.pdf) and [complexity two](../complexity-two/torus.pdf) and the [Koras–Russell proof guides](../koras-russell/README.md) remain available.

## Building one paper · Сборка отдельной статьи

Run LuaLaTeX with latexmk in the language directory. Each directory includes its own copy of `series.tex`. The sources use STIX Two Text, STIX Two Math, Libertinus Mono and Babel with English and Russian.

Запустите latexmk с LuaLaTeX в каталоге нужного языка. Файл `series.tex` включён в каждый каталог. Для сборки нужны шрифты STIX Two Text, STIX Two Math, Libertinus Mono и пакеты Babel для английского и русского языков.

```sh
cd paper/manuscripts/I/en
latexmk -norc -lualatex -halt-on-error -interaction=nonstopmode -no-shell-escape main.tex
```

For links between papers, preserve the directory layout or use a collected volume with internal links. Page numbers in the table count from the first page of the volume. Printed page numbers restart with each article.

Для переходов между статьями сохраните структуру каталогов или откройте сборник с внутренними ссылками. В таблице страницы считаются от начала файла сборника, а печатная нумерация начинается заново в каждой статье.
