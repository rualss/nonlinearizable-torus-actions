module

public import KorasRussell.Stabilization.Clear
public import KorasRussell.Approximation.Outer

/-!
# The localized completion and specialization of the two free variables

The completed base may be used directly, with no choice of formal
power-series coordinates. We use Hensel's lemma in the completion and
the intersection theorem in the earlier gluing library to recover
regular functions on the original ring.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable

open Approx MvPolynomial ComplexityTwo.Gluing

variable (k : Type*) [Field k] (n : ℕ)

abbrev Integral := Hat (KR.t k 2 n 2)
abbrev toIntegral : Base k n →ₐ[k] Integral k n := IsScalarTower.toAlgHom _ _ _
abbrev T : Integral k n := algebraMap (Base k n) (Integral k n) (KR.t k 2 n 2)
abbrev Laurent := Localization.Away (T k n)
def incl : Integral k n →ₐ[k] Laurent k n := IsScalarTower.toAlgHom k _ _

theorem complete : IsAdicComplete (Ideal.span {T k n}) (Integral k n) := by
  let I := Ideal.span {KR.t k 2 n 2}
  have h : IsAdicComplete I (Integral k n) := AdicCompletion.isAdicComplete
    (Submodule.fg_span_singleton _)
  have he := (IsAdicComplete.map_algebraMap_iff (S := Integral k n) I (Integral k n)).mpr h
  rwa [show I = Ideal.span {KR.t k 2 n 2} from rfl, Ideal.map_span, Set.image_singleton] at he

theorem henselian : HenselianRing (Integral k n) (Ideal.span {T k n}) := by
  have := complete k n
  infer_instance

def toLaurent : Puncture k n →ₐ[k] Laurent k n :=
  let _ : IsLocalization.Away (toIntegral k n (KR.t k 2 n 2)) (Laurent k n) :=
    (inferInstance : IsLocalization.Away (T k n) (Laurent k n))
  IsLocalization.Away.mapₐ _ _ (toIntegral k n) (KR.t k 2 n 2)

theorem toLaurent_ι (a : Base k n) :
    toLaurent k n (ι k n a) = incl k n (toIntegral k n a) := by
  change IsLocalization.Away.map (Puncture k n) (Laurent k n)
    (algebraMap (Base k n) (Integral k n)) (KR.t k 2 n 2)
    (algebraMap (Base k n) (Puncture k n) a) =
      algebraMap (Integral k n) (Laurent k n) (algebraMap (Base k n) (Integral k n) a)
  simp [IsLocalization.Away.map]

def atSection : OpenRing k n →ₐ[k] Puncture k n where
  __ := MvPolynomial.eval 0
  commutes' c := by
    change eval 0 (algebraMap k (OpenRing k n) c) = _
    rw [MvPolynomial.algebraMap_apply, eval_C]

def specialization : Evaluation k (OpenRing k n) (Laurent k n) where
  t := C (param k n)
  s := C (invParam k n)
  ts := param_unit_C k n
  f := (toLaurent k n).comp (atSection k n)

theorem specialization_apply (p : OpenRing k n) :
    (specialization k n).f p = toLaurent k n (eval 0 p) := rfl

theorem specialization_C (a : Base k n) :
    (specialization k n).f (C (ι k n a)) = incl k n (toIntegral k n a) := by
  rw [specialization_apply, eval_C, toLaurent_ι]

theorem specialization_param :
    (specialization k n).f (specialization k n).t = incl k n (T k n) :=
  specialization_C k n _

def filtration : Parameter k (Laurent k n) where
  t := incl k n (T k n)
  s := (specialization k n).f (specialization k n).s
  ts := by
    rw [← specialization_param, ← map_mul, Evaluation.ts, map_one]
  O := (incl k n).range
  integral := ⟨_,rfl⟩
  clear a := by
    obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj (T k n) a
    exact ⟨m,b, hb.symm.trans (mul_comm _ _)⟩

theorem realization :
    letI := (filtration k n).topology
    Realization (specialization k n) (T k n) (incl k n) (filtration k n) := by
  let _ := (filtration k n).topology
  exact ⟨rfl, specialization_param k n, rfl, rfl, (filtration k n).compatible⟩

/-- Order one in the completed ring forces an integral zero-section
value with the required reduction in the original coordinate ring. -/
theorem atZero_of_ball (hn : 0 < n) (p : OpenRing k n) (a : Base k n)
    (h : (specialization k n).f p - incl k n (toIntegral k n a) ∈ (filtration k n).ball 1) :
    AtZero p a := by
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := h
  let z := eval 0 p - ι k n a
  have hz : toLaurent k n z = incl k n (T k n ^ 1 * u) := by
    rw [show z = _ from rfl, map_sub, toLaurent_ι, ← specialization_apply, hu, map_mul, map_pow]
    rfl
  have hi := completion_intersection (KR.t k 2 n 2) (KR.t_regular_of_pos k 2 n 2 hn).left z 0 1
  obtain ⟨b, hb⟩ := hi.mp ⟨u, by rw [pow_zero, mul_one]; exact hz⟩
  refine ⟨b, ?_⟩
  rw [pow_zero, mul_one, pow_one] at hb
  rw [map_add]
  exact sub_eq_iff_eq_add'.mp hb

end KorasRussell.Stable
