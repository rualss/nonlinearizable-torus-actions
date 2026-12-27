module

public import KorasRussell.RelativeCancellation.Homogeneous.OpenEmbedding

/-!
# Degree in the open chart

Outside the saturation of the marked algebra every element has positive
polynomial degree on the chart. If a polynomial in that element represents
a scalar multiple of the first chart coordinate, it must be linear, and
its slope is invertible after clearing a power of uv.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative.Homogeneous.ChartView

variable {k B O ι : Type*} [CommRing k] [CommRing B] [CommRing O]
  [Algebra k B] [Algebra k O] {u v s : B}

variable (θ : ChartView k u v s O ι)

def coeffMap : base k u v →+* O :=
  constantCoeff.comp (θ.embed.toRingHom.comp (base k u v).val.toRingHom)

theorem coeffMap_eq (a : base k u v) : C (σ := Option ι) (θ.coeffMap a) = θ.embed a := by
  obtain ⟨d,hd⟩ := θ.scalar _ a.property
  change C (constantCoeff (θ.embed a)) = θ.embed a
  rw [hd, constantCoeff_C]

theorem coeffMap_injective : Function.Injective θ.coeffMap := by
  intro a b h
  apply Subtype.ext
  apply θ.inj
  rw [← θ.coeffMap_eq a, ← θ.coeffMap_eq b, h]

theorem embed_aeval (w : B) (p : Polynomial (base k u v)) :
    θ.embed (Polynomial.aeval w p) = Polynomial.aeval (θ.embed w) (p.map θ.coeffMap) := by
  apply Polynomial.map_aeval_eq_aeval_map (ψ := θ.embed.toRingHom)
  exact RingHom.ext fun a => θ.coeffMap_eq a

theorem scalar_saturated {w : B} {d : O} (h : θ.embed w = C d) :
    w ∈ saturatedBase k u v := by
  obtain ⟨n,a,ha,he⟩ := θ.clear d
  have hh : a = (u*v)^n * w := θ.inj (by rw [he,map_mul _ _ w,map_pow,h])
  exact ⟨n,hh ▸ ha⟩

theorem positive_degree {w : B} (h : w ∉ saturatedBase k u v) :
    0 < (θ.embed w).totalDegree := by
  by_contra! h'
  exact h (θ.scalar_saturated (totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h')))

include θ
variable [IsDomain O]

theorem transcendental [Algebra ℚ O] {w : B} (h : w ∉ saturatedBase k u v) :
    Transcendental (base k u v) w := by
  rw [transcendental_iff]
  intro p hp
  have he := θ.embed_aeval w p
  rw [hp, map_zero] at he
  exact (Polynomial.map_eq_zero_iff θ.coeffMap_injective).mp
    ((map_eq_zero_iff _ (nonconstant_injective (θ.positive_degree h))).mp he.symm)

theorem slice_outside (hf : u*v ≠ 0) : s ∉ saturatedBase k u v := by
  rintro ⟨n,hn⟩
  obtain ⟨d,hd⟩ := θ.scalar _ hn
  obtain ⟨a,ha⟩ := θ.scalar _ (product_mem _ _ _)
  have he : a ≠ 0 := fun h => hf (θ.inj (by rw [ha,h,map_zero,map_zero]))
  rw [map_mul, map_pow, ha, θ.variable_eq, ← map_pow] at hd
  have hh := congrArg totalDegree hd
  rw [totalDegree_mul_of_isDomain ((map_ne_zero_iff _ (C_injective _ _)).mpr (pow_ne_zero _ he))
    (X_ne_zero _), totalDegree_C, totalDegree_X, totalDegree_C] at hh
  exact one_ne_zero hh

theorem degree_one {w : B} {N : ℕ} (hf : u*v ≠ 0)
    {p : Polynomial (base k u v)} (h : Polynomial.aeval w p = (u*v)^N*s) :
    p.natDegree = 1 := by
  let π := aeval (R := O) (fun _ : Option ι => (Polynomial.X : Polynomial O))
  obtain ⟨a,ha⟩ := θ.scalar _ (product_mem _ _ _)
  have he : a ≠ 0 := fun h => hf (θ.inj (by rw [ha,h,map_zero,map_zero]))
  have hh := θ.embed_aeval w p
  rw [h, map_mul, map_pow, ha, θ.variable_eq, ← map_pow] at hh
  have hπ := congrArg π hh
  rw [map_mul, show π (C (a^N)) = Polynomial.C (a^N) from aeval_C _ _,
    show π (X none) = Polynomial.X from aeval_X _ _, ← Polynomial.aeval_algHom_apply,
    ← Polynomial.comp_eq_aeval] at hπ
  have ht := congrArg Polynomial.natDegree hπ
  rw [Polynomial.natDegree_C_mul_X _ (pow_ne_zero _ he), Polynomial.natDegree_comp,
    Polynomial.natDegree_map_eq_of_injective θ.coeffMap_injective] at ht
  exact Nat.eq_one_of_dvd_one ⟨_,ht⟩

omit [IsDomain O] in
theorem slope {a b w : B} {N : ℕ} (ha : a ∈ base k u v) (hb : b ∈ base k u v)
    (h : a*w + b = (u*v)^N*s) :
    ∃ (d : ℕ) (g : B), g ∈ base k u v ∧ a*g = (u*v)^d := by
  obtain ⟨a₀,ha₀⟩ := θ.scalar _ ha
  obtain ⟨b₀,hb₀⟩ := θ.scalar _ hb
  obtain ⟨f,hf⟩ := θ.scalar _ (product_mem _ _ _)
  let t (r : O) := eval (fun _ : Option ι => r) (θ.embed w)
  have ht (r : O) : a₀ * t r + b₀ = f^N * r := by
    have hh := congrArg θ.embed h
    rw [map_add, map_mul, map_mul, map_pow, ha₀, hb₀, hf, θ.variable_eq] at hh
    simpa only [map_add, map_mul, map_pow, eval_C, eval_X, t] using
      congrArg (eval (fun _ : Option ι => r)) hh
  have he : a₀ * (t 1 - t 0) = f^N := by
    rw [mul_sub]
    linear_combination ht 1 - ht 0
  obtain ⟨n,g,hg,he'⟩ := θ.clear (t 1 - t 0)
  refine ⟨n+N,g,hg,θ.inj ?_⟩
  rw [map_mul, ha₀, he', map_pow, pow_add, mul_left_comm, ← map_mul, he, hf, map_pow]

end KorasRussell.Relative.Homogeneous.ChartView
