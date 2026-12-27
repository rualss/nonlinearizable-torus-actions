module

public import KorasRussell.Cylinders.Separated.Form
public import KorasRussell.Cylinders.Linear.SpecialFibre
public import KorasRussell.Cylinders.Linear.SurfaceFibres

/-!
# Selecting two slope divisors after a finite polynomial change

The two cusp generators descend through P. Consecutive large powers of
the normalization parameter consequently descend as well. After clearing
the slope this gives a reduced fraction in the coefficient algebra.
-/

public section
noncomputable section

open Polynomial
open KorasRussell.Cylinders.Linear

namespace KorasRussell.Cylinders.Separated

variable {k T N : Type*} [Field k] [CommRing T] [CommRing N] [Algebra k T] [Algebra k N]
variable {p q : ℕ} {a b : T} {P : T[X]} {ρ : T[X] →ₐ[k] N} {l : N}

private theorem consecutive (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q)
    (h₁ : ParamImage ρ P (l^p)) (h₂ : ParamImage ρ P (l^q))
    (n : ℕ) (hn : p*q-p-q < n) : ParamImage ρ P (l^n) := by
  obtain ⟨i,j,h⟩ := (AddSubmonoid.mem_closure_pair _ _ _).mp
    ((frobeniusNumber_iff.mp (frobeniusNumber_pair hc hp hq)).2 _ hn)
  rw [← h, smul_eq_mul, smul_eq_mul, pow_add, Nat.mul_comm i, Nat.mul_comm j, pow_mul, pow_mul]
  exact (h₁.pow _).mul (h₂.pow _)

variable [IsDomain T] [UniqueFactorizationMonoid T]

omit [IsDomain T] in
private theorem divides_power {u : T} (hu : u ≠ 0)
    (h : ∀ f, Prime f → f ∣ u → f ∣ a) : ∃ n : ℕ, u ∣ a^n := by
  induction u using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hu rfl).elim
  | h₂ v hv => exact ⟨0,hv.dvd⟩
  | h₃ v f hv hf ih =>
    obtain ⟨n, hn⟩ := ih hv (fun t ht hd => h t ht (hd.trans (dvd_mul_left _ _)))
    exact ⟨n+1, by rw [pow_succ']; exact mul_dvd_mul (h f hf (dvd_mul_right _ _)) hn⟩

omit [IsDomain T] in
private theorem from_ratio {u v : T} (hu : u ≠ 0) (hc : IsRelPrime u v)
    (hm : P.Monic) (hp : 0 < P.natDegree) (h : Exceptional ρ (form a b P) l)
    {m : ℕ} {G : T[X]} (hG : coeffMap ρ (v^m) = coeffMap ρ u * ρ G) :
    ∃ n : ℕ, u ∣ a^n := by
  have hz : ρ (C (v^m) - C u * G) = 0 := by
    rw [map_sub, map_mul, sub_eq_zero]; exact hG
  obtain ⟨H,hH⟩ := (h.kernel _).mp hz
  apply divides_power hu
  intro f hf hfu
  have : IsDomain (Surface f) := surface_domain hf
  let π := (reduceAt k f).toRingHom
  have hπ : ∀ t, π t = 0 ↔ f ∣ t := fun _ => reduceAt_zero
  have hnv : π v ≠ 0 := fun h' => hf.not_isUnit (hc hfu ((hπ _).mp h'))
  have he := congrArg (Polynomial.map π) hH
  rw [form, Polynomial.map_sub, map_C, Polynomial.map_mul, map_C, (hπ _).mpr hfu,
    map_zero, zero_mul, sub_zero, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_mul, map_C, map_C, map_pow] at he
  by_contra hn
  have hd : form (π a) (π b) (P.map π) ∣ C (π v ^ m) := ⟨_,he⟩
  have hle := natDegree_le_of_dvd hd (C_ne_zero.mpr (pow_ne_zero _ hnv))
  rw [degree_form ((hπ _).not.mpr hn), hm.natDegree_map, natDegree_C] at hle
  exact hp.not_ge hle

omit [IsDomain T] [UniqueFactorizationMonoid T] in
private theorem make_column {f u v : T} (h : Exceptional ρ (form a b P) l)
    (hP : P.eval 0 = 0) (hc : IsRelPrime u v)
    (hf : Prime f) (hfu : f ∣ u) (hl : l ∣ coeffMap ρ f)
    (hu : ∃ n : ℕ, u ∣ a^n) (hv : ∃ n : ℕ, v ∣ a^n)
    {m : ℕ} {G : T[X]} (hG : coeffMap ρ (v^m) = coeffMap ρ u * ρ G) :
    Column ρ a b l f := by
  obtain ⟨n, hn⟩ := hu
  obtain ⟨i, hi⟩ := hv
  obtain ⟨r,s,he⟩ := descend_constant h.kernel hP hG
  refine ⟨hf, hf.dvd_of_dvd_pow (hfu.trans hn), hl, v, i, m, ?_⟩
  obtain ⟨w, hw⟩ := hfu
  exact ⟨w*r, s, fun hfv => hf.not_isUnit (hc ⟨w,hw⟩ hfv), hi, by rw [he, hw, mul_assoc]⟩

theorem select_columns [IsDomain N] (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q)
    (ha : a ≠ 0) (hm : P.Monic) (hP : 0 < P.natDegree) (hz : P.eval 0 = 0)
    (h : Exceptional ρ (form a b P) l)
    (h₁ : ParamImage ρ P (l^p)) (h₂ : ParamImage ρ P (l^q)) :
    ∃ f g : T, Column ρ a b l f ∧ Column ρ a b l g ∧ IsRelPrime f g := by
  let m := p*q-p-q+1
  obtain ⟨R,hR,hr⟩ := consecutive hp hq hc h₁ h₂ (m+1) (by unfold m; omega)
  obtain ⟨S,hS,hs⟩ := consecutive hp hq hc h₁ h₂ m (Nat.lt_succ_self _)
  obtain ⟨i,U,hU⟩ := clear_parameter h.kernel hR
  obtain ⟨j,V,hV⟩ := clear_parameter h.kernel hS
  have hi := coeff_injective hP ha h.kernel
  have hUne : U ≠ 0 := by
    apply (map_ne_zero_iff _ hi).mp
    rw [← hU, hr]
    exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero_iff _ hi).mpr ha))
      (pow_ne_zero _ h.prime.ne_zero)
  have he : coeffMap ρ (U*a^j) = l * coeffMap ρ (V*a^i) := by
    rw [map_mul, map_mul, map_pow, map_pow, ← hU, ← hV, hr, hs, pow_succ]
    ring
  have hu₀ := mul_ne_zero hUne (pow_ne_zero j ha)
  obtain ⟨u,v,c,hrp,hcu,hcv⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors (U*a^j) hu₀ (V*a^i)
  obtain ⟨hc₀, hu⟩ := mul_ne_zero_iff.mp (show c*u ≠ 0 from hcu ▸ hu₀)
  rw [← hcu, ← hcv, map_mul, map_mul, mul_left_comm l] at he
  have huv := mul_left_cancel₀ ((map_ne_zero_iff _ hi).mpr hc₀) he
  have hv : v ≠ 0 := by
    intro hzero
    rw [hzero, map_zero, mul_zero] at huv
    exact (map_ne_zero_iff _ hi).mpr hu huv
  obtain ⟨_,_,_,hG,hH⟩ := cross_powers h huv
  have hau := from_ratio hu hrp hm hP h hG
  have hav := from_ratio hv hrp.symm hm hP h hH
  obtain ⟨f,hf,hfu,hfl⟩ := choose_prime (coeffMap ρ) h.prime hu ⟨_,huv⟩
  obtain ⟨g,hg,hgv,hgl⟩ := choose_prime (coeffMap ρ) h.prime hv (h.gap (C u) _ huv)
  exact ⟨f, g, make_column h hz hrp hf hfu hfl hau hav hG,
    make_column h hz hrp.symm hg hgv hgl hav hau hH,
    (hrp.of_dvd_left hfu).of_dvd_right hgv⟩

end KorasRussell.Cylinders.Separated
