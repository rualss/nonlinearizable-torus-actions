module

public import Torus.Example.Truncation

/-! # The eighteen shears in the printed table, in application order -/

@[expose] public section
noncomputable section
namespace Torus.Jet.Example
open MvPolynomial

def table : List Move := [
  ⟨.one,0,3/8⟩, ⟨.one,1,-1/2⟩, ⟨.one,2,1/8⟩,
  ⟨.two,0,-1/18⟩, ⟨.two,1,23/48⟩, ⟨.two,2,-7/48⟩, ⟨.two,3,5/144⟩,
  ⟨.three,0,13/256⟩, ⟨.three,1,-65/192⟩, ⟨.three,2,77/256⟩,
  ⟨.three,3,-7/64⟩, ⟨.three,4,7/384⟩,
  ⟨.four,0,-16877/552960⟩, ⟨.four,1,281167/552960⟩, ⟨.four,2,-19979/55296⟩,
  ⟨.four,3,60601/276480⟩, ⟨.four,4,-40717/552960⟩, ⟨.four,5,1219/110592⟩]

theorem length : table.length = 18 := rfl

def coeffs : Vec :=
  ⟨C (-1/2)*a*b,C (3/8)*a*b^2,C (-5/16)*a*b^3,C (35/128)*a*b^4⟩


theorem coefficients :
    (calcData table).A = coeffs ∧
      (calcData table).B.i = C (1/4)*b^2-C (1/2)*a^2 := by
  have : Infinite ℂ := Infinite.of_injective _ (Nat.cast_injective (R := ℂ))
  constructor
  · apply Vec.ext
    all_goals
      apply MvPolynomial.funext
      intro v
      simp only [calcData,table,List.foldl_cons,List.foldl_nil,Move.next,Vec.add,Vec.mul,
        expand,start,coeffs,map_mul,map_add,map_zero,map_neg,map_pow,eval_C,map_ofNat]
      ring
  · apply MvPolynomial.funext
    intro v
    simp only [calcData,table,List.foldl_cons,List.foldl_nil,Move.next,Vec.add,Vec.mul,
      expand,start,map_mul,map_add,map_zero,map_neg,map_pow,eval_C,map_sub]
    ring

theorem jet : r^5 ∣ run table a - (a+coeffs.poly) := by
  rw [← coefficients.1]
  exact (tracks table).A

theorem error : r^5 ∣ (1+r*b)*(run table a)^2 - a^2 := by
  have he : r^5 ∣ (1+r*b)*(a+coeffs.poly)^2 - a^2 := by
    refine ⟨a^2*b^5*(C (63/128)+C (-105/512)*(r*b)+C (135/1024)*(r*b)^2+
      C (-1575/16384)*(r*b)^3+C (1225/16384)*(r*b)^4),?_⟩
    have : Infinite ℂ := Infinite.of_injective _ (Nat.cast_injective (R := ℂ))
    apply MvPolynomial.funext
    intro v
    simp only [coeffs,Vec.poly,map_mul,map_add,map_one,map_pow,eval_C,map_sub]
    ring
  convert dvd_add (dvd_mul_of_dvd_right (jet.trans (sub_dvd_pow_sub_pow _ _ 2))
    (1+r*b)) he using 1
  ring

theorem reduce (v : Vec) : r ∣ v.poly :=
  ⟨v.i+r*v.ii+r^2*v.iii+r^3*v.iv,by unfold Vec.poly; ring⟩

theorem based : Based (run table) := by
  refine ⟨(tracks table).fixed,?_,?_⟩
  · convert dvd_add ((dvd_pow_self r (by decide : 5 ≠ 0)).trans jet) (reduce coeffs) using 1
    ring
  · convert dvd_add ((dvd_pow_self r (by decide : 5 ≠ 0)).trans (tracks table).B)
      (reduce (calcData table).B) using 1
    ring

/-- The actual automorphism is specified, not chosen from an existence lemma. -/
def chart : Chart 4 where
  φ := run table
  based := based
  H := Classical.choose error
  Q₁ := Classical.choose based.second
  first := by rw [← Classical.choose_spec error]; ring
  second := by rw [← Classical.choose_spec based.second]; ring

theorem second : r ∣ chart.Q₁ - (C (1/4)*b^2-C (1/2)*a^2) := by
  let v := (calcData table).B
  obtain ⟨w,hw⟩ := (tracks table).B
  have he : run table b = b+r*chart.Q₁ := chart.second
  rw [he] at hw
  rw [← coefficients.2]
  refine ⟨v.ii+r*v.iii+r^2*v.iv+r^3*w,?_⟩
  apply mul_left_cancel₀ (show r ≠ 0 from X_ne_zero _)
  change b+r*chart.Q₁ - (b+v.poly) = _ at hw
  unfold Vec.poly at hw
  change r*(chart.Q₁ - v.i) = _
  linear_combination hw

end Torus.Jet.Example
