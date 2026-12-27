module

public import KorasRussell.CyclicCovers.Curves.TensorUnits

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.TensorProduct.Nontrivial

/-! # Units after extending an algebraically closed ground field -/

public section

open scoped TensorProduct

namespace KorasRussell.Results

theorem tensor_unit_pure :
  ∀ {K A L : Type*} [Field K] [IsAlgClosed K] [CommRing A] [IsDomain A] [Algebra K A]
    [Field L] [Algebra K L] {x : A ⊗[K] L}, IsUnit x → ∃ (a : A) (b : L), x = a ⊗ₜ[K] b :=
  @KorasRussell.PolynomialCover.Curves.tensor_unit_pure

theorem tensor_domain :
  ∀ (K A L : Type*) [Field K] [IsAlgClosed K] [CommRing A] [IsDomain A] [Algebra K A]
    [Field L] [Algebra K L], IsDomain (A ⊗[K] L) :=
  @KorasRussell.PolynomialCover.Curves.tensor_domain

end KorasRussell.Results
