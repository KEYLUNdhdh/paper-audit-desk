import Mathlib

set_option autoImplicit false

namespace Audit.A2891s1

open scoped TensorProduct
def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
    IsReduced R →
    IsIrreducible (Set.univ : Set (PrimeSpectrum R)) →
    ((Module.annihilator R M = ⊥ ↔
      Module.support R M = Set.univ) ∧
     (Module.support R M = Set.univ ↔
      ∃ U : Set (PrimeSpectrum R), IsOpen U ∧ U.Nonempty ∧
        U ⊆ Module.support R M) ∧
     ((∃ U : Set (PrimeSpectrum R), IsOpen U ∧ U.Nonempty ∧
        U ⊆ Module.support R M) ↔
      ∃ f : M →ₗ[R] R, f ≠ 0) ∧
     ((∃ f : M →ₗ[R] R, f ≠ 0) ↔
      ∃ x : M ⊗[R] Localization (nonZeroDivisors R), x ≠ 0))

end Audit.A2891s1
