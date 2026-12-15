import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2891s1

def FaithfulModule (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  Module.annihilator R M = ⊥

def FullSupportModule (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  Module.support R M = Set.univ

def NonemptyOpenSupportModule (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  ∃ U : Set (PrimeSpectrum R), IsOpen U ∧ U.Nonempty ∧ U ⊆ Module.support R M

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherian R R] [IsDomain R] [IsReduced R]
    [IrreducibleSpace (PrimeSpectrum R)] (M : Type) [AddCommGroup M] [Module R M]
    [Module.Finite R M],
    (FaithfulModule R M ↔ FullSupportModule R M) ∧
    (FullSupportModule R M ↔ NonemptyOpenSupportModule R M) ∧
    (NonemptyOpenSupportModule R M ↔ ∃ f : M →ₗ[R] R, f ≠ 0) ∧
    ((∃ f : M →ₗ[R] R, f ≠ 0) ↔ Nontrivial (TensorProduct R M (FractionRing R)))

end Audit.A2891s1
