import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s17

def dupSubring (R : Type) [CommRing R] (M : Ideal R) : Subring (R × R) :=
  Subring.comap
    ((Ideal.Quotient.mk M).prodMap (Ideal.Quotient.mk M))
    (((RingHom.id (R ⧸ M)).prod (RingHom.id (R ⧸ M))).range)

def SeminormalInSubring (R : Type) [CommRing R] (S : Subring (R × R)) : Prop :=
  ∀ x : R × R, x ^ 2 ∈ S → x ^ 3 ∈ S → x ∈ S

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] (M : Ideal R) [M.IsMaximal]
    (k : Type) [Field k] (_e : k ≃+* (R ⧸ M)),
    M ≠ ⊤ →
    M ≠ ⊥ →
    (∀ x : Localization (nonZeroDivisors R), IsIntegral R x →
      ∃ r : R, algebraMap R (Localization (nonZeroDivisors R)) r = x) →
    SeminormalInSubring R (dupSubring R M) ∧
      (∀ y : Localization (nonZeroDivisors R) × Localization (nonZeroDivisors R),
        IsIntegral R y.1 → IsIntegral R y.2 →
        ∃ x : R × R,
          (algebraMap R (Localization (nonZeroDivisors R)) x.1,
            algebraMap R (Localization (nonZeroDivisors R)) x.2) = y)

end Audit.A3549s17
