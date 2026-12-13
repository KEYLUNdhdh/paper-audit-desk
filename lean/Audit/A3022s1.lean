import Mathlib

set_option autoImplicit false

namespace Audit.A3022s1

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R]
    (Tot : Type) [CommRing Tot] [Algebra R Tot]
    (mR I Q : Ideal R) (S Rbar : Submodule R Tot)
    (a : R) (r : ℕ) (e0 e1 : ℤ) (L : ℕ → ℤ)
    (lRQ lIrQr lSR lRbarR : ℕ),
    mR = IsLocalRing.maximalIdeal R →
    ringKrullDim R = 1 →
    I.IsPrimary →
    I.radical = mR →
    Q = Ideal.span {a} →
    a ∈ I →
    I ^ (r + 1) = Q * I ^ r →
    (∀ n : ℕ, n < r → I ^ (n + 1) ≠ Q * I ^ n) →
    LinearMap.range (Algebra.linearMap R Tot) ≤ S →
    S ≤ Rbar →
    0 < e0 →
    (∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → L n = e0 * (Nat.choose (n + 1) 1 : ℤ) - e1) →
    e0 = (lRQ : ℤ) ∧
    0 ≤ e1 ∧
    e1 = (lIrQr : ℤ) ∧
    e1 = (lSR : ℤ) ∧
    (lSR : ℤ) ≤ (lRbarR : ℤ)

end Audit.A3022s1
