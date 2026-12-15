import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3022s2

def CMDimOneLocal (R : Type*) [CommRing R] [Nontrivial R] [IsLocalRing R] : Prop :=
  (IsLocalRing.maximalIdeal R ≠ ⊥) ∧
  (∀ p q : Ideal R, p.IsPrime → q.IsPrime → p ≤ q → p ≠ q →
    q = IsLocalRing.maximalIdeal R ∧ ∀ x : Ideal R, x.IsPrime → x ≤ p → x = p) ∧
  (∀ a : R, a ≠ 0 → ∃ b ∈ IsLocalRing.maximalIdeal R, b * a ≠ 0) ∧
  (∃ a ∈ IsLocalRing.maximalIdeal R, ∀ x y : R, a * x = a * y → x = y)
def claim_1 : Prop :=
  ∀ (R : Type*) [CommRing R] [Nontrivial R] [IsLocalRing R]
    (Qr : Type*) [CommRing Qr] [Algebra R Qr]
    (I Q : Ideal R) (a : R) (r : ℕ)
    (S Rbar : Subalgebra R Qr)
    (lenIdeal : Ideal R → ℤ) (lenQuot : Ideal R → Ideal R → ℤ)
    (lenSub : Subalgebra R Qr → Subalgebra R Qr → ℤ)
    (muIdeal : Ideal R → ℤ) (muQuot : Ideal R → Ideal R → ℤ)
    (e0 e1 : ℤ),
    CMDimOneLocal R →
    Q = Ideal.span {a} →
    a ∈ I →
    I ≠ ⊤ →
    (∃ k : ℕ, IsLocalRing.maximalIdeal R ^ k ≤ I) →
    (∃ n : ℕ, I ^ (n + 1) = Q * I ^ n) →
    I ^ (r + 1) = Q * I ^ r →
    (∀ n : ℕ, I ^ (n + 1) = Q * I ^ n → r ≤ n) →
    (⊥ : Subalgebra R Qr) ≤ S →
    S ≤ Rbar →
    (r : ℤ) ≤ e1 ∧
    muQuot I Q = muIdeal I - 1 ∧
    muQuot I Q ≤ lenQuot I Q ∧
    lenQuot I Q = e0 - lenIdeal I ∧
    lenQuot I Q ≤ e1 ∧
    ((muQuot I Q = lenQuot I Q) ↔
      (IsLocalRing.maximalIdeal R * I ≤ Q ∧
        IsLocalRing.maximalIdeal R * I = IsLocalRing.maximalIdeal R * Q)) ∧
    ((lenQuot I Q = e1) ↔ I ^ 2 = Q * I)

end Audit.A3022s2
