import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s1

def IsQuadraticForm {Fq Fqs : Type} [Field Fq] [AddCommGroup Fqs] [Module Fq Fqs] (f : Fqs → Fq) : Prop :=
  (∀ (a : Fq) (x : Fqs), f (a • x) = a ^ 2 * f x) ∧
  (∀ (x y z : Fqs), f ((x + y) + z) - f (x + y) - f z =
    (f (x + z) - f x - f z) + (f (y + z) - f y - f z)) ∧
  (∀ (a : Fq) (x z : Fqs), f ((a • x) + z) - f (a • x) - f z =
    a * (f (x + z) - f x - f z))

def claim_1 : Prop :=
  ∀ (p m k e s r : ℕ) (Fq Fqs : Type) [Field Fq] [Field Fqs] [Fintype Fq] [Fintype Fqs] [Module Fq Fqs],
    Nat.Prime p → Odd p → 0 < m → 0 < k → e = Nat.gcd m k → Odd s → 3 ≤ s → s * e = m →
    Fintype.card Fq = p ^ e → Fintype.card Fqs = (p ^ e) ^ s →
    ∀ (tr : Fq →+ ZMod p) (ζ : ℂ) (η1 : Fq → ℂ) (Δ : Fq) (f : Fqs → Fq),
      IsPrimitiveRoot ζ p →
      (∀ (a b : Fq), η1 (a * b) = η1 a * η1 b) →
      (∀ (a : Fq), a ≠ 0 → η1 a = 1 ∨ η1 a = -1) →
      η1 0 = 0 →
      (r = 0 → Δ = 1) → (1 ≤ r → Δ ≠ 0) →
      IsQuadraticForm f → r ≤ s →
      Nat.card {x : Fqs // ∀ z : Fqs, f (x + z) - f x - f z = 0} = (p ^ e) ^ (s - r) →
      (p ^ e % 4 = 1 →
        (∑ x : Fqs, ζ ^ (ZMod.val (tr (f x)))) =
          η1 Δ * (((p ^ e : ℕ) : ℂ) ^ (s - r / 2))) ∧
      (p ^ e % 4 = 3 →
        (∑ x : Fqs, ζ ^ (ZMod.val (tr (f x)))) =
          η1 Δ * (Complex.I ^ r) * (((p ^ e : ℕ) : ℂ) ^ (s - r / 2)))

end Audit.A3473s1
