import Mathlib

set_option autoImplicit false

namespace Audit.A3348s100

def binom (a k : Nat) : Int :=
  (a.choose k : Int)

def R1 (q p k : Nat) : Int :=
  -((-1 : Int) ^ (k / p)) * binom (q / p - 1) (k / p)

def R2 (q p k : Nat) : Int :=
  -((p : Int)) * ((-1 : Int) ^ (k / p)) *
      binom (q / p - 2) (k / p) +
    (((p - 1 : Int) - (k % p : Int)) *
      ((-1 : Int) ^ (k / p)) * binom (q / p - 1) (k / p))

def S (q p k b : Nat) : Int :=
  -((-1 : Int) ^ (k / p)) * binom (q / p - 2) (k / p) +
    (if b % p > k % p then 1 else 0) *
      ((-1 : Int) ^ (k / p)) * binom (q / p - 1) (k / p)

def claim_1 : Prop :=
  ∀ (q p r k : Nat) (b a3 : Nat),
    p.Prime ∧ q = p ^ r ∧ 1 ≤ k → k ≤ q - 3 →
    ∀ (N : Nat → Nat → Nat),
      (N k b : ℚ) =
        (binom (q - 3) k : ℚ) / q +
          ((-1 : ℚ) ^ k) * ((R2 q p k : ℚ) / q) -
          ((-1 : ℚ) ^ k) *
            (∑ i ∈ Finset.range (k + 1), (S q p (k - i) (k - i - b + i * a3) : ℝ))

end Audit.A3348s100
