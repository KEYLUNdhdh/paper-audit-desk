import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2532s7

def paperS1 : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => paperS1 n k - (n : ℤ) * paperS1 n (k + 1)

def paperS2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * paperS2 n (k + 1) + paperS2 n k

noncomputable def degDaeheeHat (n : ℕ) (lam : ℝ) (k : ℕ) : ℝ :=
  (1 / ((n : ℝ) + 1)) * Finset.sum (Finset.range (n + 1)) (fun m => lam ^ m / (((m : ℝ) + 1) ^ ((k : ℤ) - 1)) * (paperS1 (n + 1) (m + 1) : ℝ))

def claim_1 : Prop :=
  ∀ (n : ℕ) (lam : ℝ) (k : ℕ),
    Finset.sum (Finset.range (n + 1)) (fun m => degDaeheeHat m lam k * (paperS2 n m : ℝ))
    =
    Finset.sum (Finset.range (n + 1)) (fun l => (Nat.choose n l : ℝ) * lam ^ (n - l) * (bernoulli l : ℝ) / ((n - l + 1 : ℕ) : ℝ) ^ k)

end Audit.A2532s7
