import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2862s4

def eVec (s : Finset ℕ) : ℕ → ℝ :=
  fun i => if i ∈ s then 1 else 0

def claim_1 : Prop :=
  ∀ (n k : ℕ) (F : ℕ → Finset ℕ) (v l : ℕ → ℕ) (w : ℕ → ℝ),
    3 ≤ k →
    k ≤ n →
    F 0 = ∅ →
    (∀ j, 1 ≤ j → j < k → F j ⊂ F (j + 1) ∧ F j ≠ F (j + 1)) →
    (∀ j, 1 ≤ j → j ≤ k → ∀ i ∈ F j, i ≤ n) →
    (∀ j, 1 ≤ j → j ≤ k → l j ∈ (F j \ F (j - 1)) ∧ ∀ a ∈ (F j \ F (j - 1)), l j ≤ a) →
    (∀ j, 1 ≤ j → j < k → l (j + 1) < l j) →
    0 < l k →
    0 < v 1 →
    (∀ a b, 1 ≤ a → a < b → b ≤ n → v a < v b) →
    ∃ x : ℕ → ℝ,
      (∀ j, 1 ≤ j → j ≤ k → ∀ i ∈ (F j \ F (j - 1)), x i = v (l j)) ∧
      (∃ c : ℕ → ℝ, (∀ j, 1 ≤ j → j ≤ k → 0 ≤ c j) ∧ x = Finset.sum (Finset.Icc 1 k) (fun j => c j • eVec (F j))) ∧
      x = ((v (l 1) - v (l 2)) • eVec (F 1) + Finset.sum (Finset.Icc 2 (k - 2)) (fun j => (v (l j) - v (l (j + 1))) • eVec (F j))) + ((v (l (k - 1)) - v k) • eVec (F (k - 1)) + (v (l k)) • eVec (F k))

end Audit.A2862s4
