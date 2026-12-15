import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3892s2

def claim_1 : Prop :=
  ∀ (β : ℝ → ℝ) (A Q : ℕ → ℝ) (len : ℕ → ℕ → ℝ) (I O : ℝ → ℝ) (n : ℕ),
    1 ≤ n →
    (∀ k, 1 ≤ k → 0 < len k k) →
    (∀ k, 1 ≤ k → A k ≤ A (k + 1)) →
    (∀ k, 1 ≤ k → Q k ≤ Q (k + 1)) →
    (∀ k, 1 ≤ k → A k ≤ Q k) →
    Monotone β →
    (∀ t, β t ≥ 0) →
    (∀ t, 0 ≤ t → I t = ∑ k ∈ Finset.filter (fun k => 1 ≤ k ∧ A k < t) (Finset.range (n + 1)), len k k) →
    (∀ t, 0 ≤ t → ∃ s ∈ Set.Icc 0 t, O t ≥ I s + β (t - s)) →
    (∀ k, 1 ≤ k → O (Q k) = ∑ i ∈ Finset.filter (fun i => 1 ≤ i ∧ i < k) (Finset.range (n + 1)), len i i) →
    ∃ m, 1 ≤ m ∧ m ≤ n ∧ β (Q n - A m) ≤ ∑ k ∈ Finset.Ico m n, len k k

end Audit.A3892s2
