import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3892s1

noncomputable def beta (R T : ℝ) : ℝ → ℝ := fun t => max 0 (R * (t - T))

noncomputable def delta (R T : ℝ) (α : ℝ → ℝ) : ℝ := T + sSup ((fun t => α t / R - t) '' Set.Ici 0)

noncomputable def deltaL (R T c : ℝ) (α : ℝ → ℝ) (l : ℝ) : ℝ := delta R T α - l * (1 / R - 1 / c)

def claim_1 : Prop :=
  ∀ (R T c : ℝ) (α : ℝ → ℝ) (l : ℝ) (A Q D : ℕ → ℝ) (len : ℕ → ℝ) (I O : ℝ → ℝ) (n : ℕ),
    0 < R → R ≤ c → 0 < l → 1 ≤ n → len n = l →
    (∀ k, 1 ≤ k → 0 < len k) →
    (∀ k, 1 ≤ k → A k ≤ A (k + 1)) →
    (∀ k, 1 ≤ k → Q k ≤ Q (k + 1)) →
    (∀ k, 1 ≤ k → A k ≤ Q k) →
    (∀ k, 1 ≤ k → D k = Q k + len k / c) →
    (∀ t, 0 ≤ t → I t = ∑ k ∈ Finset.filter (fun k => 1 ≤ k ∧ A k < t) (Finset.range (n + 1)), len k) →
    (∀ t, 0 ≤ t → O t ≤ I t) →
    Monotone I → Monotone O →
    (∀ t, 0 ≤ t → ∃ s ∈ Set.Icc 0 t, O t ≥ I s + beta R T (t - s)) →
    (∀ s t, 0 ≤ s → s ≤ t → I t - I s ≤ α (t - s)) →
    (∀ k, 1 ≤ k → O (Q k) = ∑ i ∈ Finset.filter (fun i => 1 ≤ i ∧ i < k) (Finset.range (n + 1)), len i) →
    (∀ k, 1 ≤ k → ∀ t, Q k ≤ t → t ≤ D k → O t = O (Q k) + c * (t - Q k)) →
    D n - A n ≤ deltaL R T c α l

end Audit.A3892s1
