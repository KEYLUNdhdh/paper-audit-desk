import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s44

noncomputable def matchingNumber (n : ℕ) (F : Finset (Finset (Fin n))) : ℕ :=
  sSup {t : ℕ | ∃ M : Finset (Finset (Fin n)), M ⊆ F ∧ (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧ M.card = t}
noncomputable def fractionalMatchingNumber (n : ℕ) (F : Finset (Finset (Fin n))) : ℝ :=
  sSup {r : ℝ | ∃ w : Finset (Fin n) → ℝ, (∀ A ∈ F, 0 ≤ w A ∧ w A ≤ 1) ∧ (∀ A ∉ F, w A = 0) ∧ (∀ i : Fin n, ∑ A ∈ F.filter (fun A => i ∈ A), w A ≤ 1) ∧ r = ∑ A ∈ F, w A}
noncomputable def claim_1 : Prop :=
  ∀ n k s : ℕ, 0 < n ∧ 0 < k ∧ 0 < s ∧ n ≥ k * (s + 1) → ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → (matchingNumber n F : ℝ) ≤ fractionalMatchingNumber n F

end Audit.A3526s44
