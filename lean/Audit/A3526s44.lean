import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s44

noncomputable def hasPacking : Finset (Finset ℕ) → ℕ → Prop := fun ℱ t => ∃ ℳ : Finset (Finset ℕ), ℳ ⊆ ℱ ∧ (∀ A ∈ ℳ, ∀ B ∈ ℳ, A ≠ B → Disjoint A B) ∧ ℳ.card = t
noncomputable def nuVal : Finset (Finset ℕ) → ℕ := fun ℱ => sSup {t : ℕ | hasPacking ℱ t}
def kSets : ℕ → ℕ → Finset (Finset ℕ) := fun m k => (Finset.Icc 1 m).powersetCard k
noncomputable def nuStarVal : ℕ → Finset (Finset ℕ) → ℝ := fun n ℱ => sSup {y : ℝ | ∃ w : Finset ℕ → ℝ, (∀ F ∈ ℱ, 0 ≤ w F ∧ w F ≤ 1) ∧ (∀ F ∉ ℱ, w F = 0) ∧ (∀ i ∈ Finset.Icc 1 n, ∑ F ∈ ℱ.filter (fun F => i ∈ F), w F ≤ 1) ∧ y = ∑ F ∈ ℱ, w F}
def claim_1 : Prop := ∀ n k : ℕ, ∀ ℱ : Finset (Finset ℕ), ℱ ⊆ kSets n k → (nuVal ℱ : ℝ) ≤ nuStarVal n ℱ

end Audit.A3526s44
