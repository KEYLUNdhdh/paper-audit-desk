import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s45

noncomputable def hasPacking : Finset (Finset ℕ) → ℕ → Prop := fun ℱ t => ∃ ℳ : Finset (Finset ℕ), ℳ ⊆ ℱ ∧ (∀ A ∈ ℳ, ∀ B ∈ ℳ, A ≠ B → Disjoint A B) ∧ ℳ.card = t
noncomputable def nuVal : Finset (Finset ℕ) → ℕ := fun ℱ => sSup {t : ℕ | hasPacking ℱ t}
def kSets : ℕ → ℕ → Finset (Finset ℕ) := fun m k => (Finset.Icc 1 m).powersetCard k
noncomputable def nuStarVal : ℕ → Finset (Finset ℕ) → ℝ := fun n ℱ => sSup {y : ℝ | ∃ w : Finset ℕ → ℝ, (∀ F ∈ ℱ, 0 ≤ w F ∧ w F ≤ 1) ∧ (∀ F ∉ ℱ, w F = 0) ∧ (∀ i ∈ Finset.Icc 1 n, ∑ F ∈ ℱ.filter (fun F => i ∈ F), w F ≤ 1) ∧ y = ∑ F ∈ ℱ, w F}
noncomputable def minDegVal : ℕ → ℕ → Finset (Finset ℕ) → ℕ := fun n d ℱ => sInf {t : ℕ | ∃ S ∈ (Finset.Icc 1 n).powersetCard d, t = (ℱ.filter (fun F => S ⊆ F)).card}
noncomputable def mVal : ℕ → ℕ → ℕ → ℕ := fun n k s => sSup {t : ℕ | ∃ ℱ : Finset (Finset ℕ), ℱ ⊆ kSets n k ∧ nuVal ℱ < s + 1 ∧ ℱ.card = t}
noncomputable def mStarVal : ℕ → ℕ → ℕ → ℕ := fun n k s => sSup {t : ℕ | ∃ ℱ : Finset (Finset ℕ), ℱ ⊆ kSets n k ∧ nuStarVal n ℱ < (s : ℝ) + 1 ∧ ℱ.card = t}
noncomputable def mdVal : ℕ → ℕ → ℕ → ℕ → ℕ := fun n k s d => sSup {t : ℕ | ∃ ℱ : Finset (Finset ℕ), ℱ ⊆ kSets n k ∧ nuVal ℱ < s + 1 ∧ t = minDegVal n d ℱ}
noncomputable def mdStarVal : ℕ → ℕ → ℕ → ℕ → ℕ := fun n k s d => sSup {t : ℕ | ∃ ℱ : Finset (Finset ℕ), ℱ ⊆ kSets n k ∧ nuStarVal n ℱ < (s : ℝ) + 1 ∧ t = minDegVal n d ℱ}
def claim_1 : Prop := ∀ n k s : ℕ, mdVal n k s 0 = mVal n k s ∧ mdStarVal n k s 0 = mStarVal n k s

end Audit.A3526s45
