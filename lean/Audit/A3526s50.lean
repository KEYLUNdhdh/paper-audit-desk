import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s50

noncomputable def deg4 (H : Finset (Finset ℕ)) (v : ℕ) : ℕ :=
  (H.filter fun e => v ∈ e).card
noncomputable def deltaMax4 (n : ℕ) (H : Finset (Finset ℕ)) : ℕ :=
  (Finset.range n).sup (fun v => deg4 H v)
noncomputable def deltaMin4 (n : ℕ) (H : Finset (Finset ℕ)) : ℕ :=
  (((Finset.range n).image fun v => deg4 H v).min).getD 0
noncomputable def codeg4 (H : Finset (Finset ℕ)) (u v : ℕ) : ℕ :=
  (H.filter fun e => u ∈ e ∧ v ∈ e).card
def claim_1 : Prop :=
  ∀ k : ℕ, ∀ δ : ℝ, 0 < δ →
  ∃ n0 : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, n0 ≤ n → ∀ r : ℕ,
    ∀ H : Finset (Finset ℕ),
      (∀ e ∈ H, e.card = r ∧ e ⊆ Finset.range n) →
      (deltaMin4 n H : ℝ) ≥ (1 - ε) * (deltaMax4 n H : ℝ) →
      (∀ u ∈ Finset.range n, ∀ v ∈ Finset.range n,
        (codeg4 H u v : ℝ) ≤ ε * (deltaMax4 n H : ℝ)) →
      ∃ m : ℕ, ∃ P : ℕ → Finset (Finset ℕ),
        (m : ℝ) = (1 + δ) * (deltaMax4 n H : ℝ) ∧
        (∀ i : ℕ, i < m → P i ⊆ H ∧
          ∀ e ∈ P i, ∀ f ∈ P i, e ≠ f → Disjoint e f) ∧
        (∀ e ∈ H, ∃! i : ℕ, i < m ∧ e ∈ P i)

end Audit.A3526s50
