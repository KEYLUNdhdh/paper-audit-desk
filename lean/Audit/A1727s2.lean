import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1727s2

open Classical
noncomputable def cliqueNum {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter (fun s : Finset (Fin n) => ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b)).sup Finset.card
noncomputable def edgeCliqueOrder {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : ℕ :=
  (Finset.univ.filter (fun s : Finset (Fin n) => i ∈ s ∧ j ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b)).sup Finset.card
noncomputable def weightAdj {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : ℝ :=
  if G.Adj i j then (edgeCliqueOrder G i j : ℝ) / ((edgeCliqueOrder G i j : ℝ) - 1) else 0
noncomputable def FGval {n : ℕ} (G : SimpleGraph (Fin n)) (z : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, z i * weightAdj G i j * z j
noncomputable def completePartiteOn {n : ℕ} (G : SimpleGraph (Fin n)) (om : ℕ) (z : Fin n → ℝ) : Prop :=
  ∃ c : Fin n → Fin om, (∀ k : Fin om, ∃ a, z a ≠ 0 ∧ c a = k) ∧ ∀ a, z a ≠ 0 → ∀ b, z b ≠ 0 → (G.Adj a b ↔ c a ≠ c b)
def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (om : ℕ), 2 ≤ om → cliqueNum G = om →
    ∀ z : Fin n → ℝ, (∀ i, 0 ≤ z i) → (∑ i, z i = 1) →
      FGval G z ≤ 1 ∧ (FGval G z = 1 ↔ completePartiteOn G om z)

end Audit.A1727s2
