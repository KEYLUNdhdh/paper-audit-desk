import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s6

noncomputable def edgeCount {α : Type*} (G : SimpleGraph α) (X Y : Finset α) : ℕ :=
  Set.ncard { p : α × α | p.1 ∈ X ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2 }
noncomputable def edgeDensity {α : Type*} (G : SimpleGraph α) (X Y : Finset α) : ℝ :=
  (edgeCount G X Y : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))
def IsEpsRegularPair {α : Type*} (G : SimpleGraph α) (U W : Finset α) (ε : ℝ) : Prop :=
  U.Nonempty ∧ W.Nonempty ∧ ∀ X ⊆ U, ∀ Y ⊆ W, ε * (U.card : ℝ) ≤ (X.card : ℝ) → ε * (W.card : ℝ) ≤ (Y.card : ℝ) → |edgeDensity G X Y - edgeDensity G U W| ≤ ε
def claim_1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ (α : Type*) (G : SimpleGraph α) (ℓ : ℕ) (U : Fin (k + ℓ) → Finset α), (∀ i : Fin k, ∀ i' : Fin k, i < i' → IsEpsRegularPair G (U (Fin.castAdd ℓ i)) (U (Fin.castAdd ℓ i')) η) → (∀ i : Fin k, ∀ j : Fin ℓ, IsEpsRegularPair G (U (Fin.castAdd ℓ i)) (U (Fin.natAdd k j)) η) → (∀ i : Fin k, ∀ i' : Fin k, i < i' → δ ≤ edgeDensity G (U (Fin.castAdd ℓ i)) (U (Fin.castAdd ℓ i'))) → ∃ u : Fin k → α, (∀ i : Fin k, u i ∈ U (Fin.castAdd ℓ i)) ∧ (∀ i : Fin k, ∀ i' : Fin k, i ≠ i' → G.Adj (u i) (u i')) ∧ (∑ j : Fin ℓ, ((∏ i : Fin k, edgeDensity G (U (Fin.castAdd ℓ i)) (U (Fin.natAdd k j))) - δ) * ((U (Fin.natAdd k j)).card : ℝ)) ≤ (Set.ncard { p : Σ _ : Fin ℓ, α | (p.2 ∈ U (Fin.natAdd k p.1)) ∧ ∀ i : Fin k, G.Adj (u i) p.2 } : ℝ)

end Audit.A3465s6
