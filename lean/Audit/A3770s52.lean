import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3770s52

noncomputable def commonNeighborCount {α : Type*} (G : SimpleGraph α) (u v : α) : ℕ :=
  Nat.card {w : α // G.Adj u w ∧ G.Adj v w}

noncomputable def vertexDegreeCount {α : Type*} (G : SimpleGraph α) (u : α) : ℕ :=
  Nat.card {w : α // G.Adj u w}

def claim_1 : Prop :=
  ∀ (n k l D : ℕ) (G : SimpleGraph (Fin n)), k ≤ l → G.Connected →
    (∀ u : Fin n, vertexDegreeCount G u = D) →
    (∀ u v : Fin n, u ≠ v →
      (G.Adj u v → commonNeighborCount G u v = k) ∧
      (¬ G.Adj u v → commonNeighborCount G u v = l)) →
    ((D : ℤ) ^ 2 - (D : ℤ) * ((k : ℤ) - (l : ℤ) + 1) > (l : ℤ) * ((n : ℤ) - 1) ∧
      ∀ u v : Fin n, u ≠ v →
        (G.Adj u v → commonNeighborCount G u v = k) ∧
        (¬ G.Adj u v → commonNeighborCount G u v = l))

end Audit.A3770s52
