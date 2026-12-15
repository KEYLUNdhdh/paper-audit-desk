import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2878s13

noncomputable def ecount {V : Type} (G : SimpleGraph V) : ℕ :=
  Nat.card ↥G.edgeSet

noncomputable def edist {V : Type} (G H : SimpleGraph V) : ℕ :=
  Nat.card ↥((G.edgeSet \ H.edgeSet) ∪ (H.edgeSet \ G.edgeSet))

def claim_1 : Prop :=
  ∀ (n : ℕ) (α : ℝ), 0 < α →
    ∀ (G H K : SimpleGraph (Fin n)),
      H ≤ G →
      (ecount G : ℝ) - α * (n : ℝ) ^ 2 < (ecount H : ℝ) →
      (edist K H : ℝ) < 6 * α * (n : ℝ) ^ 2 →
        edist H G = ecount G - ecount H ∧
        edist K G ≤ edist K H + edist H G ∧
        (edist K G : ℝ) ≤ 7 * α * (n : ℝ) ^ 2

end Audit.A2878s13
