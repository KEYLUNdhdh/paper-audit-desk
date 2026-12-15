import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1724s2

open scoped Classical

noncomputable def signless {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  G.degMatrix ℝ + G.adjMatrix ℝ

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → 3 ≤ G.cliqueNum →
    let w : ℝ := G.cliqueNum
    ∃ q : ℝ, IsGreatest {x : ℝ | Module.End.HasEigenvalue (signless G).toLin' x} q ∧
      (2*w - 1 + Real.sqrt (4*w^2 - 12*w + 17)) / 2 ≤ q

end Audit.A1724s2
