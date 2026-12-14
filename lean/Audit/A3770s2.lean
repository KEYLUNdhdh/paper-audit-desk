import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3770s2

noncomputable def muSpec (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  sSup {x : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ (G.adjMatrix ℝ).mulVec v = x • v}
def ksNat (n s : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  ((Finset.univ.powersetCard s).filter (fun T : Finset (Fin n) => ∀ a ∈ T, ∀ b ∈ T, a ≠ b → G.Adj a b)).card
noncomputable def claim_1 : Prop :=
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (¬ ∃ T : Finset (Fin n), T.card = r + 1 ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → G.Adj a b) →
    (muSpec n G) ^ r ≤ ∑ s ∈ Finset.Icc 2 r, ((s : ℝ) - 1) * (ksNat n s G : ℝ) * (muSpec n G) ^ (r - s)

end Audit.A3770s2
