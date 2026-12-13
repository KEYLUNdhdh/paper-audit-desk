import Mathlib

set_option autoImplicit false

namespace Audit.A3054s2

def NoThreeEdgePathInduced {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ a b c d : V,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
    ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d

def claim_1 : Prop :=
  ∀ (V : Type*) (G : SimpleGraph V) [Fintype V],
    2 ≤ Fintype.card V → NoThreeEdgePathInduced G →
    ¬ G.Connected ∨ ¬ Gᶜ.Connected

end Audit.A3054s2
