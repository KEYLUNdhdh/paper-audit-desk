import Mathlib

set_option autoImplicit false

namespace Audit.A2738s12

structure BGraph where
  V : Type
  [instFintype : Fintype V]
  [instDecEq : DecidableEq V]
  graph : SimpleGraph V

noncomputable def chromB (L : BGraph) : ℕ :=
  sInf {k : ℕ | Nonempty (L.graph.Coloring (Fin k))}

def llFree (LL : Set BGraph) (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ L : BGraph, L ∈ LL →
    ¬ ∃ f : L.V → Fin n, Function.Injective f ∧
      ∀ x y : L.V, (L.graph.Adj x y ↔ G.Adj (f x) (f y))

noncomputable def exNum (LL : Set BGraph) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ G : SimpleGraph (Fin n), llFree LL n G ∧ Nat.card G.edgeSet = k}

noncomputable def claim_1 : Prop :=
  ∀ (LL : Set BGraph) (p : ℕ), 1 ≤ p →
    p + 1 = sInf {k : ℕ | ∃ L : BGraph, L ∈ LL ∧ chromB L = k} →
    ∃ e : ℕ → ℝ,
      (∀ n : ℕ, (exNum LL n : ℝ) =
        (1 - 1 / (p : ℝ)) * (Nat.choose n 2 : ℝ) + e n) ∧
      Asymptotics.IsLittleO Filter.atTop e (fun n : ℕ => (n : ℝ) ^ 2)

end Audit.A2738s12
