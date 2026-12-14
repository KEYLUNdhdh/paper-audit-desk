import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3780s15

open scoped Classical

noncomputable def V_set {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => G.dist w v = k)

noncomputable def f_deg {V : Type*} [Fintype V] (G : SimpleGraph V) (w v : V) : ℕ :=
  ((G.neighborFinset v).filter (fun u => G.dist w u ≠ 1)).card

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V), G.Connected →
    ∀ w : V, (∀ v : V, G.degree v ≤ G.degree w) →
      ∀ lam : ℝ, 0 < lam →
        (∏ v ∈ V_set G w 1, ((G.degree v : ℝ) * lam + 1) ^ (1 / (G.degree v : ℝ)))
          + lam * (∏ v ∈ V_set G w 2,
              ((((f_deg G w v : ℝ) + 1) * lam + 1) ^ (1 / ((f_deg G w v : ℝ) + 1)))
                / ((((G.degree v : ℝ) + 1) * lam + 1) ^ (1 / ((G.degree v : ℝ) + 1))))
          ≥ (((G.degree w : ℝ) + 1) * lam + 1) ^ (1 / ((G.degree w : ℝ) + 1))
            * (∏ v ∈ V_set G w 1, ((G.degree v : ℝ) * lam + 1) ^ (1 / (G.degree v : ℝ)))

end Audit.A3780s15
