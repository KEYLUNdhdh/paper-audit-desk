import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s25

noncomputable def graphAdjacencyMatrix (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  by
    classical
    exact fun i j => if G.Adj i j then 1 else 0

noncomputable def graphEnergy (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  by
    classical
    let A : Matrix (Fin n) (Fin n) ℝ := graphAdjacencyMatrix n G
    exact Finset.sum Finset.univ (fun i : Fin n => ‖A i‖)

noncomputable def graphProportion (n : ℕ) (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  by
    classical
    exact
      ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => P G)).card : ℝ) /
        (Fintype.card (SimpleGraph (Fin n)) : ℝ)

noncomputable def normalizedEnergyDifference (n : ℕ)
    (G : SimpleGraph (Fin n)) : ℝ :=
  graphEnergy n G / (n : ℝ) ^ (3 / 2 : ℝ) - 4 / (3 * Real.pi)

def claim_1 : Prop :=
  ∃ ε : ℕ → ℝ,
    Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun n : ℕ =>
          graphProportion n (fun G : SimpleGraph (Fin n) =>
            |normalizedEnergyDifference n G| ≤ |ε n|))
        Filter.atTop (nhds 1)

end Audit.A3672s25
