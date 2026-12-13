import Mathlib

set_option autoImplicit false

namespace Audit.A3024s9

structure UnitDistanceGraph where
  vertices : Finset (ℝ × ℝ)
  edges : Finset ((ℝ × ℝ) × (ℝ × ℝ))
  edge_endpoints : ∀ e ∈ edges, e.1 ∈ vertices ∧ e.2 ∈ vertices
  edge_symmetric : ∀ e ∈ edges, (e.2, e.1) ∈ edges
  edge_nonloop : ∀ e ∈ edges, e.1 ≠ e.2
  edge_unit : ∀ e ∈ edges, ‖e.1 - e.2‖ = 1

def ProperColoring (G : UnitDistanceGraph) (n : ℕ) : Prop :=
  ∃ c : ℝ × ℝ → Fin n, ∀ e ∈ G.edges, c e.1 ≠ c e.2

def FourColourable (G : UnitDistanceGraph) : Prop :=
  ProperColoring G 4

def claim_1 : Prop :=
  ∃ N : UnitDistanceGraph,
    N.vertices.card = 20425 ∧ ¬ FourColourable N

end Audit.A3024s9
