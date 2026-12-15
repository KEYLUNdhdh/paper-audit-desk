import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3916

/-- The sine of 60 degrees, √3/2. -/
noncomputable def sin60 : ℝ := Real.sqrt 3 / 2

/-- The six unit edge directions of an equiangular hexagon, taken
counterclockwise starting from the upward vertical direction. -/
noncomputable def hexDir : Fin 6 → ℝ × ℝ :=
  ![(0, 1), (-sin60, 1 / 2), (-sin60, -1 / 2), (0, -1), (sin60, -1 / 2), (sin60, 1 / 2)]

/-- A hexagon with 120 degree angles and two vertical edges, encoded by its
six positive edge lengths in the six fixed directions (so opposite edges are
parallel and the polygon turns 60 degrees at every vertex); the closing
condition says the six edge vectors sum to zero. -/
structure Hexagon where
  len : Fin 6 → ℝ
  len_pos : ∀ i, 0 < len i
  closed : (∑ i, len i • hexDir i) = 0

/-- The torsion of the hexagon: length of the left vertical edge minus the
length of the right vertical edge. In this indexing the edge 0 points up and
edge 3 points down, so edge 3 is the left one and edge 0 the right one. -/
def torsion (η : Hexagon) : ℝ := η.len 3 - η.len 0

/-- Proposition (BZ appendix, p. 2324 of the printed paper): the torsion of η
and that of each 120 degree rotation of η agree. A 120 degree rotation sends
the edge i to an edge with direction i+2, so the rotated hexagons have their
torsions equal to len 1 - len 4 and len 5 - len 2 respectively. -/
def claim_1 : Prop :=
  ∀ η : Hexagon, torsion η = η.len 1 - η.len 4 ∧ torsion η = η.len 5 - η.len 2
/-- The torsion is invariant under the two nontrivial 120 degree rotations. -/
theorem prove_claim_1 : claim_1 := by
  intro η
  have hs : sin60 ≠ 0 := by
    unfold sin60
    have h : Real.sqrt 3 ≠ 0 := by
      intro h
      have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      rw [h] at h3
      norm_num at h3
    exact div_ne_zero h (by norm_num)
  have hsum := η.closed
  rw [Fin.sum_univ_six] at hsum
  simp [hexDir] at hsum
  have hx := hsum.1
  have hy := hsum.2
  have hX : η.len 1 + η.len 2 = η.len 4 + η.len 5 := by
    have hx' : sin60 * (η.len 4 + η.len 5 - η.len 1 - η.len 2) = 0 := by
      linear_combination hx
    rcases mul_eq_zero.mp hx' with h | h
    · exact absurd h hs
    · linarith
  constructor
  · show η.len 3 - η.len 0 = η.len 1 - η.len 4
    linarith [hX, hy]
  · show η.len 3 - η.len 0 = η.len 5 - η.len 2
    linarith [hX, hy]

end Audit.A3916
