import Mathlib

set_option autoImplicit false

namespace Audit.A3024s7

noncomputable def distPt (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

noncomputable def rotAroundPt (a : ℝ × ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (a.1 + Real.cos t * (p.1 - a.1) - Real.sin t * (p.2 - a.2),
   a.2 + Real.sin t * (p.1 - a.1) + Real.cos t * (p.2 - a.2))

def crossPt (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

def subPt (p q : ℝ × ℝ) : ℝ × ℝ := (p.1 - q.1, p.2 - q.2)

def isSpindle (q : Fin 7 → ℝ × ℝ) : Prop :=
  Function.Injective q ∧
  distPt (q 0) (q 1) = 1 ∧ distPt (q 1) (q 3) = 1 ∧ distPt (q 3) (q 2) = 1 ∧
  distPt (q 2) (q 0) = 1 ∧ distPt (q 1) (q 2) = 1 ∧ distPt (q 0) (q 3) = Real.sqrt 3 ∧
  distPt (q 0) (q 4) = 1 ∧ distPt (q 4) (q 6) = 1 ∧ distPt (q 6) (q 5) = 1 ∧
  distPt (q 5) (q 0) = 1 ∧ distPt (q 4) (q 5) = 1 ∧ distPt (q 0) (q 6) = Real.sqrt 3 ∧
  distPt (q 3) (q 6) = 1

def claim_1 : Prop :=
  ∃ tPts : Fin 9 → ℝ × ℝ, Function.Injective tPts ∧
  ∃ spindleT : Fin 7 → Fin 9, Function.Injective spindleT ∧
    isSpindle (fun i => tPts (spindleT i)) ∧
    (∀ i : Fin 9, i = spindleT 0 ∨ i = spindleT 1 ∨ i = spindleT 2 ∨ i = spindleT 3 ∨
      i = spindleT 4 ∨ i = spindleT 5 ∨ i = spindleT 6 ∨ i = 7 ∨ i = 8) ∧
    spindleT 0 = 0 ∧ spindleT 1 = 1 ∧ spindleT 2 = 2 ∧
    distPt (tPts 7) (tPts 8) = 1 ∧ distPt (tPts 7) (tPts (spindleT 0)) = 1 ∧
    distPt (tPts 8) (tPts (spindleT 0)) = 1 ∧
    crossPt (subPt (tPts 7) (tPts (spindleT 1))) (subPt (tPts (spindleT 2)) (tPts (spindleT 1))) = 0 ∧
    crossPt (subPt (tPts 8) (tPts (spindleT 1))) (subPt (tPts (spindleT 2)) (tPts (spindleT 1))) = 0 ∧
  ∃ uPts : Fin 15 → ℝ × ℝ, Function.Injective uPts ∧
  ∃ s1 s2 s3 : Fin 7 → Fin 15,
    Function.Injective s1 ∧ Function.Injective s2 ∧ Function.Injective s3 ∧
    isSpindle (fun i => uPts (s1 i)) ∧ isSpindle (fun i => uPts (s2 i)) ∧
    isSpindle (fun i => uPts (s3 i)) ∧
    ∃ o : ℝ × ℝ,
      (∀ p : ℝ × ℝ, p ∈ Set.range uPts →
        rotAroundPt o (Real.pi / 3) p ∈ Set.range uPts ∧
        rotAroundPt o (2 * Real.pi / 3) p ∈ Set.range uPts ∧
        (p.1, 2 * o.2 - p.2) ∈ Set.range uPts)

end Audit.A3024s7
