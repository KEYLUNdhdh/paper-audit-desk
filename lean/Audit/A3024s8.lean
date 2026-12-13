import Mathlib

set_option autoImplicit false

namespace Audit.A3024s8

noncomputable def distPt (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

def addPt (p q : ℝ × ℝ) : ℝ × ℝ := (p.1 + q.1, p.2 + q.2)

noncomputable def edgeVecPt (v : ℝ × ℝ) : Prop :=
  ∃ i : Fin 6, ∃ j : Fin 5,
    let t : ℝ := (i.val : ℝ) * Real.arcsin (Real.sqrt 3 / 2) +
      ((j.val : ℝ) - 2) * Real.arcsin (1 / Real.sqrt 12)
    v = (Real.cos t, Real.sin t)

noncomputable def hPt (v : Fin 7) : ℝ × ℝ :=
  if v = 0 then (0, 0)
  else if v = 1 then (1, 0)
  else if v = 2 then (1 / 2, Real.sqrt 3 / 2)
  else if v = 3 then (-1 / 2, Real.sqrt 3 / 2)
  else if v = 4 then (-1, 0)
  else if v = 5 then (-1 / 2, -Real.sqrt 3 / 2)
  else (1 / 2, -Real.sqrt 3 / 2)

noncomputable def rimPt (i : Fin 6) : ℝ × ℝ := hPt ⟨i.val + 1, by omega⟩

def claim_1 : Prop :=
  ∃ wSet : Set (ℝ × ℝ),
    wSet = {p : ℝ × ℝ | distPt p (0, 0) ≤ Real.sqrt 3 ∧
      ∃ u v : ℝ × ℝ, edgeVecPt u ∧ edgeVecPt v ∧ p = addPt u v} ∧
    wSet.ncard = 301 ∧
  ∃ mPts : Fin 1345 → ℝ × ℝ, Function.Injective mPts ∧
    Set.range mPts = wSet ∪ ⋃ i : Fin 6, (fun p => addPt p (rimPt i)) '' wSet ∧
    ∃ idx : Fin 7 → Fin 1345, Function.Injective idx ∧
      (∀ v : Fin 7, mPts (idx v) = hPt v) ∧
      ∀ c : Fin 1345 → Fin 4,
        (∀ x y : Fin 1345, distPt (mPts x) (mPts y) = 1 → c x ≠ c y) →
        ¬ ∃ u v w : Fin 7, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
          c (idx u) = c (idx v) ∧ c (idx v) = c (idx w)

end Audit.A3024s8
