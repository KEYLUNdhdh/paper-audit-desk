import Mathlib

set_option autoImplicit false

namespace Audit.A2824s16

abbrev Pt := Fin 6

noncomputable def distX (a b : Pt) : ℝ :=
  if a = b then 0
  else if (a = 0 ∧ b = 5) ∨ (a = 5 ∧ b = 0) ∨ (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨
      (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) then 2
  else 1

noncomputable def dx (z : Pt) : Pt → ℝ := fun a => distX a z

noncomputable def f1 : Pt → ℝ := fun a => if a = 0 ∨ a = 1 ∨ a = 2 then 1 / 2 else 3 / 2

noncomputable def f2 : Pt → ℝ := fun a => if a = 0 ∨ a = 1 ∨ a = 3 then 1 / 2 else 3 / 2

noncomputable def f3 : Pt → ℝ := fun a => if a = 0 ∨ a = 1 ∨ a = 4 then 1 / 2 else 3 / 2

noncomputable def fj (j : Fin 3) : Pt → ℝ := if j = 0 then f1 else if j = 1 then f2 else f3

def yPt (j : Fin 3) : Pt := if j = 0 then 2 else if j = 1 then 3 else 4

noncomputable def gfun : Pt → ℝ := fun a => if a = 0 ∨ a = 1 then 1 / 2 else if a = 5 then 3 / 2 else 1

noncomputable def supDist (f g : Pt → ℝ) : ℝ := ⨆ a : Pt, |f a - g a|

noncomputable def linf (p q : ℝ × ℝ) : ℝ := max |p.1 - q.1| |p.2 - q.2|

noncomputable def Eset : Set (Pt → ℝ) :=
  {f | (∀ a b : Pt, distX a b ≤ f a + f b) ∧ ∀ a : Pt, ∃ b : Pt, f a + f b = distX a b}

noncomputable def claim_1 : Prop :=
  (∀ a b : Pt, a ≠ b →
    ((a = 0 ∧ b = 5) ∨ (a = 5 ∧ b = 0) ∨ (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨
      (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) → distX a b = 2)) ∧
  (∀ a b : Pt, a ≠ b →
    ¬ ((a = 0 ∧ b = 5) ∨ (a = 5 ∧ b = 0) ∨ (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨
      (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) → distX a b = 1)) ∧
  (∀ z : Pt, dx z ∈ Eset) ∧
  (f1 ∈ Eset ∧ f2 ∈ Eset ∧ f3 ∈ Eset ∧ gfun ∈ Eset) ∧
  (f1 0 = 1 / 2 ∧ f1 1 = 1 / 2 ∧ f1 2 = 1 / 2 ∧ f1 3 = 3 / 2 ∧ f1 4 = 3 / 2 ∧ f1 5 = 3 / 2) ∧
  (f2 0 = 1 / 2 ∧ f2 1 = 1 / 2 ∧ f2 2 = 3 / 2 ∧ f2 3 = 1 / 2 ∧ f2 4 = 3 / 2 ∧ f2 5 = 3 / 2) ∧
  (f3 0 = 1 / 2 ∧ f3 1 = 1 / 2 ∧ f3 2 = 3 / 2 ∧ f3 3 = 3 / 2 ∧ f3 4 = 1 / 2 ∧ f3 5 = 3 / 2) ∧
  (gfun 0 = 1 / 2 ∧ gfun 1 = 1 / 2 ∧ gfun 2 = 1 ∧ gfun 3 = 1 ∧ gfun 4 = 1 ∧ gfun 5 = 3 / 2) ∧
  (∀ j : Fin 3, ∀ z : Pt, supDist (fj j) (dx z) ≠ 0) ∧
  (∀ z : Pt, supDist gfun (dx z) ≠ 0) ∧
  (supDist f1 f2 ≠ 0 ∧ supDist f1 f3 ≠ 0 ∧ supDist f2 f3 ≠ 0) ∧
  (∀ a b : Pt, gfun a + gfun b = distX a b ↔
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
    (a = 0 ∧ b = 5) ∨ (a = 5 ∧ b = 0) ∨
    (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
    (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨
    (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)) ∧
  (∀ a b : Pt, f3 a + f3 b = distX a b ↔
    (gfun a + gfun b = distX a b ∧ ¬ ((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)))) ∧
  (supDist gfun (dx 0) = 1 / 2 ∧ supDist gfun (dx 1) = 1 / 2 ∧
    supDist gfun (dx 5) = 3 / 2 ∧
    supDist gfun f1 = 1 / 2 ∧ supDist gfun f2 = 1 / 2 ∧ supDist gfun f3 = 1 / 2) ∧
  (∀ i : Pt, (i = 0 ∨ i = 1) → ∀ j : Fin 3,
    supDist (dx i) (fj j) = linf (1 / 2, 0) (0, 1 / 2) ∧
    supDist (dx i) gfun = linf (1 / 2, 0) (0, 0) ∧
    supDist (fj j) gfun = linf (0, 1 / 2) (0, 0)) ∧
  (∀ j : Fin 3,
    supDist gfun (fj j) = linf (0, 0) (0, 1 / 2) ∧
    supDist gfun (dx (yPt j)) = linf (0, 0) (-1 / 2, 1) ∧
    supDist gfun (dx 5) = linf (0, 0) (0, -3 / 2) ∧
    supDist (fj j) (dx (yPt j)) = linf (0, 1 / 2) (-1 / 2, 1) ∧
    supDist (fj j) (dx 5) = linf (0, 1 / 2) (0, -3 / 2) ∧
    supDist (dx (yPt j)) (dx 5) = linf (-1 / 2, 1) (0, -3 / 2)) ∧
  (∀ i : Pt, (i = 0 ∨ i = 1) → ∀ j : Fin 3,
    convexHull ℝ {dx i, fj j, gfun} ⊆ Eset) ∧
  (∀ j : Fin 3, convexHull ℝ {gfun, fj j, dx (yPt j), dx 5} ⊆ Eset) ∧
  (∀ f ∈ Eset,
    (∃ i : Pt, ∃ j : Fin 3, (i = 0 ∨ i = 1) ∧ f ∈ convexHull ℝ {dx i, fj j, gfun}) ∨
    (∃ j : Fin 3, f ∈ convexHull ℝ {gfun, fj j, dx (yPt j), dx 5}))

end Audit.A2824s16
