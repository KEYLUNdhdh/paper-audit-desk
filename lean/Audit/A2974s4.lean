import Mathlib

set_option autoImplicit false

namespace Audit.A2974s4

def validFamily (m : ℕ) (F : Finset (Finset (Fin m))) : Prop :=
  (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) ∧ F.sup id = Finset.univ

def erasedFamily (m : ℕ) (F : Finset (Finset (Fin m))) (i : Fin m) :
    Finset (Finset (Fin m)) :=
  F.image (fun A => A.erase i)

def claim_1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))) (i j : Fin m) (c y : ℝ),
    2 ≤ m →
    validFamily m F →
    F.card ≠ 0 →
    i ≠ j →
    0 < c ∧ c ≤ 1 →
    0 ≤ y →
    let G := erasedFamily m F i
    let G_j := G.filter (fun A => j ∈ A)
    let G_not_j := G.filter (fun A => j ∉ A)
    ((G_j.card : ℝ) / (G.card : ℝ)) ≥ c →
    y ≤ (G_not_j.card : ℝ) →
    ((G_j.card : ℝ) /
      ((G_j.card : ℝ) + (G_not_j.card : ℝ) + y)) ≥
      1 / (1 + 2 * (1 - c) / c)

end Audit.A2974s4
