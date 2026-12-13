import Mathlib

set_option autoImplicit false

namespace Audit.A3081s28

def intervalNs (n : ℕ) : Finset ℕ := Finset.Icc 1 n
def binomFam (n r : ℕ) : Finset (Finset ℕ) := (intervalNs n).powersetCard r
def intersectingFam (F : Finset (Finset ℕ)) : Prop := ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty
def shiftSet (i j : ℕ) (A : Finset ℕ) : Finset ℕ := if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A
def shiftFam (i j : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.image (fun A => if shiftSet i j A ∈ F then A else shiftSet i j A)
def cSet (r : ℕ) : Finset ℕ := Finset.Icc 2 (r + 1)
def claim_1 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2 * r < n →
    ∀ F1 F2 : Finset (Finset ℕ), ∀ x y : ℕ,
      F1 ⊆ binomFam n r → F2 ⊆ binomFam n r →
      intersectingFam F1 → intersectingFam F2 →
      (¬ ∃ c ∈ intervalNs n, ∀ F ∈ F1, c ∈ F) →
      shiftFam x y F1 = F2 →
      (∀ F ∈ F2, y ∈ F) →
      (∀ F ∈ F1, (F ∩ ({x, y} : Finset ℕ)).Nonempty) →
      x = 2 → y = 1 →
      ∃ F1p : Finset (Finset ℕ),
        (∀ i j : ℕ, 2 ≤ j → j < i → i ≤ n → shiftFam i j F1p = F1p) ∧
        cSet r ∈ F1p ∧
        (∃ G ∈ F1, G ∩ ({1, 2} : Finset ℕ) = {1}) ∧
        ((intervalNs (r + 1)).erase 2 ∈ F1p) ∧
        F1p ∪ ((binomFam n r).filter (fun G => ({1, 2} : Finset ℕ) ⊆ G)) =
          F1p ∪ ((binomFam n r).filter (fun G => ({1, 2} : Finset ℕ) ⊆ G)) ∧
        (intervalNs (r + 1)).powersetCard r ⊆
          F1p ∪ ((binomFam n r).filter (fun G => ({1, 2} : Finset ℕ) ⊆ G))

end Audit.A3081s28
