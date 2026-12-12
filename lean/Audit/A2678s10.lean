import Mathlib

set_option autoImplicit false

namespace Audit.A2678s10

def PaperRealRooted (p : Polynomial ℝ) : Prop :=
  p ≠ 0 ∧ p.roots.card = p.natDegree
noncomputable def PaperSortedRoots (p : Polynomial ℝ) : List ℝ :=
  p.roots.sort (fun a b => a ≤ b)
def PaperInterlaces (g f : Polynomial ℝ) : Prop :=
  PaperRealRooted g ∧ PaperRealRooted f ∧
  (PaperSortedRoots f).length = (PaperSortedRoots g).length + 1 ∧
  ∀ j : ℕ, ∀ a : ℝ, (PaperSortedRoots g)[j]? = some a →
    ∃ b c : ℝ, (PaperSortedRoots f)[j]? = some b ∧
      (PaperSortedRoots f)[j + 1]? = some c ∧ b ≤ a ∧ a ≤ c
def PaperLargestRoot (p : Polynomial ℝ) (x : ℝ) : Prop :=
  x ∈ p.roots ∧ ∀ y : ℝ, y ∈ p.roots → y ≤ x
def claim_1 : Prop :=
  ∀ k : ℕ, 0 < k →
    ∀ f : Fin k → Polynomial ℝ,
      (∃ d : ℕ, ∀ i, (f i).natDegree = d) →
      (∀ i, PaperRealRooted (f i)) →
      (∀ i, 0 < (f i).leadingCoeff) →
      (∃ g : Polynomial ℝ, ∀ i, PaperInterlaces g (f i)) →
      ∃ i : Fin k, ∃ a b : ℝ,
        PaperLargestRoot (f i) a ∧
        PaperLargestRoot (Finset.univ.sum f) b ∧ a ≤ b

end Audit.A2678s10
