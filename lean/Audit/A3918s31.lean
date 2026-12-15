import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3918s31

def intervalNs (n : ℕ) : Finset ℕ := Finset.Icc 1 n
def binomFam (n r : ℕ) : Finset (Finset ℕ) := (intervalNs n).powersetCard r
def intersectingFam (F : Finset (Finset ℕ)) : Prop := ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty
def shiftSet (i j : ℕ) (A : Finset ℕ) : Finset ℕ := if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A
def shiftFam (i j : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.image (fun A => if shiftSet i j A ∈ F then A else shiftSet i j A)
def shiftedFam (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ i ∈ intervalNs n, ∀ j ∈ intervalNs n, j < i → shiftFam i j F = F
def xVal (F : Finset ℕ) (j : ℕ) : ℤ :=
  ((F \ intervalNs j).card : ℤ) - ((F ∩ intervalNs j).card : ℤ)
def claim_1 : Prop :=
  ∀ n r : ℕ, r ≤ n → 2 * r ≤ n →
    ∀ Fam : Finset (Finset ℕ), ∀ F2 : Finset ℕ, ∀ k : ℕ,
      Fam ⊆ binomFam n r → shiftedFam n Fam → intersectingFam Fam →
      F2 ∈ Fam →
      (F2 ∩ intervalNs (2 * k)).card = k →
      (∀ m : ℕ, (F2 ∩ intervalNs (2 * m)).card = m → m ≤ k) →
      xVal F2 (2 * k) = 0 ∧ 0 < xVal F2 n ∧ ∀ j : ℕ, |xVal F2 j - xVal F2 (j + 1)| = 1

end Audit.A3918s31
