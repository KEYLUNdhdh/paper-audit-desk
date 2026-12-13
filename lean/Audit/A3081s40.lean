import Mathlib

set_option autoImplicit false

namespace Audit.A3081s40

def binomFam (n r : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powersetCard r

def kFamFor (n : ℕ) (X : Finset ℕ) : Finset (Finset ℕ) :=
  insert X ((binomFam n 3).filter fun G => (G ∩ X).card = 2)

def hFamFor (n r : ℕ) (X : Finset ℕ) (z : ℕ) : Finset (Finset ℕ) :=
  insert X (((binomFam n r).filter fun G => z ∈ G).filter fun G => (G ∩ X).card ≠ 0)

def swapSet (i j : ℕ) (A : Finset ℕ) : Finset ℕ :=
  insert j (A.erase i)

def claim_1 : Prop :=
  ∀ n r X Y z i j Gk GpK Gh GpH,
    X ∪ Y = Finset.Icc 1 n →
    Disjoint X Y →
    (∀ x, x ∈ X ∨ x ∈ Y → x ∈ Finset.Icc 1 n) →
    Gk = kFamFor n X →
    (∀ A, A ∈ GpK ↔ swapSet i j A ∈ Gk ∨ A ∈ Gk) →
    Gh = hFamFor n r X z →
    (∀ A, A ∈ GpH ↔ swapSet i j A ∈ Gh ∨ A ∈ Gh) →
    let sameK := (i ∈ X ∧ j ∈ X) ∨ (i ∈ Y ∧ j ∈ Y);
    let sameH := (i ∈ X ∧ j ∈ X) ∨ (i ∈ Y ∧ j ∈ Y) ∨ (i = z ∧ j = z);
    (sameK → GpK = Gk) ∧
    (sameH → GpH = Gh) ∧
    ((i ∈ X ∧ j ∈ Y) → GpK = kFamFor n (insert j (X.erase i))) ∧
    ((i ∈ Y ∧ j ∈ X) → GpK = kFamFor n (insert i (X.erase j))) ∧
    ((i ∈ X ∧ j ∈ Y) → GpH = hFamFor n r (insert j (X.erase i)) z) ∧
    ((i ∈ Y ∧ j ∈ X) → GpH = hFamFor n r (insert i (X.erase j)) z) ∧
    ((i ∈ X ∧ j = z) → GpH = hFamFor n r (insert z (X.erase i)) i) ∧
    ((i = z ∧ j ∈ X) → GpH = hFamFor n r (insert i (X.erase j)) z) ∧
    ((i ∈ Y ∧ j = z) → GpH = hFamFor n r X i) ∧
    ((i = z ∧ j ∈ Y) → GpH = hFamFor n r X j)

end Audit.A3081s40
