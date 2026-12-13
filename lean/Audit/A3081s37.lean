import Mathlib

set_option autoImplicit false

namespace Audit.A3081s37

def binomFamS (n r : ℕ) : Set (Finset ℕ) := {A | A ⊆ Finset.Icc 1 n ∧ A.card = r}
def canonH (n r : ℕ) : Set (Finset ℕ) := insert (Finset.Icc 2 (r + 1)) {F ∈ binomFamS n r | 1 ∈ F ∧ (F ∩ Finset.Icc 2 (r + 1)).Nonempty}
def swapSet (i j : ℕ) (A : Finset ℕ) : Finset ℕ := if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A
def IsoFam (A B : Set (Finset ℕ)) : Prop := ∃ σ : ℕ ≃ ℕ, ∀ S : Finset ℕ, S ∈ A ↔ S.image (⇑σ) ∈ B
def claim_1 : Prop :=
  ∀ (n r : ℕ) (X Y : Finset ℕ) (z i j : ℕ) (G Gp : Set (Finset ℕ)),
    1 ≤ r →
    2 * r < n →
    (X ∪ Y ∪ ({z} : Finset ℕ)) = Finset.Icc 1 n →
    Disjoint X Y →
    Disjoint X ({z} : Finset ℕ) →
    Disjoint Y ({z} : Finset ℕ) →
    X.card = r →
    G = insert X {H ∈ {H ∈ binomFamS n r | z ∈ H} | (H ∩ X).Nonempty} →
    Gp = {A | swapSet i j A ∈ G} →
    let Xp : Finset ℕ := insert i (X.erase j);
    i ∈ X →
    j = z →
    Gp ≠ G →
    Gp = insert Xp {H ∈ {H ∈ binomFamS n r | i ∈ H} | (H ∩ Xp).Nonempty} ∧ IsoFam Gp (canonH n r)

end Audit.A3081s37
