import Mathlib

set_option autoImplicit false

namespace Audit.A3081s39

def binomFamS (n r : ℕ) : Set (Finset ℕ) := {A | A ⊆ Finset.Icc 1 n ∧ A.card = r}
def swapSet (i j : ℕ) (A : Finset ℕ) : Finset ℕ := if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A
def claim_1 : Prop :=
  ∀ (n r : ℕ) (X Y : Finset ℕ) (z i j : ℕ) (G Gp : Set (Finset ℕ)) (Zp : Finset ℕ) (v u : ℕ) (W : Finset ℕ),
    1 ≤ r →
    2 * r < n →
    n > 2 * r →
    (X ∪ Y ∪ ({z} : Finset ℕ)) = Finset.Icc 1 n →
    Disjoint X Y →
    Disjoint X ({z} : Finset ℕ) →
    Disjoint Y ({z} : Finset ℕ) →
    X.card = r →
    G = insert X {H ∈ {H ∈ binomFamS n r | z ∈ H} | (H ∩ X).Nonempty} →
    Gp = {A | swapSet i j A ∈ G} →
    i ∈ X →
    j = z →
    Gp ≠ G →
    Zp ∈ Gp \ G →
    i ∈ Zp ∧ j ∉ Zp →
    insert j (Zp.erase i) ∈ G →
    i ∈ Zp →
    Zp ≠ X →
    v ∈ Zp \ ({i} : Finset ℕ) →
    u ∉ Zp ∪ ({j} : Finset ℕ) →
    (Zp ∩ X = ({i, v} : Finset ℕ) → u ∈ X) →
    z ∈ W ∧ u ∈ W →
    (W ∩ (X \ Zp)).Nonempty ∧ (W ∩ (Y \ Zp)).Nonempty →
    Disjoint W Zp →
    W ∈ G →
    insert i (W.erase j) ∈ Gp →
    (insert i (W.erase j)) ∩ (insert j ((insert u (Zp.erase v)).erase i)) = ∅ →
    (insert j ((insert u (Zp.erase v)).erase i)) ∉ Gp ∧ insert u (Zp.erase v) ∈ Gp

end Audit.A3081s39
