import Mathlib

set_option autoImplicit false

namespace Audit.A2974s1

def frac (a b : Nat) : ℚ := (a : ℚ) / (b : ℚ)

def deletedFamily (m : Nat) (F : Finset (Finset (Fin m))) (i : Fin m) : Finset (Finset (Fin m)) :=
  F.image (fun A => A.erase i)

def containingFamily (m : Nat) (F : Finset (Finset (Fin m))) (j : Fin m) : Finset (Finset (Fin m)) :=
  F.filter (fun A => j ∈ A)

def claim_1 : Prop :=
  ∀ (m : Nat) (F : Finset (Finset (Fin m))) (i j : Fin m),
    2 ≤ m →
    F.Nonempty →
    (∀ A B : Finset (Fin m), A ∈ F → B ∈ F → A ∪ B ∈ F) →
    F.biUnion id = Finset.univ →
    i ≠ j →
    ∀ c : ℚ, 0 < c → c ≤ 1 →
      frac (containingFamily m F j).card
          (deletedFamily m F i).card ≥ c →
      frac (containingFamily m F j).card F.card ≥
        1 / (1 + 2 * (1 - c) / c)

end Audit.A2974s1
