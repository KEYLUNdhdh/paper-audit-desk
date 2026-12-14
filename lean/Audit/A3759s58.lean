import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s58

noncomputable def rankSet (k : ℕ) (F : Type) [Field F] (A : Finset (Fin k → F)) : ℕ :=
  Module.finrank F (Submodule.span F (↑A : Set (Fin k → F)))

def locLe (k r : ℕ) (F : Type) [Field F] (C : Finset (Fin k → F)) (c : Fin k → F) : Prop :=
  ∃ R ⊆ C, R.card ≤ r ∧ ∃ f : (Fin k → F) → F, c = ∑ v ∈ R, f v • v

def infoLoc (k r : ℕ) (F : Type) [Field F] (C : Finset (Fin k → F)) : Prop :=
  ∃ I ⊆ C, rankSet k F I = k ∧ ∀ c ∈ I, locLe k r F C c

def distCond (k n d : ℕ) (F : Type) [Field F] (C : Finset (Fin k → F)) : Prop :=
  ∀ S ⊆ C, (rankSet k F S : ℤ) ≤ (k : ℤ) - 1 → (S.card : ℤ) ≤ (n : ℤ) - (d : ℤ)

def claim_1 : Prop :=
  ∀ (n k d r : ℕ) (F : Type) [Field F] (C : Finset (Fin k → F)) (I : Finset (Fin k → F)),
    0 < k → 0 < r → k ≤ n → C.card = n → rankSet k F C = k →
    I ⊆ C → rankSet k F I = k →
    (∀ c ∈ I, locLe k r F C c) →
    distCond k n d F C →
    (∀ A ⊆ C, (rankSet k F A : ℤ) ≤ (k : ℤ) - 2 →
      ∃ c ∈ I, c ∉ Submodule.span F (↑A : Set (Fin k → F))) ∧
    (∃ (Seq : ℕ → Finset (Fin k → F)) (l : ℕ),
      Seq l ⊆ C ∧
      (rankSet k F (Seq l) : ℤ) = (k : ℤ) - 1 ∧
      ((k + r - 1) / r : ℤ) + (d : ℤ) - 2 ≤ (Seq l).card ∧
      (Seq l).card ≤ n - d ∧
      ((Seq l).card : ℤ) ≤ (n : ℤ) - (d : ℤ)) ∧
    (n : ℤ) - (k : ℤ) ≥ ((k + r - 1) / r : ℤ) + (d : ℤ) - 2

end Audit.A3759s58
