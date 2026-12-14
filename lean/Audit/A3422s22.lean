import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s22

def CloneFam (D : Type) : Type := ∀ n : ℕ, Set ((Fin n → D) → D)
def IsClone (D : Type) (C : CloneFam D) : Prop :=
  (∀ n : ℕ, ∀ i : Fin n, (fun x : Fin n → D => x i) ∈ C n) ∧
  ∀ m n : ℕ, ∀ f : (Fin n → D) → D, ∀ g : Fin n → (Fin m → D) → D,
    f ∈ C n → (∀ j : Fin n, g j ∈ C m) → (fun x : Fin m → D => f (fun j : Fin n => g j x)) ∈ C m
def IsLocallyClosed (D : Type) (C : CloneFam D) : Prop :=
  ∀ n : ℕ, ∀ f : (Fin n → D) → D,
    (∀ F : Finset (Fin n → D), ∃ g : (Fin n → D) → D, g ∈ C n ∧ ∀ x : Fin n → D, x ∈ F → g x = f x) →
    f ∈ C n
def CloneLE (D : Type) (C E : CloneFam D) : Prop := ∀ n : ℕ, C n ⊆ E n
def CloneLT (D : Type) (C E : CloneFam D) : Prop := CloneLE D C E ∧ ¬ CloneLE D E C
def MinimalAbove (D : Type) (C E : CloneFam D) : Prop :=
  IsClone D C ∧ IsLocallyClosed D C ∧ IsClone D E ∧ IsLocallyClosed D E ∧ CloneLT D C E ∧
  ∀ R : CloneFam D, IsClone D R → IsLocallyClosed D R → CloneLT D C R → CloneLE D R E → R = E
def GeneratedBySingle (D : Type) (C E : CloneFam D) : Prop :=
  ∃ n : ℕ, ∃ f : (Fin n → D) → D, f ∉ C n ∧ IsClone D E ∧ IsLocallyClosed D E ∧
    CloneLE D C E ∧ f ∈ E n ∧
    ∀ R : CloneFam D, IsClone D R → IsLocallyClosed D R → CloneLE D C R → f ∈ R n → CloneLE D E R
def claim_1 : Prop :=
  ∀ (D : Type) (C E : CloneFam D), MinimalAbove D C E → GeneratedBySingle D C E

end Audit.A3422s22
