import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s18

def Homog {D : Type} (SameType : ∀ n : Nat, (Fin n → D) → (Fin n → D) → Prop) (Aut : (D ≃ D) → Prop) : Prop :=
  ∀ n : Nat, ∀ a b : Fin n → D, SameType n a b → ∃ α : D ≃ D, Aut α ∧ ∀ i, α (a i) = b i
def ExpandedSameType {D : Type} (SameType : ∀ n : Nat, (Fin n → D) → (Fin n → D) → Prop) (m : Nat) (c : Fin m → D) : ∀ n : Nat, (Fin n → D) → (Fin n → D) → Prop :=
  fun n a b => SameType (n + m) (Fin.addCases a c) (Fin.addCases b c)
def claim_1 : Prop :=
  ∀ (D : Type) (SameType : ∀ n : Nat, (Fin n → D) → (Fin n → D) → Prop) (Aut : (D ≃ D) → Prop) (m : Nat) (c : Fin m → D),
    Homog SameType Aut →
    Homog (ExpandedSameType SameType m c) (fun α => Aut α ∧ ∀ i, α (c i) = c i)

end Audit.A3422s18
