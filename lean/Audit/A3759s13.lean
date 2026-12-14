import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s13

def IsKCore {F : Type} [Field F] {n k : Nat} (L : Submodule F (Fin n → F)) (S : Finset (Fin n)) : Prop :=
  S.card = k ∧ ∀ v, v ∈ L → ∀ i, v i ≠ 0 → i ∉ S

def InGenPos {F : Type} [Field F] {n : Nat} (k : Nat) (L : Submodule F (Fin n → F)) (c : Fin n → (Fin k → F)) : Prop :=
  (∀ v, v ∈ L → ∑ i, v i • c i = 0) ∧ ∀ S, IsKCore (k := k) L S → Module.finrank F (Submodule.span F (c '' (S : Set (Fin n)))) = k

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k : Nat), 0 < k →
    k * n ^ k < Fintype.card F →
    ∀ L : Submodule F (Fin n → F),
      ∃ c : Fin n → (Fin k → F), InGenPos k L c

end Audit.A3759s13
