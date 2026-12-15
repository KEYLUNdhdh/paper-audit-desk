import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s15

def claim_1 : Prop :=
  ∀ (A : Type) [Ring A] (C M : Type) (sigma : C) (T : M)
    (Dge0 OrthLe0 : Set C) (Tcirc : Set M) (ModEmb : Set C)
    (H0of : C → M) (emb : M → C) (Is2Term : C → Prop) (IsH0 : C → M → Prop),
    Is2Term sigma → IsH0 sigma T →
    ((∀ X : C, X ∈ Dge0 → (X ∈ OrthLe0 ↔ H0of X ∈ Tcirc)) ∧
    (∀ m : M, m ∈ Tcirc ↔ emb m ∈ OrthLe0 ∩ ModEmb))

end Audit.A2919s15
