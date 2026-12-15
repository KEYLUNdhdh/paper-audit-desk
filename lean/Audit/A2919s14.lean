import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s14

def claim_1 : Prop :=
  ∀ (A : Type) [Ring A] (C M : Type) (sigma : C) (T : M)
    (Dle0 OrthGt0 : Set C) (Dsigma : Set M) (ModEmb : Set C)
    (H0of : C → M) (emb : M → C) (Is2Term : C → Prop) (IsH0 : C → M → Prop),
    Is2Term sigma → IsH0 sigma T →
    ((∀ X : C, X ∈ Dle0 → (X ∈ OrthGt0 ↔ H0of X ∈ Dsigma)) ∧
    (∀ m : M, m ∈ Dsigma ↔ emb m ∈ OrthGt0 ∩ ModEmb))

end Audit.A2919s14
