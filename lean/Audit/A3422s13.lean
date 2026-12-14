import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s13

def preserves (D : Type) (n : ℕ) (R : (Fin n → D) → Prop) (f : D → D) : Prop :=
  ∀ x : Fin n → D, R x → R (fun i => f (x i))

def claim_1 : Prop :=
  ∀ (D : Type) (n : ℕ) (R : (Fin n → D) → Prop) (σ : Equiv.Perm D),
    (∀ x : Fin n → D, R x → R (fun i => σ (x i)) ∧ R x → R (fun i => σ.symm (x i))) ↔
    (∀ x : Fin n → D, R x → R (fun i => σ (x i))) ∧
    (∀ x : Fin n → D, R x → R (fun i => σ.symm (x i)))

end Audit.A3422s13
