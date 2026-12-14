import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s19

def Preserve {D : Type} (R : ∀ k : ℕ, (Fin k → D) → Prop) (α : Equiv.Perm D) : Prop :=
  ∀ k : ℕ, ∀ t : Fin k → D, R k t ↔ R k (fun j => α (t j))
def claim_1 : Prop :=
  ∀ (D : Type) (R : ∀ k : ℕ, (Fin k → D) → Prop) (n : ℕ) (c : Fin n → D),
    ∃ A : Subgroup (Equiv.Perm D), ∃ H : Subgroup (Equiv.Perm D),
      (∀ α : Equiv.Perm D, α ∈ A ↔ Preserve R α) ∧
      (∀ α : Equiv.Perm D, α ∈ H ↔ α ∈ A ∧ ∀ i : Fin n, α (c i) = c i) ∧
      H ≤ A ∧
      ∀ α : Equiv.Perm D, α ∈ H →
        ∃ F : Finset D, ∀ β : Equiv.Perm D, (∀ x : D, x ∈ F → β x = α x) → β ∈ H

end Audit.A3422s19
