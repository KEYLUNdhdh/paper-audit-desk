import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s23

def HomR {α β : Type*} (R : α → α → Prop) (S : β → β → Prop) :=
  { f : α → β // ∀ a b, R a b → S (f a) (f b) }
def Wt {α : Type*} [Fintype α] {β : Type*} (lam : β → ℝ) (f : α → β) : ℝ :=
  ∏ v, lam (f v)
def claim_1 : Prop :=
  ∀ (ell : ℕ), 5 ≤ ell → ∀ (lam : Fin 3 → ℝ),
    ∃ φ : HomR (fun a b : Fin (2 * ell) × Fin 3 => a.1 = b.1 ∧ a.2 ≠ b.2) (fun a b : Fin 3 => a ≠ b) →
        HomR (fun a b : (Fin ell × Fin 3) × Bool => a.2 ≠ b.2 ∧ a.1.1 = b.1.1 ∧ a.1.2 ≠ b.1.2) (fun a b : Fin 3 => a ≠ b),
      Function.Injective φ ∧
      ∀ f, Wt lam (φ f).1 = Wt lam f.1

end Audit.A3613s23
