import Mathlib

set_option autoImplicit false

namespace Audit.A3348s68

def claim_1 : Prop := ∀ {F : Type*} [Field F] {n k : Nat}, 1 ≤ k → k ≤ n → ∀ (x : Fin n → F), Function.Injective x → ∀ (u : Fin n → F) (p : Polynomial F), p.natDegree ≤ n - 1 → (∀ i, p.eval (x i) = u i) → ((∃ f : Polynomial F, f.natDegree ≤ k - 1 ∧ ∀ i, f.eval (x i) = u i) ↔ p.natDegree ≤ k - 1)

end Audit.A3348s68
