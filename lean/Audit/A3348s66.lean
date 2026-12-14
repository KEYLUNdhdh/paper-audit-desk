import Mathlib

set_option autoImplicit false

namespace Audit.A3348s66

def claim_1 : Prop := ∀ {F : Type*} [Field F] {n : Nat}, 0 < n → ∀ (x : Fin n → F), Function.Injective x → ∀ (u : Fin n → F), ∃! p : Polynomial F, p.natDegree ≤ n - 1 ∧ ∀ i, p.eval (x i) = u i

end Audit.A3348s66
