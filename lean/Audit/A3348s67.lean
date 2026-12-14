import Mathlib

set_option autoImplicit false

namespace Audit.A3348s67

def claim_1 : Prop := ∀ {F : Type*} [Field F] {n : Nat}, 0 < n → ∀ (x : Fin n → F), Function.Injective x → ∀ (u : Fin n → F), ∃! p : Polynomial F, (∀ i, p.eval (x i) = u i) ∧ p = ∑ i, Polynomial.C (u i) * (∏ j ∈ Finset.univ \ {i}, (Polynomial.X - Polynomial.C (x j))) * Polynomial.C ((∏ j ∈ Finset.univ \ {i}, (x i - x j))⁻¹)

end Audit.A3348s67
