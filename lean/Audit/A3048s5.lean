import Mathlib

set_option autoImplicit false

namespace Audit.A3048s5

def claim_1 : Prop :=
  ∀ n : ℕ, Nat.Prime (2 * n - 1) →
    (∀ X : Finset (ZMod (2 * n - 1)), X.Nonempty → (X : Set (ZMod (2 * n - 1))) ≠ Set.univ →
      ∀ χ : AddChar (ZMod (2 * n - 1)) ℂ, ∑ g ∈ X, χ g ≠ 0) ∧
    (∀ Q : ZMod (2 * n - 1) → ℂ, Q ≠ 0 → Q ≠ 1 →
      (∀ g, 0 ≤ (Q g).re) → (∀ g, (Q g).re ≤ 1) → star Q = Q → Q * Q = Q →
      Submodule.span ℂ {f : ZMod (2 * n - 1) → ℂ | ∃ k : ZMod (2 * n - 1), f = fun x => Q (x + k)} = ⊤)

end Audit.A3048s5
