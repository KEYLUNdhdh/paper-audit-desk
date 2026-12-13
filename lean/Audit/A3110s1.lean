import Mathlib

set_option autoImplicit false

namespace Audit.A3110s1

def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Finite G],
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (pn : ι → ℕ) (nn : ι → ℕ) (e : ∀ i, Fin (nn i) → ℕ),
      (∀ i, Nat.Prime (pn i)) ∧
      (∀ i j, 1 ≤ e i j) ∧
      (∀ i, Monotone (e i)) ∧
      Nonempty (G ≃+ ∀ i, ∀ j : Fin (nn i), ZMod ((pn i) ^ (e i j)))

end Audit.A3110s1
