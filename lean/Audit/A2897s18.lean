import Mathlib

set_option autoImplicit false

namespace Audit.A2897s18

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → Even n →
  ∀ (V : Type) [Fintype V], Fintype.card V = n →
  ∀ (Adj : Fin (n / 2) → V → V → Prop),
    (∀ i x y, Adj i x y → Adj i y x) →
    (∀ i x, ¬ Adj i x x) →
    (∀ i x, (n : ℚ) / 2 ≤ ({v | Adj i x v}.ncard : ℚ)) →
    ∃ (ℓ : ℕ) (e : Fin ℓ → V × V) (φ : Fin ℓ → Fin (n / 2)),
      ℓ = n / 2 - 1 ∧ Function.Injective φ ∧
      (∀ k, Adj (φ k) (e k).1 (e k).2) ∧
      (∀ k, (e k).1 ≠ (e k).2) ∧
      (∀ k l, k ≠ l → (e k).1 ≠ (e l).1 ∧ (e k).1 ≠ (e l).2 ∧
        (e k).2 ≠ (e l).1 ∧ (e k).2 ≠ (e l).2)

end Audit.A2897s18
