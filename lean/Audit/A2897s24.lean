import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s24

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ), 5 ≤ n →
  ∀ (V : Type) [Fintype V], Fintype.card V = n →
  ∀ (Adj : Fin (n - 1) → V → V → Prop),
    (∀ i x y, Adj i x y → Adj i y x) →
    (∀ i x, ¬ Adj i x x) →
    (∀ i x, (n : ℚ) / 2 ≤ ({v | Adj i x v}.ncard : ℚ)) →
  ∀ (C : Set V) (A : Set (V × V)),
    C.ncard = n - 1 →
    (∀ x ∈ C, (n : ℚ) / 2 - 1 ≤ ({z | (x, z) ∈ A}.ncard : ℚ)) →
    ((n : ℚ) - 1) * ((n : ℚ) / 2 - 1) ≤ (A.ncard : ℚ)

end Audit.A2897s24
