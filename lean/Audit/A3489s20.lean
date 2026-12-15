import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s20

def claim_1 : Prop :=
  ∀ (N : ℕ) (hN : 0 < N),
  let rev : (Fin N → ℤ) → (Fin N → ℤ) := fun s => fun i => s ⟨N - 1 - i.val, by omega⟩
  let comp : (Fin N → ℤ) → (Fin N → ℤ) := fun s => fun i => -s i
  let alt : (Fin N → ℤ) → (Fin N → ℤ) := fun s => fun i => (-1 : ℤ) ^ (i.val + 1) * s i
  (Even N → ∃ (s : Fin N → ℤ), (∀ i, s i = 1 ∨ s i = -1) ∧ rev (alt s) ≠ alt (rev s)) ∧
  (Odd N → ∀ (s : Fin N → ℤ), (∀ i, s i = 1 ∨ s i = -1) →
    rev (rev s) = s ∧ comp (comp s) = s ∧ alt (alt s) = s ∧
    rev (alt s) = alt (rev s) ∧
    rev (comp s) = comp (rev s) ∧
    comp (alt s) = alt (comp s))

end Audit.A3489s20
