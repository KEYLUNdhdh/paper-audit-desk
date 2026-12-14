import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s11

def PerfectStateTransferAt (d : ℕ) (theta : Fin (d + 1) → ℤ) (t : ℝ) : Prop :=
  ∃ gamma : ℂ, ∀ i, Complex.exp (Complex.I * (t : ℂ) * (theta i : ℂ)) = gamma ∧ Complex.exp (Complex.I * (t : ℂ) * (-(theta i : ℂ))) = -gamma
def claim_1 : Prop :=
  ∀ (d n : ℕ) (theta : Fin (d + 1) → ℤ) (f : Fin (d + 1) → ℕ) (m : Fin (d + 1) → ℤ),
    StrictAnti theta →
    (∀ i, theta i = (2 : ℤ) ^ (f i) * m i) →
    (∀ i, Odd (m i)) →
    ∀ u : Fin n,
      ((∃ t : ℝ, PerfectStateTransferAt d theta t) ↔
        ((∃ a : ℕ, ∀ i, f i = a) ∧ ∀ i j, m i ≡ m j [ZMOD 4])) ∧
      (((∃ a : ℕ, ∀ i, f i = a) ∧ ∀ i j, m i ≡ m j [ZMOD 4]) →
        PerfectStateTransferAt d theta
          (Real.pi / (2 * (Finset.univ.gcd (fun i => Int.natAbs (theta i)) : ℝ))))

end Audit.A3528s11
