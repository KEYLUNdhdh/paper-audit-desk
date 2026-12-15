import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s15

noncomputable def localFactor (D p : ℕ) (P : MvPolynomial (Fin D) ℤ) : ℝ :=
  (Nat.card {x : Fin D → ZMod p // MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom (ZMod p)) P) = 0} : ℝ) / ((p : ℝ) ^ D)

def claim_1 : Prop :=
  ∀ D d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : MvPolynomial (Fin D) ℤ) (p : ℕ) (i : Fin D)
    (P0 P1 : MvPolynomial (Fin D) (ZMod p)),
    p.Prime →
    P.totalDegree ≤ d →
    1 ≤ i.val + 1 →
    i.val + 1 ≤ d →
    MvPolynomial.map (Int.castRingHom (ZMod p)) P = P1 * MvPolynomial.X i + P0 →
    i ∉ P0.vars →
    i ∉ P1.vars →
    P1 ≠ 0 →
    IsCoprime P1 P0 →
    |localFactor D p P - 1 / (p : ℝ)| ≤ C / ((p : ℝ) ^ 2)

end Audit.A3138s15
