import Mathlib
import Audit.A2568
import Audit.A2568s2

set_option autoImplicit false

namespace Sub.S2568s2

theorem solution : Audit.A2568.claim_2 ↔ Audit.A2568s2.claim_1 := by
  have hhom : (algebraMap ℝ ℂ) = Complex.ofRealHom := by
    ext r
    simp
  have conv : ∀ {m : ℕ} (q : MvPolynomial (Fin m) ℝ) (z : Fin m → ℂ),
      MvPolynomial.eval z (MvPolynomial.map (algebraMap ℝ ℂ) q) =
        MvPolynomial.eval₂ Complex.ofRealHom z q := by
    intro m q z
    rw [← hhom, MvPolynomial.eval₂_eq_eval_map]
  have key : ∀ {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ) (a : ℝ) (w : Fin n → ℂ),
      MvPolynomial.eval₂ Complex.ofRealHom w (Audit.A2568s2.restrictedPoly a p) =
        MvPolynomial.eval₂ Complex.ofRealHom (Fin.cons (a : ℂ) w) p := by
    intro n p a w
    induction p using MvPolynomial.induction_on with
    | C b =>
      have hC : Audit.A2568s2.restrictedPoly a (MvPolynomial.C b : MvPolynomial (Fin (n + 1)) ℝ) =
          (MvPolynomial.C b : MvPolynomial (Fin n) ℝ) := by
        simp [Audit.A2568s2.restrictedPoly]
      rw [hC]
      simp
    | add p q hp hq =>
      have hadd : Audit.A2568s2.restrictedPoly a (p + q) =
          Audit.A2568s2.restrictedPoly a p + Audit.A2568s2.restrictedPoly a q := by
        simp [Audit.A2568s2.restrictedPoly]
      rw [hadd, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, hp, hq]
    | mul_X p j hp =>
      have hmul : Audit.A2568s2.restrictedPoly a (p * MvPolynomial.X j) =
          Audit.A2568s2.restrictedPoly a p *
            Audit.A2568s2.restrictedPoly a (MvPolynomial.X j) := by
        simp [Audit.A2568s2.restrictedPoly]
      rw [hmul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, hp]
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · have hX : Audit.A2568s2.restrictedPoly a (MvPolynomial.X (0 : Fin (n + 1))) =
            MvPolynomial.C a := by
          simp [Audit.A2568s2.restrictedPoly]
        rw [hX]
        simp
      · have hX : Audit.A2568s2.restrictedPoly a (MvPolynomial.X (Fin.succ i)) =
            MvPolynomial.X i := by
          simp [Audit.A2568s2.restrictedPoly, Fin.cons_succ]
        rw [hX]
        simp [Fin.cons_succ]
  constructor
  · intro h n p a hp w hw
    have hw' : Audit.A2568.upper w := hw
    have hp' : ∀ z : Fin (n + 1) → ℂ, Audit.A2568.upper z →
        MvPolynomial.eval₂ Complex.ofRealHom z p ≠ 0 := by
      intro z hz
      have hz' : ∀ i, 0 < (z i).im := hz
      rw [← conv]
      exact hp z hz'
    rw [conv, key]
    exact h n p a hp' w hw'
  · intro h n p a hp w hw
    have hw' : ∀ i, 0 < (w i).im := hw
    have hp' : Audit.A2568s2.IsRealStable p := by
      intro z hz
      have hz' : Audit.A2568.upper z := hz
      rw [conv]
      exact hp z hz'
    rw [← key, ← conv]
    exact h n p a hp' w hw'

end Sub.S2568s2
