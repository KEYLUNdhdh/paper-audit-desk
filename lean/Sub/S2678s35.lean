import Mathlib
import Audit.A2678
import Audit.A2678s35

set_option autoImplicit false

namespace Sub.S2678s35

theorem solution : Audit.A2678.claim_35 ↔ Audit.A2678s35.claim_1 := by
  constructor
  · intro h35
    intro m p z i hpS hzS
    have hp' : Audit.A2678.realStable p := by
      intro w hw
      rw [MvPolynomial.eval₂_eq_eval_map]
      exact hpS w hw
    have hz' : Audit.A2678.isAbove p z := by
      intro t ht
      exact hzS t ht
    have evalRgen : ∀ (t : ℝ) (p' : MvPolynomial (Fin m) ℝ),
        Polynomial.eval t (Audit.A2678s35.RestrictionPoly p' z i) =
          MvPolynomial.eval (Function.update z i t) p' := by
      intro t p'
      induction p' using MvPolynomial.induction_on with
      | C a => simp [Audit.A2678s35.RestrictionPoly]
      | add p q hp hq =>
        simp only [Audit.A2678s35.RestrictionPoly] at hp hq ⊢
        simp [hp, hq]
      | mul_X p j hp =>
        simp only [Audit.A2678s35.RestrictionPoly] at hp ⊢
        by_cases hji : j = i
        · subst hji
          simp [hp]
        · have hjup : Function.update z i t j = z j := Function.update_of_ne hji _ _
          simp [hp, hji, hjup]
    have H := h35 m p z i hp' hz'
    dsimp only at H
    obtain ⟨r, l, c, hc, hprod, hne, hb1, hb2⟩ := H
    have hprodt : ∀ t : ℝ, MvPolynomial.eval (Function.update z i t) p =
        c * ∏ j, (t - l j) := hprod
    have hfact : Audit.A2678s35.RestrictionPoly p z i =
        Polynomial.C c * ∏ j, (Polynomial.X - Polynomial.C (l j)) := by
      apply Polynomial.funext
      intro t
      rw [evalRgen t p, hprodt t, Polynomial.eval_mul, Polynomial.eval_C]
      first
        | rw [Polynomial.eval_finsetProd]
        | rw [Polynomial.eval_prod]
        | rw [← Polynomial.coe_evalRingHom, map_prod]
      simp
    have hzero : ∀ j, Polynomial.eval (l j) (Audit.A2678s35.RestrictionPoly p z i) = 0 := by
      intro j
      rw [evalRgen (l j) p, hprodt (l j)]
      have hzprod : (∏ k, (l j - l k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      rw [hzprod, mul_zero]
    have hfun : (fun t : ℝ => MvPolynomial.eval (Function.update z i t) p) =
        fun t : ℝ => Polynomial.eval t (Audit.A2678s35.RestrictionPoly p z i) := by
      funext t
      exact (evalRgen t p).symm
    have hderiv_eq : deriv (fun t : ℝ => MvPolynomial.eval (Function.update z i t) p) (z i) =
        Polynomial.eval (z i) (Polynomial.derivative (Audit.A2678s35.RestrictionPoly p z i)) := by
      rw [hfun]
      exact ((Audit.A2678s35.RestrictionPoly p z i).hasDerivAt (z i)).deriv
    have hbar1' : Audit.A2678s35.BarrierPhi p i z =
        deriv (fun t : ℝ => MvPolynomial.eval (Function.update z i t) p) (z i) /
          MvPolynomial.eval (Function.update z i (z i)) p := hb1
    have hbar2' : deriv (fun t : ℝ => MvPolynomial.eval (Function.update z i t) p) (z i) /
          MvPolynomial.eval (Function.update z i (z i)) p =
        ∑ j, 1 / (z i - l j) := hb2
    have hcomp4 : Audit.A2678s35.BarrierPhi p i z =
        Polynomial.eval (z i) (Polynomial.derivative (Audit.A2678s35.RestrictionPoly p z i)) /
          Polynomial.eval (z i) (Audit.A2678s35.RestrictionPoly p z i) := by
      rw [hbar1', hderiv_eq, ← evalRgen (z i) p]
    have hcomp5 : Audit.A2678s35.BarrierPhi p i z = ∑ j, (z i - l j)⁻¹ := by
      rw [hbar1', hbar2']
      apply Finset.sum_congr rfl
      intro j _
      rw [one_div]
    refine ⟨r, l, c, hc, hfact, hzero, fun t => evalRgen t p, hcomp4, hcomp5⟩
  · intro _
    exact Audit.A2678.prove_claim_35

end Sub.S2678s35
