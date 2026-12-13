import Mathlib
import Audit.A2580
import Audit.A2580s35

set_option autoImplicit false

namespace Sub.S2580s35

theorem auxEvalRest {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    Polynomial.eval t (Audit.A2580s35.Restriction p z i) =
      MvPolynomial.eval (Function.update z i t) p := by
  have hadd : ∀ a b : MvPolynomial (Fin m) ℝ,
      Audit.A2580s35.Restriction (a + b) z i =
        Audit.A2580s35.Restriction a z i + Audit.A2580s35.Restriction b z i := by
    intro a b
    simp [Audit.A2580s35.Restriction]
  have hmul : ∀ a b : MvPolynomial (Fin m) ℝ,
      Audit.A2580s35.Restriction (a * b) z i =
        Audit.A2580s35.Restriction a z i * Audit.A2580s35.Restriction b z i := by
    intro a b
    simp [Audit.A2580s35.Restriction]
  have hX : ∀ j : Fin m, Audit.A2580s35.Restriction (MvPolynomial.X j) z i =
      if j = i then Polynomial.X else Polynomial.C (z j) := by
    intro j
    simp [Audit.A2580s35.Restriction]
  induction p using MvPolynomial.induction_on with
  | C a => simp [Audit.A2580s35.Restriction]
  | add p q hp hq =>
      rw [hadd, Polynomial.eval_add, MvPolynomial.eval_add, hp, hq]
  | mul_X p j hp =>
      rw [hmul, hX, Polynomial.eval_mul, MvPolynomial.eval_mul, hp]
      by_cases e : j = i
      · subst e
        simp
      · simp [e]

theorem auxDerivRest {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) (i : Fin m) :
    Polynomial.derivative (Audit.A2580s35.Restriction p z i) =
      Audit.A2580s35.Restriction (MvPolynomial.pderiv i p) z i := by
  have hadd : ∀ a b : MvPolynomial (Fin m) ℝ,
      Audit.A2580s35.Restriction (a + b) z i =
        Audit.A2580s35.Restriction a z i + Audit.A2580s35.Restriction b z i := by
    intro a b
    simp [Audit.A2580s35.Restriction]
  have hmul : ∀ a b : MvPolynomial (Fin m) ℝ,
      Audit.A2580s35.Restriction (a * b) z i =
        Audit.A2580s35.Restriction a z i * Audit.A2580s35.Restriction b z i := by
    intro a b
    simp [Audit.A2580s35.Restriction]
  have hX : ∀ j : Fin m, Audit.A2580s35.Restriction (MvPolynomial.X j) z i =
      if j = i then Polynomial.X else Polynomial.C (z j) := by
    intro j
    simp [Audit.A2580s35.Restriction]
  induction p using MvPolynomial.induction_on with
  | C a => simp [Audit.A2580s35.Restriction]
  | add p q hp hq =>
      rw [hadd, Polynomial.derivative_add, hp, hq]
      simp [hadd]
  | mul_X p j hp =>
      rw [hmul, Polynomial.derivative_mul, hp, MvPolynomial.pderiv_mul, hadd, hmul, hmul, hX]
      by_cases e : j = i
      · subst e
        simp [Audit.A2580s35.Restriction, add_comm]
      · simp [Audit.A2580s35.Restriction, e, MvPolynomial.pderiv_X_of_ne e]

theorem auxEvalAtZ {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) (i : Fin m) :
    Polynomial.eval (z i) (Audit.A2580s35.Restriction p z i) = MvPolynomial.eval z p := by
  rw [auxEvalRest, Function.update_eq_self]

theorem auxDerivEvalAtZ {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) (i : Fin m) :
    Polynomial.eval (z i) (Polynomial.derivative (Audit.A2580s35.Restriction p z i)) =
      MvPolynomial.eval z (MvPolynomial.pderiv i p) := by
  rw [auxDerivRest, auxEvalRest, Function.update_eq_self]

theorem auxDerivSlice {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) (i : Fin m) :
    deriv (fun t => MvPolynomial.eval (Function.update z i t) p) (z i) =
      MvPolynomial.eval z (MvPolynomial.pderiv i p) := by
  have hfun : (fun t => MvPolynomial.eval (Function.update z i t) p) =
      fun t => Polynomial.eval t (Audit.A2580s35.Restriction p z i) :=
    funext fun t => (auxEvalRest p z i t).symm
  rw [hfun, (Polynomial.hasDerivAt (Audit.A2580s35.Restriction p z i) (z i)).deriv,
    auxDerivEvalAtZ]

theorem auxBarrierRest {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) (i : Fin m) :
    Audit.A2580s35.Barrier p z i =
      Polynomial.eval (z i) (Polynomial.derivative (Audit.A2580s35.Restriction p z i)) /
        Polynomial.eval (z i) (Audit.A2580s35.Restriction p z i) := by
  unfold Audit.A2580s35.Barrier
  rw [auxDerivSlice, auxDerivEvalAtZ, auxEvalAtZ]

theorem auxStableEq {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (z : Fin m → ℂ) :
    MvPolynomial.eval₂ Complex.ofRealHom z p =
      MvPolynomial.eval z (MvPolynomial.map (algebraMap ℝ ℂ) p) := by
  have hhom : (algebraMap ℝ ℂ) = Complex.ofRealHom := by
    ext r
    simp
  rw [MvPolynomial.eval₂_eq_eval_map, ← hhom]

theorem auxStableIff {m : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    Audit.A2580.realStable p ↔ Audit.A2580s35.IsRealStable p := by
  constructor
  · intro h z hz
    have hne := h z hz
    rwa [auxStableEq] at hne
  · intro h z hz
    have hne := h z hz
    rwa [← auxStableEq] at hne

theorem auxAboveIff {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) :
    Audit.A2580.isAbove p z ↔ Audit.A2580s35.IsAbove p z := by
  constructor <;> intro h t ht
  · simpa [Audit.A2580.isAbove, Audit.A2580.valR, Audit.A2580s35.IsAbove, Pi.add_def] using h t ht
  · simpa [Audit.A2580.isAbove, Audit.A2580.valR, Audit.A2580s35.IsAbove, Pi.add_def] using h t ht

theorem solution : Audit.A2580.claim_35 ↔ Audit.A2580s35.claim_1 := by
  constructor
  · intro h m p z i hst hab
    have hst1 := (auxStableIff p).mpr hst
    have hab1 := (auxAboveIff p z).mpr hab
    have hex := h m p z i hst1 hab1
    dsimp only at hex
    obtain ⟨r, l, c, hc, hprod, hne, hbar1, hbar2⟩ := hex
    have hpoly : Audit.A2580s35.Restriction p z i =
        Polynomial.C c * ∏ j : Fin r, (Polynomial.X - Polynomial.C (l j)) := by
      apply Polynomial.funext
      intro t
      rw [auxEvalRest]
      have ht := hprod t
      simp only [Audit.A2580.valR] at ht
      rw [ht]
      simp [Polynomial.eval_prod]
    refine ⟨r, l, c, hc, hpoly, ?_, ?_, auxBarrierRest p z i, ?_⟩
    · intro j
      rw [hpoly]
      simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (sub_self (l j)), mul_zero]
    · intro w hw
      have hmap : Polynomial.map (algebraMap ℝ ℂ) (Audit.A2580s35.Restriction p z i) =
          Polynomial.C ((c : ℂ)) * ∏ j : Fin r, (Polynomial.X - Polynomial.C ((l j : ℂ))) := by
        rw [hpoly]
        simp [Polynomial.map_prod]
      rw [hmap] at hw
      simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at hw
      have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
      have hprod0 : ∏ j : Fin r, (w - (l j : ℂ)) = 0 :=
        (mul_eq_zero.mp hw).resolve_left hcC
      obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod0
      have hwj : w = (l j : ℂ) := sub_eq_zero.mp hj
      rw [hwj]
      simp
    · have hb2 : Audit.A2580s35.Barrier p z i = Audit.A2580.barrier p i z := by
        simp only [Audit.A2580s35.Barrier, Audit.A2580.barrier, Audit.A2580.valR, auxDerivSlice]
      rw [← auxBarrierRest p z i, hb2]
      exact hbar1.trans hbar2
  · intro h m p z i hst hab
    have hst2 := (auxStableIff p).mp hst
    have hab2 := (auxAboveIff p z).mp hab
    obtain ⟨r, rt, a, ha, hpoly, hroots, hcomplex, hbarRest, hsumRest⟩ :=
      h m p z i hst2 hab2
    dsimp only
    refine ⟨r, rt, a, ha, ?_, ?_, ?_, ?_⟩
    · intro t
      show MvPolynomial.eval (Function.update z i t) p = a * ∏ j : Fin r, (t - rt j)
      rw [← auxEvalRest, hpoly]
      simp [Polynomial.eval_prod]
    · intro j he
      have hzero := hroots j
      rw [auxEvalRest, ← he, Function.update_eq_self] at hzero
      have hpos : 0 < MvPolynomial.eval z p := by
        have hz0 := hab2 (0 : Fin m → ℝ) (by simp)
        simpa using hz0
      exact (ne_of_gt hpos) hzero
    · simp only [Audit.A2580.barrier, Audit.A2580.valR, auxDerivSlice, Function.update_eq_self]
    · rw [auxDerivEvalAtZ, auxEvalAtZ] at hsumRest
      simp only [Audit.A2580.valR, auxDerivSlice, Function.update_eq_self]
      exact hsumRest

end Sub.S2580s35
