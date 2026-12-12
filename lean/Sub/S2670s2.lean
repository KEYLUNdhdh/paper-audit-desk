import Mathlib
import Audit.A2670
import Audit.A2670s2

set_option autoImplicit false

namespace Sub.S2670s2

theorem solution : Audit.A2670.claim_2 ↔ Audit.A2670s2.claim_1 := by
  constructor
  · intro hAclaim
    intro E G inst1 inst2 inst3 inst4 inst5 inst6 Dw DwStar hadj μ k Xseq Gamma2seq Gamma3seq Fseq Znext hμ hmin
    set x := Xseq (k + 1) with hxdef
    set g2 := Gamma2seq k with hg2def
    set g3 := Gamma3seq k with hg3def
    set f := Fseq k with hfdef
    set Z := Znext with hZdef
    set R : E := μ • Z + μ • DwStar (Dw Z) - (μ • x + μ • DwStar f + g2 - DwStar g3) with hRdef
    have hexp : ∀ H : E,
        Audit.A2670s2.zwObjective Dw μ x g2 g3 f (Z + H) -
          Audit.A2670s2.zwObjective Dw μ x g2 g3 f Z =
        @inner ℝ E _ H R + (μ / 2) * (‖H‖ ^ 2 + ‖Dw H‖ ^ 2) := by
      intro H
      have hadj1 := hadj H g3
      have hadj2 := hadj H (Dw Z)
      have hadj3 := hadj H f
      have e1 : x - (Z + H) = (x - Z) - H := by abel
      have e2 : Dw Z + Dw H - f = (Dw Z - f) + Dw H := by abel
      unfold Audit.A2670s2.zwObjective
      rw [map_add Dw Z H, e1, e2, norm_sub_sq_real (x - Z) H,
        norm_add_sq_real (Dw Z - f) (Dw H), hRdef]
      simp only [inner_sub_right, inner_add_right, inner_sub_left, inner_add_left,
        real_inner_smul_right, real_inner_smul_left]
      rw [← hadj1, ← hadj2, ← hadj3, real_inner_comm g2 H, real_inner_comm g3 (Dw H),
        real_inner_comm x H, real_inner_comm Z H, real_inner_comm (Dw Z) (Dw H),
        real_inner_comm f (Dw H)]
      ring
    have hR0 : R = 0 := by
      by_contra hRne
      set a := ‖R‖ ^ 2 with hadef
      set b := ‖Dw R‖ ^ 2 with hbdef
      have hRnorm0 : ‖R‖ ≠ 0 := by
        intro hh
        exact hRne (norm_eq_zero.mp hh)
      have hRpos : 0 < ‖R‖ := lt_of_le_of_ne (norm_nonneg R) (Ne.symm hRnorm0)
      have ha : 0 < a := by
        rw [hadef]
        exact pow_pos hRpos 2
      have hb : 0 ≤ b := by
        rw [hbdef]
        exact pow_nonneg (norm_nonneg _) 2
      have hab : 0 < a + b := by linarith
      have hμab : 0 < μ * (a + b) := mul_pos hμ hab
      have hdne : μ * (a + b) ≠ 0 := ne_of_gt hμab
      set t := a / (μ * (a + b)) with htdef
      have htpos : 0 < t := div_pos ha hμab
      have hnorm1 : ‖(-t) • R‖ ^ 2 = t ^ 2 * a := by
        simp only [norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs, ← hadef]
      have hnorm2 : ‖Dw ((-t) • R)‖ ^ 2 = t ^ 2 * b := by
        rw [map_smul]
        simp only [norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs, ← hbdef]
      have hmin' := hmin (Z + (-t) • R)
      have hkey : (μ / 2) * (t ^ 2 * a + t ^ 2 * b) = t * a / 2 := by
        rw [htdef]
        field_simp [hdne]
      have hdiffneg :
          Audit.A2670s2.zwObjective Dw μ x g2 g3 f (Z + (-t) • R) -
            Audit.A2670s2.zwObjective Dw μ x g2 g3 f Z < 0 := by
        rw [hexp ((-t) • R), real_inner_smul_left, real_inner_self_eq_norm_sq,
          ← hadef, hnorm1, hnorm2, hkey]
        have hpos2 : 0 < t * a := mul_pos htpos ha
        linarith
      linarith
    rw [hRdef] at hR0
    exact sub_eq_zero.mp hR0
  · intro hSclaim
    exact Audit.A2670.prove_claim_2

end Sub.S2670s2
