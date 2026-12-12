import Mathlib
import Audit.A2599
import Audit.A2599s8

set_option autoImplicit false

namespace Sub.S2599s8

theorem solution : Audit.A2599.claim_8 ↔ Audit.A2599s8.claim_1 := by
  constructor
  · intro _h8
    intro α Lset Afun h f g m M hadd hsmul hlin hmono hh0 _hclosure hfgmem hfmem hgmem hAh hcond
    have hfL : (fun t => h t * (f t) ^ 2) ∈ Lset := by
      have heq : (fun t => h t * (f t) ^ 2) = (fun t => (f t) ^ 2 * h t) := by
        funext t
        show h t * (f t) ^ 2 = (f t) ^ 2 * h t
        ring
      rw [heq]
      exact hfmem
    have hgL : (fun t => h t * (g t) ^ 2) ∈ Lset := by
      have heq : (fun t => h t * (g t) ^ 2) = (fun t => (g t) ^ 2 * h t) := by
        funext t
        show h t * (g t) ^ 2 = (g t) ^ 2 * h t
        ring
      rw [heq]
      exact hgmem
    have hfgL : (fun t => h t * f t * g t) ∈ Lset := by
      have heq : (fun t => h t * f t * g t) = (fun t => f t * g t * h t) := by
        funext t
        show h t * f t * g t = f t * g t * h t
        ring
      rw [heq]
      exact hfgmem
    have hzero : (0 : α → ℝ) ∈ Lset := by
      have hz := hsmul 0 _ hfL
      simpa using hz
    have hAzero : Afun (0 : α → ℝ) = 0 := by
      have hl := hlin 0 0 _ hfL _ hfL
      simpa using hl
    have hY : 0 ≤ Afun (fun t => h t * (g t) ^ 2) := by
      have hle := hmono _ hgL _ hzero (by
        intro t
        show (0 : ℝ) ≤ h t * (g t) ^ 2
        exact mul_nonneg (hh0 t) (sq_nonneg _))
      rw [hAzero] at hle
      exact hle
    have hpos : ∀ s : ℝ, 0 ≤ Afun (fun t => h t * (f t) ^ 2) -
        2 * s * Afun (fun t => h t * f t * g t) +
        s ^ 2 * Afun (fun t => h t * (g t) ^ 2) := by
      intro s
      have heq : (fun t => h t * (f t - s * g t) ^ 2) =
          (1 : ℝ) • ((1 : ℝ) • (fun t => h t * (f t) ^ 2) +
            (-(2 * s)) • (fun t => h t * f t * g t)) +
            (s ^ 2) • (fun t => h t * (g t) ^ 2) := by
        funext t
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hcombo12 : (1 : ℝ) • (fun t => h t * (f t) ^ 2) +
          (-(2 * s)) • (fun t => h t * f t * g t) ∈ Lset :=
        hadd _ (hsmul _ _ hfL) _ (hsmul _ _ hfgL)
      have hcombo : (1 : ℝ) • ((1 : ℝ) • (fun t => h t * (f t) ^ 2) +
            (-(2 * s)) • (fun t => h t * f t * g t)) +
            (s ^ 2) • (fun t => h t * (g t) ^ 2) ∈ Lset :=
        hadd _ (hsmul _ _ hcombo12) _ (hsmul _ _ hgL)
      have hQmem : (fun t => h t * (f t - s * g t) ^ 2) ∈ Lset := by
        rw [heq]
        exact hcombo
      have hle := hmono _ hQmem _ hzero (by
        intro t
        show (0 : ℝ) ≤ h t * (f t - s * g t) ^ 2
        exact mul_nonneg (hh0 t) (sq_nonneg _))
      rw [hAzero] at hle
      have hAeq : Afun (fun t => h t * (f t - s * g t) ^ 2) =
          Afun (fun t => h t * (f t) ^ 2) -
            2 * s * Afun (fun t => h t * f t * g t) +
            s ^ 2 * Afun (fun t => h t * (g t) ^ 2) := by
        calc Afun (fun t => h t * (f t - s * g t) ^ 2) =
            Afun ((1 : ℝ) • ((1 : ℝ) • (fun t => h t * (f t) ^ 2) +
              (-(2 * s)) • (fun t => h t * f t * g t)) +
              (s ^ 2) • (fun t => h t * (g t) ^ 2)) := congrArg Afun heq
          _ = 1 * Afun ((1 : ℝ) • (fun t => h t * (f t) ^ 2) +
              (-(2 * s)) • (fun t => h t * f t * g t)) +
              s ^ 2 * Afun (fun t => h t * (g t) ^ 2) :=
            hlin 1 (s ^ 2) _ hcombo12 _ hgL
          _ = 1 * (1 * Afun (fun t => h t * (f t) ^ 2) +
              (-(2 * s)) * Afun (fun t => h t * f t * g t)) +
              s ^ 2 * Afun (fun t => h t * (g t) ^ 2) := by
            rw [hlin 1 (-(2 * s)) _ hfL _ hfgL]
          _ = Afun (fun t => h t * (f t) ^ 2) -
              2 * s * Afun (fun t => h t * f t * g t) +
              s ^ 2 * Afun (fun t => h t * (g t) ^ 2) := by ring
      rw [hAeq] at hle
      exact hle
    have hPeq : (fun t => (M * g t - f t) * (f t - m * g t) * h t) =
        (1 : ℝ) • ((M + m) • (fun t => h t * f t * g t) +
          (-(m * M)) • (fun t => h t * (g t) ^ 2)) +
          (-1 : ℝ) • (fun t => h t * (f t) ^ 2) := by
      funext t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hcomboP : (M + m) • (fun t => h t * f t * g t) +
        (-(m * M)) • (fun t => h t * (g t) ^ 2) ∈ Lset :=
      hadd _ (hsmul _ _ hfgL) _ (hsmul _ _ hgL)
    have hAeqP : Afun (fun t => (M * g t - f t) * (f t - m * g t) * h t) =
        (M + m) * Afun (fun t => h t * f t * g t) -
          m * M * Afun (fun t => h t * (g t) ^ 2) -
          Afun (fun t => h t * (f t) ^ 2) := by
      calc Afun (fun t => (M * g t - f t) * (f t - m * g t) * h t) =
          Afun ((1 : ℝ) • ((M + m) • (fun t => h t * f t * g t) +
            (-(m * M)) • (fun t => h t * (g t) ^ 2)) +
            (-1 : ℝ) • (fun t => h t * (f t) ^ 2)) := congrArg Afun hPeq
        _ = 1 * Afun ((M + m) • (fun t => h t * f t * g t) +
            (-(m * M)) • (fun t => h t * (g t) ^ 2)) +
            (-1) * Afun (fun t => h t * (f t) ^ 2) :=
          hlin 1 (-1) _ hcomboP _ hfL
        _ = 1 * ((M + m) * Afun (fun t => h t * f t * g t) +
            (-(m * M)) * Afun (fun t => h t * (g t) ^ 2)) +
            (-1) * Afun (fun t => h t * (f t) ^ 2) := by
          rw [hlin (M + m) (-(m * M)) _ hfgL _ hgL]
        _ = (M + m) * Afun (fun t => h t * f t * g t) -
            m * M * Afun (fun t => h t * (g t) ^ 2) -
            Afun (fun t => h t * (f t) ^ 2) := by ring
    have hnum : 0 ≤ Afun (fun t => (M * g t - f t) * (f t - m * g t) * h t) := by
      have hc : 0 ≤ Afun (fun t => (M * g t - f t) * (f t - m * g t) * h t) / Afun h := hcond
      have hm := mul_nonneg hc hAh.le
      simpa only [div_mul_cancel₀ _ hAh.ne'] using hm
    have hprod : 0 ≤ (M + m) * Afun (fun t => h t * f t * g t) -
        m * M * Afun (fun t => h t * (g t) ^ 2) -
        Afun (fun t => h t * (f t) ^ 2) := by
      rw [← hAeqP]
      exact hnum
    exact Audit.A2599.audit_real_moments m M (Afun (fun t => h t * (f t) ^ 2))
      (Afun (fun t => h t * (g t) ^ 2)) (Afun (fun t => h t * f t * g t)) hY hpos hprod
  · intro _hs8
    exact Audit.A2599.prove_claim_8

end Sub.S2599s8
