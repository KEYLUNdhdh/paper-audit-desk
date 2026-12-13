import Mathlib
import Audit.A3034
import Audit.A3034s29

set_option autoImplicit false

namespace Sub.S3034s29

theorem solution : Audit.A3034.claim_29 ↔ Audit.A3034s29.claim_1 := by
  constructor
  · intro _
    intro lam hl0 hl1 m n hm hn
    have hgood : Audit.A3034.good lam := ⟨hl0, hl1⟩
    have hGL : ∀ s : ℂ, Audit.A3034s29.GammaLam lam s = Audit.A3034.dgamma lam s := by
      intro s
      unfold Audit.A3034s29.GammaLam Audit.A3034.dgamma Audit.A3034.param
      rw [one_div]
      ring
    have hBetaLam : ∀ a b : ℂ, Audit.A3034s29.BetaLam lam a b = Audit.A3034.dBeta lam a b := by
      intro a b
      unfold Audit.A3034s29.BetaLam Audit.A3034.dBeta
      rw [hGL a, hGL b, hGL (a + b), Audit.A3034.dInv_eq, div_eq_mul_inv]
    have hfall : ∀ k : ℕ, Audit.A3034s29.dfall 1 lam k = Audit.A3034.oneFall lam k := by
      intro k
      simp only [Audit.A3034s29.dfall, Audit.A3034.oneFall]
    have hBF : ∀ a b : ℂ, Audit.A3034s29.BetaFun a b = Audit.A3034.betaC a b := by
      intro a b
      unfold Audit.A3034s29.BetaFun Audit.A3034.betaC
      rw [div_eq_mul_inv]
    have hzero : ∀ k : ℕ, 0 < k → ¬ Audit.A3034.regD lam (k : ℂ) →
        Audit.A3034.dgamma lam (k : ℂ) = 0 := by
      intro k hk hnot
      have hreg1 : Audit.A3034.regG (k : ℂ) :=
        Audit.A3034.re_reg (by rw [Complex.natCast_re]; exact_mod_cast hk)
      have hnot2 : ¬ Audit.A3034.regG (Audit.A3034.param lam - (k : ℂ)) :=
        fun h => hnot ⟨hreg1, h⟩
      unfold Audit.A3034.regG at hnot2
      push_neg at hnot2
      obtain ⟨j, hj⟩ := hnot2
      unfold Audit.A3034.dgamma
      rw [hj, Complex.Gamma_neg_nat_eq_zero]
      simp
    have hfall0 : ∀ k : ℕ, 0 < k → ¬ Audit.A3034.regD lam (k : ℂ) →
        Audit.A3034.oneFall lam (k + 1) = 0 := by
      intro k hk hnot
      exact not_ne_iff.mp (fun h => hnot ((Audit.A3034.fall_ne_iff hl0 hk).mp h))
    rw [hBetaLam, hBF, hfall, hfall, hfall]
    by_cases hrm : Audit.A3034.regD lam (m : ℂ)
    · by_cases hrn : Audit.A3034.regD lam (n : ℂ)
      · exact (Audit.A3034.prove_claim_29 lam hgood m n hm hn hrm hrn).2
      · have hz := hzero n hn hrn
        have ho := hfall0 n hn hrn
        simp [Audit.A3034.dBeta, hz, ho]
    · have hz := hzero m hm hrm
      have ho := hfall0 m hm hrm
      simp [Audit.A3034.dBeta, hz, ho]
  · intro _
    exact Audit.A3034.prove_claim_29

end Sub.S3034s29
