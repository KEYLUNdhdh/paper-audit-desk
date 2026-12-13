import Mathlib
import Audit.A3034
import Audit.A3034s27

set_option autoImplicit false

namespace Sub.S3034s27

theorem solution : Audit.A3034.claim_27 ↔ Audit.A3034s27.claim_1 := by
  refine ⟨fun _ => ?_, fun _ => Audit.A3034.prove_claim_27⟩
  unfold Audit.A3034s27.claim_1
  intro lam hl a b hreg
  obtain ⟨ha1, ha2, hb1, hb2⟩ := hreg
  have hgood : Audit.A3034.good lam := hl
  have hreg_of : ∀ z : ℂ, (∀ n : ℕ, z ≠ -(n : ℂ)) →
      (∀ n : ℕ, z ≠ (1 : ℂ) / (lam : ℂ) + (n : ℂ)) → Audit.A3034.regD lam z := by
    intro z hz1 hz2
    rw [Audit.A3034.regD_iff]
    exact ⟨hz1, fun k => by simpa [Audit.A3034.param, one_div] using hz2 k⟩
  have hpa : Audit.A3034.regD lam a := hreg_of a ha1 ha2
  have hpb : Audit.A3034.regD lam b := hreg_of b hb1 hb2
  have hc := Audit.A3034.prove_claim_27 lam hgood a b hpa hpb
  have hGD : ∀ s : ℂ, Audit.A3034s27.GammaDeg lam s = Audit.A3034.dgamma lam s := by
    intro s
    unfold Audit.A3034s27.GammaDeg Audit.A3034.dgamma Audit.A3034.param
    rw [one_div]
    ring
  have hBetaDeg : Audit.A3034s27.BetaDeg lam a b =
      Audit.A3034.dgamma lam a * Audit.A3034.dgamma lam b /
        Audit.A3034.dgamma lam (a + b) := by
    unfold Audit.A3034s27.BetaDeg
    rw [hGD, hGD, hGD]
  have hDB : Audit.A3034s27.BetaDeg lam a b = Audit.A3034.dBeta lam a b := by
    by_cases hreg : Audit.A3034.regD lam (a + b)
    · rw [hBetaDeg, (hc.2.1 hreg).2]
    · have hd0 : Audit.A3034.dgamma lam (a + b) = 0 := by
        have hz := Audit.A3034.dInv_zero hreg
        rw [Audit.A3034.dInv_eq] at hz
        exact inv_eq_zero.mp hz
      have hdB0 : Audit.A3034.dBeta lam a b = 0 := hc.2.2.1.mpr hreg
      rw [hBetaDeg, hd0]
      simp [hdB0]
  rw [hDB, hc.2.2.2]
  unfold Audit.A3034s27.BetaFun Audit.A3034.betaC
  simp only [Audit.A3034.param, one_div, div_eq_mul_inv, mul_inv]
  ring

end Sub.S3034s27
