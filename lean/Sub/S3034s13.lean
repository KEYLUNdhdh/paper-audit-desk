import Mathlib
import Audit.A3034
import Audit.A3034s13

set_option autoImplicit false

namespace Sub.S3034s13

theorem solution : Audit.A3034.claim_13 ↔ Audit.A3034s13.claim_1 := by
  constructor
  · intro hA k lam s hl hlt hs ht
    obtain ⟨hs1, hs2, _, hrem, he⟩ :=
      Audit.A3034.param_iteration (l := lam) (s := s) (k := k) hl hs ht
    have hpos : 0 < lam / Audit.A3034.gRem lam (k + 1) := div_pos hl hrem
    rw [Audit.A3034.dint_dgamma hl hs1, Audit.A3034.dint_dgamma hpos hs2] at he
    have hdeg : ∀ (a : ℝ) (z : ℂ),
        Audit.A3034s13.degGamma a z = Audit.A3034.dgamma a z := by
      intro a z
      simp only [Audit.A3034s13.degGamma, Audit.A3034.dgamma, Audit.A3034.param]
      ring
    have hfall : Audit.A3034.oneFall lam (k + 1) =
        ∏ j ∈ Finset.Ico 1 (k + 1), ((1 : ℂ) - (j : ℂ) * (lam : ℂ)) := by
      rw [Audit.A3034.oneFall, Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ']
      simp only [Nat.add_sub_cancel, Nat.cast_zero, zero_mul, sub_zero, mul_one]
      apply Finset.prod_congr rfl
      intro i _
      push_cast
      ring
    have hbase : ((Audit.A3034.gRem lam (k + 1) : ℝ) : ℂ) =
        1 - ((k : ℂ) + 1) * (lam : ℂ) := by
      simp only [Audit.A3034.gRem, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_natCast]
      push_cast
      ring
    have hlam : lam / (1 - ((k : ℝ) + 1) * lam) =
        lam / Audit.A3034.gRem lam (k + 1) := by
      congr 1
      simp only [Audit.A3034.gRem]
      push_cast
      ring
    rw [hfall, hbase] at he
    simp only [Audit.A3034.descent] at he
    rw [hdeg, hdeg, hlam]
    exact he
  · intro _
    exact Audit.A3034.prove_claim_13

end Sub.S3034s13
