import Mathlib
import Audit.A2678
import Audit.A2678s33

set_option autoImplicit false

namespace Sub.S2678s33

theorem solution : Audit.A2678.claim_33 ↔ Audit.A2678s33.claim_1 := by
  constructor
  · intro _
    intro d hd A hdiag hdiag2 htr hsum
    have hcol : ∀ j : Fin d, (∑ i, A i j j) = (1 : ℂ) := by
      intro j
      have h := hsum j j
      simpa using h
    have hsumt : (∑ i, ∑ j, A i j j) = (d : ℂ) := by
      rw [Finset.sum_comm]
      simp [hcol]
    have hrow : ∀ i : Fin d, (∑ j, A i j j) = (1 : ℂ) := by
      intro i
      have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      have heq : (d : ℂ) * (∑ j, A i j j) = (d : ℂ) := by
        calc (d : ℂ) * (∑ j, A i j j) = ∑ k : Fin d, (∑ j, A i j j) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = ∑ k, ∑ j, A k j j := Finset.sum_congr rfl (fun k _ => htr i k)
          _ = (d : ℂ) := hsumt
      have hi : (∑ j, A i j j) = (1 : ℂ) := by
        apply mul_left_cancel₀ hdc
        simpa using heq
      exact hi
    constructor
    · unfold Audit.A2678s33.weightedRegular
      exact ⟨1, hrow, hcol⟩
    · intro δ hδ
      refine ⟨1, by norm_num, ?_⟩
      intro e he0 he1
      have heq : Audit.A2678s33.ourBound e = Audit.A2678s33.heilmannLiebBound e := by
        unfold Audit.A2678s33.ourBound Audit.A2678s33.heilmannLiebBound
        rw [Real.sqrt_one, add_comm (1 : ℝ) (Real.sqrt e)]
      rw [heq, sub_self, zero_div, abs_zero]
      exact hδ
  · intro _
    exact Audit.A2678.prove_claim_33

end Sub.S2678s33
