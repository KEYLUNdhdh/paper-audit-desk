import Mathlib
import Audit.A3348
import Audit.A3348s67

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3348s67

theorem solution : Audit.A3348.claim_67 ↔ Audit.A3348s67.claim_1 := by
  constructor
  · intro _h
    intro F _inst n _hn x hx u
    refine ⟨∑ i, Polynomial.C (u i) * (∏ j ∈ Finset.univ \ {i}, (Polynomial.X - Polynomial.C (x j))) * Polynomial.C ((∏ j ∈ Finset.univ \ {i}, (x i - x j))⁻¹), ⟨?_, rfl⟩, ?_⟩
    · intro k
      have hsum : ∀ (s : Finset (Fin n)) (g : Fin n → Polynomial F), (∑ i ∈ s, g i).eval (x k) = ∑ i ∈ s, (g i).eval (x k) := by
        intro s g
        induction s using Finset.induction with
        | empty => simp
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]
      rw [hsum]
      simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      refine (Finset.sum_eq_single k ?_ ?_).trans ?_
      · intro i _ hik
        have hk : k ∈ Finset.univ \ {i} := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
          exact Ne.symm hik
        have hz : (∏ j ∈ Finset.univ \ {i}, (x k - x j)) = 0 := by
          apply Finset.prod_eq_zero hk
          simp
        rw [hz]
        simp
      · intro hk
        exfalso
        apply hk
        simp
      · have hne : (∏ j ∈ Finset.univ \ {k}, (x k - x j)) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro j hj
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hj
          apply sub_ne_zero.mpr
          intro hEq
          exact hj (hx hEq).symm
        rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
    · intro p hp
      exact hp.2
  · intro _h
    intro F _i1 _i2 _i3 D _hD u
    unfold Audit.A3348.polyRS
    simp only [Lagrange.interpolate, Lagrange.basis, Lagrange.basisDivisor]
    apply Finset.sum_congr rfl
    intro y hy
    have hye : Audit.A3348.extRS D u y = u ⟨y, hy⟩ := by
      simp [Audit.A3348.extRS, hy]
    rw [hye]
    simp only [id_eq, div_eq_mul_inv, map_mul, map_inv₀, ← mul_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← map_prod]
    ring

end Sub.S3348s67
