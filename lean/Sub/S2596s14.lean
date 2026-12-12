import Mathlib
import Audit.A2596
import Audit.A2596s14

set_option autoImplicit false

namespace Sub.S2596s14

theorem aux_dvd {p k : ℕ} {P : ℤ} (hp : Nat.Prime p) (hpk : p ∣ k)
    (h : P * P = (k : ℤ)) : (p : ℤ) ∣ P := by
  have hppz : Prime (p : ℤ) := by
    rw [Int.prime_iff_natAbs_prime, Int.natAbs_natCast]
    exact hp
  have hdvd : (p : ℤ) ∣ P * P := by
    rw [h]
    exact_mod_cast hpk
  rcases hppz.dvd_mul.mp hdvd with hh | hh <;> exact hh

theorem aux_entry {k : ℕ} {P : ℤ} (hk : 0 < k)
    (h : (Real.sqrt (k : ℝ))⁻¹ * (P : ℝ) = 1 ∨ (Real.sqrt (k : ℝ))⁻¹ * (P : ℝ) = -1 ∨
      (Real.sqrt (k : ℝ))⁻¹ * (P : ℝ) = 0) :
    P = 0 ∨ P * P = (k : ℤ) := by
  have hspos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hsne : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt hspos
  rcases h with hh | hh | hh
  · right
    have hP : (P : ℝ) = Real.sqrt (k : ℝ) := by
      have h2 := congrArg (fun t : ℝ => Real.sqrt (k : ℝ) * t) hh
      rw [← mul_assoc, mul_inv_cancel₀ hsne, one_mul, mul_one] at h2
      exact h2
    have hr : ((P * P : ℤ) : ℝ) = ((k : ℤ) : ℝ) := by
      push_cast
      rw [← pow_two, hP, Real.sq_sqrt (Nat.cast_nonneg k)]
    exact_mod_cast hr
  · right
    have hP : (P : ℝ) = -Real.sqrt (k : ℝ) := by
      have h2 := congrArg (fun t : ℝ => Real.sqrt (k : ℝ) * t) hh
      rw [← mul_assoc, mul_inv_cancel₀ hsne, one_mul] at h2
      rw [mul_neg, mul_one] at h2
      exact h2
    have hr : ((P * P : ℤ) : ℝ) = ((k : ℤ) : ℝ) := by
      push_cast
      rw [← pow_two, hP, neg_sq, Real.sq_sqrt (Nat.cast_nonneg k)]
    exact_mod_cast hr
  · left
    have hcast0 : (P : ℝ) = 0 := by
      rcases mul_eq_zero.mp hh with h0 | h0
      · exact absurd h0 (inv_ne_zero hsne)
      · exact h0
    exact_mod_cast hcast0

theorem solution : Audit.A2596.claim_14 ↔ Audit.A2596s14.claim_1 := by
  constructor
  · intro _
    intro n p k hp hp5 W1 W2 hW1 hW2 hU hkmod i
    have hW1A : Audit.A2596.weighIs (Fin n) k W1 := by
      refine ⟨fun a b => ?_, hW1.2⟩
      rcases hW1.1 a b with hh | hh | hh <;> rw [hh] <;> simp
    have hpk : p ∣ k := Nat.modEq_zero_iff_dvd.mp hkmod
    have hUreal : Audit.A2596s14.IsWeighingMatrixReal n k
        (fun a b => (Real.sqrt (k : ℝ))⁻¹ * (((W1 * Matrix.transpose W2) a b : ℤ) : ℝ)) := hU
    have hUent : ∀ a b, (Real.sqrt (k : ℝ))⁻¹ * (((W1 * Matrix.transpose W2) a b : ℤ) : ℝ) = 1 ∨
        (Real.sqrt (k : ℝ))⁻¹ * (((W1 * Matrix.transpose W2) a b : ℤ) : ℝ) = -1 ∨
        (Real.sqrt (k : ℝ))⁻¹ * (((W1 * Matrix.transpose W2) a b : ℤ) : ℝ) = 0 :=
      fun a b => hUreal.1 a b
    have hcast0 : ∀ a b, (((W1 * Matrix.transpose W2) a b : ℤ) : ZMod p) = 0 := by
      intro a b
      by_cases hk0 : k = 0
      · subst hk0
        have hz : W1 = 0 := Audit.A2596.a16_weigh_zero hW1A
        rw [hz]
        simp
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        rcases aux_entry hkpos (hUent a b) with hh | hh
        · rw [hh]
          simp
        · have hdvd : (p : ℤ) ∣ (W1 * Matrix.transpose W2) a b := aux_dvd hp hpk hh
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    have hmem : Audit.A2596.castRow p W2 i ∈ Audit.A2596.dualOf p W1 := by
      apply Audit.A2596.a16_mem_dual_of_rows
      intro i'
      have hsumcast : (∑ c, (W2 i c : ZMod p) * (W1 i' c : ZMod p)) =
          (((W1 * Matrix.transpose W2) i' i : ℤ) : ZMod p) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        push_cast
        apply Finset.sum_congr rfl
        intro c _
        ring
      simp only [Audit.A2596.dotZ, Audit.A2596.castRow]
      rw [hsumcast]
      exact hcast0 i' i
    intro y hy
    exact hmem y hy
  · intro _
    exact Audit.A2596.prove_claim_14

end Sub.S2596s14
