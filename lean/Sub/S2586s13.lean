import Mathlib
import Audit.A2586
import Audit.A2586s13

set_option autoImplicit false

namespace Sub.S2586s13

theorem aux_dot3_zero_of_dvd {n : ℕ} {W U : Matrix (Fin n) (Fin n) ℤ} {i j : Fin n}
    (h : (3 : ℤ) ∣ (W * U.transpose) i j) :
    Audit.A2586s13.dot3 n (Audit.A2586s13.rowVec3 n U j)
      (Audit.A2586s13.rowVec3 n W i) = 0 := by
  have hcast : Audit.A2586s13.dot3 n (Audit.A2586s13.rowVec3 n U j)
        (Audit.A2586s13.rowVec3 n W i) =
      (((W * U.transpose) i j : ℤ) : ZMod 3) := by
    simp only [Audit.A2586s13.dot3, Audit.A2586s13.rowVec3, Matrix.mul_apply,
      Matrix.transpose_apply]
    push_cast
    apply Finset.sum_congr rfl
    intro c _
    exact mul_comm _ _
  rw [hcast]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h

theorem aux_self_dvd {n k : ℕ} {W : Matrix (Fin n) (Fin n) ℤ}
    (hW : Audit.A2586.weighIs (Fin n) k W) (hk3 : k % 3 = 0) (a b : Fin n) :
    (3 : ℤ) ∣ (W * W.transpose) a b := by
  have hh := congrFun (congrFun hW.2 a) b
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at hh
  rw [hh]
  by_cases hab : a = b
  · rw [if_pos hab, mul_one]
    have hnat : 3 ∣ k := Nat.dvd_of_mod_eq_zero hk3
    exact_mod_cast hnat
  · rw [if_neg hab, mul_zero]
    exact dvd_zero _

theorem aux_cross_dvd {n k : ℕ} {W1 W2 : Matrix (Fin n) (Fin n) ℤ}
    (hW1 : Audit.A2586.weighIs (Fin n) k W1)
    (hW2 : Audit.A2586.weighIs (Fin n) k W2)
    (hsc : Audit.A2586s13.IsUnbiasedWeighing n k W1 W2)
    (hk3 : k % 3 = 0) (i j : Fin n) :
    (3 : ℤ) ∣ (W1 * W2.transpose) i j := by
  by_cases hk0 : k = 0
  · subst hk0
    have hW10 : W1 = 0 := Audit.A2586.a16_weigh_zero hW1
    have hz : (W1 * W2.transpose) i j = 0 := by
      rw [hW10]
      simp
    rw [hz]
    exact dvd_zero _
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hsne : Real.sqrt (k : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hkpos))
    have hdvd_kZ : (3 : ℤ) ∣ (k : ℤ) := by
      have hnat : 3 ∣ k := Nat.dvd_of_mod_eq_zero hk3
      exact_mod_cast hnat
    have hM : Audit.A2586s13.scaledProd n k W1 W2 i j =
        (Real.sqrt (k : ℝ))⁻¹ * (((W1 * W2.transpose) i j : ℤ) : ℝ) := by
      simp [Audit.A2586s13.scaledProd]
    have hPeq : (((W1 * W2.transpose) i j : ℤ) : ℝ) =
        Real.sqrt (k : ℝ) * Audit.A2586s13.scaledProd n k W1 W2 i j := by
      rw [hM, ← mul_assoc, mul_inv_cancel₀ hsne, one_mul]
    rcases hsc.1 i j with hh | hh | hh
    · have hsqZ : ((W1 * W2.transpose) i j) ^ 2 = (k : ℤ) := by
        have hsqR : (((W1 * W2.transpose) i j : ℤ) : ℝ) ^ 2 = (k : ℝ) := by
          rw [hPeq, hh, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
          norm_num
        exact_mod_cast hsqR
      have hdvd_sq : (3 : ℤ) ∣ ((W1 * W2.transpose) i j) ^ 2 := by
        rw [hsqZ]
        exact hdvd_kZ
      have hp3 : Prime (3 : ℤ) := by norm_num
      exact hp3.dvd_of_dvd_pow hdvd_sq
    · have hP0R : (((W1 * W2.transpose) i j : ℤ) : ℝ) = 0 := by
        rw [hPeq, hh, mul_zero]
      have hP0 : (W1 * W2.transpose) i j = 0 := by exact_mod_cast hP0R
      rw [hP0]
      exact dvd_zero _
    · have hsqZ : ((W1 * W2.transpose) i j) ^ 2 = (k : ℤ) := by
        have hsqR : (((W1 * W2.transpose) i j : ℤ) : ℝ) ^ 2 = (k : ℝ) := by
          rw [hPeq, hh, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
          norm_num
        exact_mod_cast hsqR
      have hdvd_sq : (3 : ℤ) ∣ ((W1 * W2.transpose) i j) ^ 2 := by
        rw [hsqZ]
        exact hdvd_kZ
      have hp3 : Prime (3 : ℤ) := by norm_num
      exact hp3.dvd_of_dvd_pow hdvd_sq

theorem aux_span_dot {n : ℕ} {W U : Matrix (Fin n) (Fin n) ℤ}
    (hgen : ∀ i j, Audit.A2586s13.dot3 n (Audit.A2586s13.rowVec3 n U j)
      (Audit.A2586s13.rowVec3 n W i) = 0)
    {x y : Fin n → ZMod 3} (hx : x ∈ Audit.A2586s13.C3code n U)
    (hy : y ∈ Audit.A2586s13.C3code n W) :
    Audit.A2586s13.dot3 n x y = 0 := by
  unfold Audit.A2586s13.C3code at hx hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
          obtain ⟨i, rfl⟩ := hy
          exact hgen i j
      | zero => simp [Audit.A2586s13.dot3]
      | add y1 y2 _ _ ih1 ih2 =>
          have hsum : Audit.A2586s13.dot3 n (Audit.A2586s13.rowVec3 n U j) (y1 + y2) =
              Audit.A2586s13.dot3 n (Audit.A2586s13.rowVec3 n U j) y1 +
                Audit.A2586s13.dot3 n (Audit.A2586s13.rowVec3 n U j) y2 := by
            simp only [Audit.A2586s13.dot3, Pi.add_apply, mul_add,
              Finset.sum_add_distrib]
          rw [hsum, ih1, ih2, add_zero]
      | smul r y _ ih =>
          have hsum : Audit.A2586s13.dot3 n (Audit.A2586s13.rowVec3 n U j) (r • y) =
              r * Audit.A2586s13.dot3 n (Audit.A2586s13.rowVec3 n U j) y := by
            simp only [Audit.A2586s13.dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro c _
            ring
          rw [hsum, ih, mul_zero]
  | zero => simp [Audit.A2586s13.dot3]
  | add x1 x2 _ _ ih1 ih2 =>
      have hsum : Audit.A2586s13.dot3 n (x1 + x2) y =
          Audit.A2586s13.dot3 n x1 y + Audit.A2586s13.dot3 n x2 y := by
        simp only [Audit.A2586s13.dot3, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [hsum, ih1, ih2, add_zero]
  | smul r x _ ih =>
      have hsum : Audit.A2586s13.dot3 n (r • x) y =
          r * Audit.A2586s13.dot3 n x y := by
        simp only [Audit.A2586s13.dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        ring
      rw [hsum, ih, mul_zero]

theorem aux_s13 : Audit.A2586s13.claim_1 := by
  intro n k W1 W2 hW1 hW2 hsc hkmod
  have hk3 : k % 3 = 0 := hkmod
  have hw1 : Audit.A2586.weighIs (Fin n) k W1 := ⟨fun i j => hW1.1 i j, hW1.2⟩
  have hw2 : Audit.A2586.weighIs (Fin n) k W2 := ⟨fun i j => hW2.1 i j, hW2.2⟩
  have hcross : ∀ i j, Audit.A2586s13.dot3 n (Audit.A2586s13.rowVec3 n W2 j)
      (Audit.A2586s13.rowVec3 n W1 i) = 0 :=
    fun i j => aux_dot3_zero_of_dvd (aux_cross_dvd hw1 hw2 hsc hk3 i j)
  have hself1 : ∀ i j, Audit.A2586s13.dot3 n (Audit.A2586s13.rowVec3 n W1 j)
      (Audit.A2586s13.rowVec3 n W1 i) = 0 :=
    fun i j => aux_dot3_zero_of_dvd (aux_self_dvd hw1 hk3 i j)
  have hself2 : ∀ i j, Audit.A2586s13.dot3 n (Audit.A2586s13.rowVec3 n W2 j)
      (Audit.A2586s13.rowVec3 n W2 i) = 0 :=
    fun i j => aux_dot3_zero_of_dvd (aux_self_dvd hw2 hk3 i j)
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x hx y hy
    exact aux_span_dot hcross hx hy
  · intro i j
    exact Int.modEq_zero_iff_dvd.mpr (aux_self_dvd hw1 hk3 i j)
  · intro i j
    exact Int.modEq_zero_iff_dvd.mpr (aux_self_dvd hw2 hk3 i j)
  · intro x hx y hy
    exact aux_span_dot hself1 hx hy
  · intro x hx y hy
    exact aux_span_dot hself2 hx hy

theorem solution : Audit.A2586.claim_13 ↔ Audit.A2586s13.claim_1 := by
  exact ⟨fun _ => aux_s13, fun _ => Audit.A2586.prove_claim_13⟩

end Sub.S2586s13
