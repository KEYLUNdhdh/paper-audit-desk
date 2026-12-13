import Mathlib
import Audit.A2586
import Audit.A2586s12

set_option autoImplicit false

namespace Sub.S2586s12

theorem aux_dvd_entry {n k : ℕ} {W₁ W₂ : Matrix (Fin n) (Fin n) ℤ}
    (hU : Audit.A2586s12.UnbiasedPair n k W₁ W₂) (hk3 : 3 ∣ k) (t i : Fin n) :
    (3 : ℤ) ∣ (W₁ * W₂.transpose) t i := by
  obtain ⟨hW1, hW2, hReal⟩ := hU
  by_cases hk0 : k = 0
  · subst hk0
    have hW1' : Audit.A2586.weighIs (Fin n) 0 W₁ := by
      refine ⟨?_, hW1.2⟩
      intro a b
      rcases hW1.1 a b with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    have hz1 : W₁ = 0 := Audit.A2586.a16_weigh_zero hW1'
    rw [hz1]
    simp
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hsqrt_pos : 0 < Real.sqrt (k : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast hkpos)
    have hsqrt_ne : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
    have hentry := hReal.1 t i
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hentry
    rcases hentry with h | h | h
    · rcases mul_eq_zero.mp h with h1 | h2
      · exact absurd h1 (inv_ne_zero hsqrt_ne)
      · have hp0 : (W₁ * W₂.transpose) t i = 0 := by exact_mod_cast h2
        rw [hp0]
        exact dvd_zero 3
    · have hp_eq : (((W₁ * W₂.transpose) t i : ℤ) : ℝ) = Real.sqrt (k : ℝ) := by
        have h1 : Real.sqrt (k : ℝ) *
            ((Real.sqrt (k : ℝ))⁻¹ * (((W₁ * W₂.transpose) t i : ℤ) : ℝ)) =
            (((W₁ * W₂.transpose) t i : ℤ) : ℝ) :=
          mul_inv_cancel_left₀ hsqrt_ne _
        rw [h, mul_one] at h1
        exact h1.symm
      have hsqR : (((W₁ * W₂.transpose) t i : ℤ) : ℝ) ^ 2 = (k : ℝ) := by
        rw [hp_eq]
        exact Real.sq_sqrt (Nat.cast_nonneg k)
      have hsqZ : ((W₁ * W₂.transpose) t i) ^ 2 = (k : ℤ) := by
        exact_mod_cast hsqR
      have hdvdpow : (3 : ℤ) ∣ ((W₁ * W₂.transpose) t i) ^ 2 := by
        rw [hsqZ]
        exact_mod_cast hk3
      have hp3 : Prime (3 : ℤ) := by norm_num
      exact hp3.dvd_of_dvd_pow hdvdpow
    · have hp_eq : (((W₁ * W₂.transpose) t i : ℤ) : ℝ) = -Real.sqrt (k : ℝ) := by
        have h1 : Real.sqrt (k : ℝ) *
            ((Real.sqrt (k : ℝ))⁻¹ * (((W₁ * W₂.transpose) t i : ℤ) : ℝ)) =
            (((W₁ * W₂.transpose) t i : ℤ) : ℝ) :=
          mul_inv_cancel_left₀ hsqrt_ne _
        rw [h, mul_neg, mul_one] at h1
        exact h1.symm
      have hsqR : (((W₁ * W₂.transpose) t i : ℤ) : ℝ) ^ 2 = (k : ℝ) := by
        rw [hp_eq]
        have hh : (-Real.sqrt (k : ℝ)) ^ 2 = (Real.sqrt (k : ℝ)) ^ 2 := by ring
        rw [hh]
        exact Real.sq_sqrt (Nat.cast_nonneg k)
      have hsqZ : ((W₁ * W₂.transpose) t i) ^ 2 = (k : ℤ) := by
        exact_mod_cast hsqR
      have hdvdpow : (3 : ℤ) ∣ ((W₁ * W₂.transpose) t i) ^ 2 := by
        rw [hsqZ]
        exact_mod_cast hk3
      have hp3 : Prime (3 : ℤ) := by norm_num
      exact hp3.dvd_of_dvd_pow hdvdpow

theorem aux_claim1 : Audit.A2586s12.claim_1 := by
  intro n k W₁ W₂ hU hk i
  have hk3 : 3 ∣ k := Nat.modEq_zero_iff_dvd.mp hk
  have hgen : ∀ t : Fin n,
      (∑ j, Audit.A2586s12.RowF3 W₂ i j * Audit.A2586s12.RowF3 W₁ t j) = 0 := by
    intro t
    have hdvd := aux_dvd_entry hU hk3 t i
    have hz0 : (((W₁ * W₂.transpose) t i : ℤ) : ZMod 3) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hdvd)
    have hsumcast : (∑ j, Audit.A2586s12.RowF3 W₂ i j * Audit.A2586s12.RowF3 W₁ t j) =
        (((W₁ * W₂.transpose) t i : ℤ) : ZMod 3) := by
      simp only [Audit.A2586s12.RowF3, Matrix.mul_apply, Matrix.transpose_apply]
      push_cast
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsumcast, hz0]
  intro y hy
  have hy' : y ∈ Submodule.span (ZMod 3)
      (Set.range (Audit.A2586s12.RowF3 W₁)) := hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      exact hgen t
  | zero => simp
  | add a b _ _ ih1 ih2 =>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ih1, ih2, add_zero]
  | smul r x _ ih =>
      have hsum : (∑ j, Audit.A2586s12.RowF3 W₂ i j * (r * x j)) =
          r * (∑ j, Audit.A2586s12.RowF3 W₂ i j * x j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hsum, ih, mul_zero]

theorem solution : Audit.A2586.claim_12 ↔ Audit.A2586s12.claim_1 :=
  ⟨fun _ => aux_claim1, fun _ => Audit.A2586.prove_claim_12⟩

end Sub.S2586s12
