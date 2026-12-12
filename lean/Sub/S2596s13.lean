import Mathlib
import Audit.A2596
import Audit.A2596s13

set_option autoImplicit false

namespace Sub.S2596s13

lemma weighing_iff {n k : ℕ} {W : Matrix (Fin n) (Fin n) ℤ} :
    Audit.A2596.weighIs (Fin n) k W ↔ Audit.A2596s13.IsWeighingInt n k W := by
  constructor
  · intro h
    refine ⟨?_, h.2⟩
    intro i j
    rcases h.1 i j with hh | hh | hh
    · exact Or.inr (Or.inr hh)
    · exact Or.inl hh
    · exact Or.inr (Or.inl hh)
  · intro h
    refine ⟨?_, h.2⟩
    intro i j
    rcases h.1 i j with hh | hh | hh
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr hh)
    · exact Or.inl hh

lemma ternary_eq_code {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) :
    Audit.A2596s13.ternaryCode n W = Audit.A2596.codeOf 3 W := rfl

theorem claim1_true : Audit.A2596s13.claim_1 := by
  intro n k W1 W2 h1 h2 hunb hkmod
  have hw1 : Audit.A2596.weighIs (Fin n) k W1 := weighing_iff.mpr h1
  have hw2 : Audit.A2596.weighIs (Fin n) k W2 := weighing_iff.mpr h2
  have hk3 : k % 3 = 0 := by
    have hh := hkmod
    unfold Nat.ModEq at hh
    simpa using hh
  have h3k_int : (3 : ℤ) ∣ (k : ℤ) := by
    have h3k : 3 ∣ k := Nat.dvd_of_mod_eq_zero hk3
    exact_mod_cast h3k
  obtain ⟨hentR, hprodR⟩ := hunb.2.2
  have hrowdot : ∀ i j : Fin n,
      Audit.A2596.dotZ 3 (Audit.A2596.castRow 3 W2 j) (Audit.A2596.castRow 3 W1 i) = 0 := by
    intro i j
    set s : ℤ := ∑ c, W1 i c * W2 j c with hsdef
    have hsumcast : (s : ZMod 3) =
        ∑ c, (W2 j c : ZMod 3) * (W1 i c : ZMod 3) := by
      simp only [hsdef, Int.cast_sum, Int.cast_mul]
      apply Finset.sum_congr rfl
      intro c _
      ring
    have hdvd : (3 : ℤ) ∣ s := by
      by_cases hk0 : k = 0
      · subst hk0
        have hz : W1 = 0 := Audit.A2596.a16_weigh_zero hw1
        have hs0 : s = 0 := by simp [hsdef, hz]
        rw [hs0]
        exact dvd_zero _
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hsqrtpos : 0 < (k : ℝ) := by exact_mod_cast hkpos
        have hsqrtne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hsqrtpos).ne'
        have hsumreal : (s : ℝ) = ∑ c, (W1 i c : ℝ) * (W2 j c : ℝ) := by
          simp only [hsdef, Int.cast_sum, Int.cast_mul]
        have hentry_eq : (Real.sqrt (k : ℝ))⁻¹ * (s : ℝ) =
            (((Real.sqrt (k : ℝ))⁻¹) •
              ((W1.map fun a : ℤ => (a : ℝ)) *
                Matrix.transpose (W2.map fun a : ℤ => (a : ℝ)))) i j := by
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.map_apply, ← hsumreal]
        have hentry := hentR i j
        rw [← hentry_eq] at hentry
        have hcalc : (s : ℝ) =
            Real.sqrt (k : ℝ) * ((Real.sqrt (k : ℝ))⁻¹ * (s : ℝ)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hsqrtne, one_mul]
        have hdvd_of_sq : s ^ 2 = (k : ℤ) → (3 : ℤ) ∣ s := by
          intro hsq
          have h3sq : (3 : ℤ) ∣ s ^ 2 := by
            rw [hsq]
            exact h3k_int
          have hp3 : Prime (3 : ℤ) := by norm_num
          apply hp3.dvd_of_dvd_pow
          exact h3sq
        rcases hentry with hv | hv | hv
        · have hsreal : (s : ℝ) = 0 := by
            rw [hcalc, hv, mul_zero]
          have hs0 : s = 0 := by exact_mod_cast hsreal
          rw [hs0]
          exact dvd_zero _
        · have hsreal : (s : ℝ) = Real.sqrt (k : ℝ) := by
            rw [hcalc, hv, mul_one]
          have hsqreal : (s : ℝ) ^ 2 = (k : ℝ) := by
            rw [hsreal]
            exact Real.sq_sqrt (by exact_mod_cast Nat.zero_le k)
          have hsqint : s ^ 2 = (k : ℤ) := by exact_mod_cast hsqreal
          exact hdvd_of_sq hsqint
        · have hsreal : (s : ℝ) = -Real.sqrt (k : ℝ) := by
            rw [hcalc, hv]
            ring
          have hsqreal : (s : ℝ) ^ 2 = (k : ℝ) := by
            rw [hsreal]
            have hneg : (-Real.sqrt (k : ℝ)) ^ 2 = (Real.sqrt (k : ℝ)) ^ 2 := by ring
            rw [hneg]
            exact Real.sq_sqrt (by exact_mod_cast Nat.zero_le k)
          have hsqint : s ^ 2 = (k : ℤ) := by exact_mod_cast hsqreal
          exact hdvd_of_sq hsqint
    simp only [Audit.A2596.dotZ, Audit.A2596.castRow]
    rw [← hsumcast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  have hcross_le : Audit.A2596.codeOf 3 W2 ≤ Audit.A2596.dualOf 3 W1 := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨j, rfl⟩ := hx
    exact Audit.A2596.a16_mem_dual_of_rows (fun i => hrowdot i j)
  have hself1 : Audit.A2596.codeOf 3 W1 ≤ Audit.A2596.dualOf 3 W1 := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨j, rfl⟩ := hx
    exact Audit.A2596.a16_self_mem_dual hw1 hk3 j
  have hself2 : Audit.A2596.codeOf 3 W2 ≤ Audit.A2596.dualOf 3 W2 := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨j, rfl⟩ := hx
    exact Audit.A2596.a16_self_mem_dual hw2 hk3 j
  have hentry_gen : ∀ (W : Matrix (Fin n) (Fin n) ℤ),
      Audit.A2596.weighIs (Fin n) k W →
      ∀ i j, (((W * Matrix.transpose W) i j : ℤ) : ZMod 3) = 0 := by
    intro W hW i j
    have hh := congrFun (congrFun hW.2 i) j
    by_cases hij : i = j
    · have hval : (W * Matrix.transpose W) i j = (k : ℤ) := by
        simpa [hij] using hh
      rw [hval]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h3k_int
    · have hval : (W * Matrix.transpose W) i j = 0 := by
        simpa [hij] using hh
      rw [hval]
      simp
  refine ⟨?_, hentry_gen W1 hw1, hentry_gen W2 hw2, ?_, ?_⟩
  · intro x hx y hy
    rw [ternary_eq_code] at hx hy
    exact hcross_le hx y hy
  · intro x hx y hy
    rw [ternary_eq_code] at hx hy
    exact hself1 hx y hy
  · intro x hx y hy
    rw [ternary_eq_code] at hx hy
    exact hself2 hx y hy

theorem solution : Audit.A2596.claim_13 ↔ Audit.A2596s13.claim_1 := by
  constructor
  · intro _
    exact claim1_true
  · intro _
    exact Audit.A2596.prove_claim_13

end Sub.S2596s13
