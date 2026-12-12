import Mathlib
import Audit.A2601
import Audit.A2601s8

set_option autoImplicit false

namespace Sub.S2601s8

theorem solution : Audit.A2601.claim_8 ↔ Audit.A2601s8.claim_1 := by
  have hprod_eq : ∀ (L : ℕ) (y : ℕ → ℤ), (∏ i ∈ Finset.Icc 1 L, y i) =
      ∏ j ∈ Finset.range L, y (j + 1) := by
    intro L y
    induction L with
    | zero =>
      have h0 : Finset.Icc 1 0 = (∅ : Finset ℕ) := by
        ext i
        simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      rw [h0]
      simp
    | succ L ih =>
      rw [Finset.prod_Icc_succ_top (by omega : (1 : ℕ) ≤ L + 1), ih, Finset.prod_range_succ]
  constructor
  · intro h8 L b hb x hx q hq hqb
    have hxform : ∀ j : ℕ, x (j + 1) = x 1 + (j : ℤ) * (b : ℤ) := by
      intro j
      induction j with
      | zero => simp
      | succ k ih => rw [hx (k + 1), ih]; push_cast; ring
    have hP : (∏ i ∈ Finset.Icc 1 L, x i) =
        ∏ j ∈ Finset.range L, (x 1 + (j : ℤ) * (b : ℤ)) := by
      rw [hprod_eq L x]
      apply Finset.prod_congr rfl
      intro j _
      rw [hxform j]
    have hdvd := h8 L (x 1) b q hq hqb
    rw [← hP] at hdvd
    by_cases hP0 : Finset.prod (Finset.Icc 1 L) x = 0
    · unfold Audit.A2601s8.valuationQ
      rw [if_pos hP0]
      exact le_top
    · have hdvd_nat : q ^ (∑' i : ℕ, L / q ^ (i + 1)) ∣
          (Finset.prod (Finset.Icc 1 L) x).natAbs := by
        have hcast : ((q : ℤ) ^ (∑' i : ℕ, L / q ^ (i + 1))) =
            ((q ^ (∑' i : ℕ, L / q ^ (i + 1)) : ℕ) : ℤ) := by simp
        rw [hcast] at hdvd
        exact Int.ofNat_dvd_left.mp hdvd
      have hle : (∑' i : ℕ, L / q ^ (i + 1)) ≤
          (Finset.prod (Finset.Icc 1 L) x).natAbs.factorization q :=
        (hq.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hP0)).mp hdvd_nat
      unfold Audit.A2601s8.valuationQ
      rw [if_neg hP0]
      exact_mod_cast hle
  · intro h1 L x0 b q hq hqb
    have hbpos : 0 < b := by
      rcases Nat.eq_zero_or_pos b with hb0 | hb1
      · exfalso
        apply hqb
        rw [hb0]
        exact dvd_zero q
      · exact hb1
    have hstep : ∀ i : ℕ, (fun i : ℕ => x0 + ((i : ℤ) - 1) * (b : ℤ)) (i + 1) =
        (fun i : ℕ => x0 + ((i : ℤ) - 1) * (b : ℤ)) i + (b : ℤ) := by
      intro i
      show x0 + (((i + 1 : ℕ) : ℤ) - 1) * (b : ℤ) =
        x0 + ((i : ℤ) - 1) * (b : ℤ) + (b : ℤ)
      push_cast; ring
    by_cases hprod0 : (∏ j ∈ Finset.range L, (x0 + (j : ℤ) * (b : ℤ))) = 0
    · rw [hprod0]
      exact dvd_zero _
    · have hv := h1 L b hbpos (fun i : ℕ => x0 + ((i : ℤ) - 1) * (b : ℤ)) hstep q hq hqb
      have hPtmp : (∏ i ∈ Finset.Icc 1 L,
          (fun i : ℕ => x0 + ((i : ℤ) - 1) * (b : ℤ)) i) =
          ∏ j ∈ Finset.range L, (x0 + (j : ℤ) * (b : ℤ)) := by
        rw [hprod_eq L (fun i : ℕ => x0 + ((i : ℤ) - 1) * (b : ℤ))]
        apply Finset.prod_congr rfl
        intro j _
        show x0 + (((j + 1 : ℕ) : ℤ) - 1) * (b : ℤ) = x0 + (j : ℤ) * (b : ℤ)
        push_cast; ring
      have hP : Finset.prod (Finset.Icc 1 L)
          (fun i : ℕ => x0 + ((i : ℤ) - 1) * (b : ℤ)) =
          ∏ j ∈ Finset.range L, (x0 + (j : ℤ) * (b : ℤ)) := hPtmp
      rw [hP] at hv
      unfold Audit.A2601s8.valuationQ at hv
      rw [if_neg hprod0] at hv
      have hle : (∑' i : ℕ, L / q ^ (i + 1)) ≤
          (∏ j ∈ Finset.range L, (x0 + (j : ℤ) * (b : ℤ))).natAbs.factorization q := by
        exact_mod_cast hv
      have hdvd_nat : q ^ (∑' i : ℕ, L / q ^ (i + 1)) ∣
          (∏ j ∈ Finset.range L, (x0 + (j : ℤ) * (b : ℤ))).natAbs :=
        (hq.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hprod0)).mpr hle
      have hcast : ((q : ℤ) ^ (∑' i : ℕ, L / q ^ (i + 1))) =
          ((q ^ (∑' i : ℕ, L / q ^ (i + 1)) : ℕ) : ℤ) := by simp
      rw [hcast]
      exact Int.ofNat_dvd_left.mpr hdvd_nat

end Sub.S2601s8
