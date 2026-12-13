import Mathlib
import Audit.A2787
import Audit.A2787s31

set_option autoImplicit false

namespace Sub.S2787s31

theorem solution : Audit.A2787.claim_31 ↔ Audit.A2787s31.claim_1 := by
  have hden : ∀ n : ℕ, Audit.A2787s31.denumB 2 (fun i => if i = 0 then 2 else 3) n =
      Audit.A2787.den 2 [3] n := by
    intro n
    let e : {x : Fin 2 → ℕ // (∑ i : Fin 2, x i * (fun j => if j = 0 then 2 else 3) i.val) = n} ≃
        {j : ℕ // j ∈ (Finset.range (n / 3 + 1)).filter (fun j => 2 ∣ n - 3 * j)} :=
      { toFun := fun x =>
          ⟨x.1 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
            have hx : x.1 0 * 2 + x.1 1 * 3 = n := by
              have h := x.2
              simpa [Fin.sum_univ_two] using h
            have hle : x.1 1 ≤ n / 3 :=
              (Nat.le_div_iff_mul_le (by norm_num : 0 < 3)).mpr (by omega)
            omega), by
            have hx : x.1 0 * 2 + x.1 1 * 3 = n := by
              have h := x.2
              simpa [Fin.sum_univ_two] using h
            exact ⟨x.1 0, by omega⟩⟩⟩
        invFun := fun j =>
          ⟨fun i => if i = 0 then (n - 3 * j.1) / 2 else j.1, by
            have hj := Finset.mem_filter.mp j.2
            have hjlt : j.1 < n / 3 + 1 := Finset.mem_range.mp hj.1
            have hjle : j.1 * 3 ≤ n :=
              (Nat.le_div_iff_mul_le (by norm_num : 0 < 3)).mp (by omega)
            have h2 : ((n - 3 * j.1) / 2) * 2 = n - 3 * j.1 := Nat.div_mul_cancel hj.2
            simp [Fin.sum_univ_two]
            omega⟩
        left_inv := fun x => by
          apply Subtype.ext
          funext i
          have hx : x.1 0 * 2 + x.1 1 * 3 = n := by
            have h := x.2
            simpa [Fin.sum_univ_two] using h
          fin_cases i <;> simp <;> omega
        right_inv := fun j => by
          apply Subtype.ext
          simp }
    have hcard : Nat.card {x : Fin 2 → ℕ // (∑ i : Fin 2, x i * (fun j => if j = 0 then 2 else 3) i.val) = n} =
        ((Finset.range (n / 3 + 1)).filter (fun j => 2 ∣ n - 3 * j)).card := by
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    unfold Audit.A2787s31.denumB
    rw [hcard, Finset.card_filter]
    simp [Audit.A2787.den]
  have hnot : ¬ Audit.A2787s31.claim_1 := by
    intro hclaim
    obtain ⟨mA, hA, keyA⟩ := Audit.A2787.pairData (a := 2) (b := 3) (by decide) (by decide) (by decide) 1
    have e0A : mA 0 = 6 := keyA 0 (by decide)
    have e1A : mA 1 = 9 := keyA 1 (by decide)
    have hfin : (Function.support (fun n : ℕ => if Audit.A2787s31.denumB 2 (fun i => if i = 0 then 2 else 3) n ≤ 1 then (2 : ℂ) ^ n * (n : ℂ) ^ 0 else 0)).Finite := by
      apply Set.Finite.subset (Finset.finite_toSet (Finset.range 9))
      intro n hn
      simp only [Function.support, ne_eq, Set.mem_setOf_eq] at hn
      by_contra hgt
      simp only [Finset.coe_range, Set.mem_Iio] at hgt
      have hle : Audit.A2787s31.denumB 2 (fun i => if i = 0 then 2 else 3) n ≤ 1 := by
        by_contra hc
        apply hn
        rw [if_neg hc]
      rw [hden n] at hle
      have hlt := (hA.2 n).mp hle
      have hmod : n % 2 = 0 ∨ n % 2 = 1 := by
        have hlt2 := Nat.mod_lt n (by norm_num : 0 < 2)
        omega
      rcases hmod with hm | hm
      · rw [hm, e0A] at hlt
        omega
      · rw [hm, e1A] at hlt
        omega
    have hweight : Audit.A2787s31.weightedSumB 2 (fun i => if i = 0 then 2 else 3) 1 0 2 =
        Audit.A2787.powers 2 [3] 1 0 2 := by
      unfold Audit.A2787s31.weightedSumB Audit.A2787.powers Audit.A2787.gaps
      rw [tsum_eq_finsum hfin]
      apply finsum_congr
      intro n
      simp only [hden n, pow_zero]
      by_cases hc : Audit.A2787.den 2 [3] n ≤ 1 <;> simp [hc, mul_comm]
    have hval : Audit.A2787.powers 2 [3] 1 0 2 = 191 := by
      rw [Audit.A2787.powers, Audit.A2787.grouped (by norm_num) hA]
      norm_num [Finset.sum_range_succ, e0A, e1A]
    have hpos : ∀ i : ℕ, i < 2 → 0 < (fun j => if j = 0 then 2 else 3) i := by
      intro i hi
      have hc : i = 0 ∨ i = 1 := by omega
      rcases hc with rfl | rfl <;> decide
    have hmin : ∀ i : ℕ, i < 2 → (fun j => if j = 0 then 2 else 3) 0 ≤ (fun j => if j = 0 then 2 else 3) i := by
      intro i hi
      have hc : i = 0 ∨ i = 1 := by omega
      rcases hc with rfl | rfl <;> decide
    have hgcd : (Finset.range 2).gcd (fun i => if i = 0 then 2 else 3) = 1 := by decide
    have hmodm : ∀ i : ℕ, i < (fun j => if j = 0 then 2 else 3) 0 →
        (fun j => if j = 0 then 6 else 9) i % (fun j => if j = 0 then 2 else 3) 0 =
          i % (fun j => if j = 0 then 2 else 3) 0 := by
      intro i hi
      have hi2 : i < 2 := hi
      have hc : i = 0 ∨ i = 1 := by omega
      rcases hc with rfl | rfl <;> decide
    have hminm : ∀ i : ℕ, i < (fun j => if j = 0 then 2 else 3) 0 →
        1 < Audit.A2787s31.denumB 2 (fun j => if j = 0 then 2 else 3) ((fun j => if j = 0 then 6 else 9) i) := by
      intro i hi
      have hi2 : i < 2 := hi
      have hc : i = 0 ∨ i = 1 := by omega
      rcases hc with rfl | rfl <;> rw [hden] <;> decide
    have houtm : ∀ i : ℕ, i < (fun j => if j = 0 then 2 else 3) 0 →
        ¬ 1 < Audit.A2787s31.denumB 2 (fun j => if j = 0 then 2 else 3)
          ((fun j => if j = 0 then 6 else 9) i - (fun j => if j = 0 then 2 else 3) 0) := by
      intro i hi
      have hi2 : i < 2 := hi
      have hc : i = 0 ∨ i = 1 := by omega
      rcases hc with rfl | rfl <;> rw [hden] <;> decide
    have heq := hclaim 2 (by norm_num) (fun i => if i = 0 then 2 else 3) hpos hmin hgcd 1 0 2
      (by norm_num) (by norm_num) (fun i => if i = 0 then 6 else 9) hmodm hminm houtm
    rw [hweight, hval] at heq
    have heq2 : (191 : ℂ) =
        (∑ i ∈ Finset.Icc 1 (2 - 1), ∑ j ∈ Finset.Icc 1 (((fun t => if t = 0 then 6 else 9) i - i) / 2),
          (2 : ℂ) ^ ((fun t => if t = 0 then 6 else 9) i - j * 2) *
            (((fun t => if t = 0 then 6 else 9) i - j * 2 : ℕ) : ℂ) ^ 0) +
        ∑ j ∈ Finset.Icc 1 (((fun t => if t = 0 then 6 else 9) 0 - 2) / 2),
          (2 : ℂ) ^ ((fun t => if t = 0 then 6 else 9) 0 - j * 2) *
            (((fun t => if t = 0 then 6 else 9) 0 - j * 2 : ℕ) : ℂ) ^ 0 := heq
    have hr0 : Finset.Icc 1 (2 - 1) = {1} := by decide
    have hr1 : Finset.Icc 1 (((fun t => if t = 0 then 6 else 9) 1 - 1) / 2) = {1, 2, 3, 4} := by decide
    have hr2 : Finset.Icc 1 (((fun t => if t = 0 then 6 else 9) 0 - 2) / 2) = {1, 2} := by decide
    rw [hr0, hr2, Finset.sum_singleton, hr1] at heq2
    norm_num [Finset.sum_insert, Finset.sum_singleton] at heq2
  constructor
  · intro h
    exact absurd h Audit.A2787.refute_claim_31
  · intro h
    exact absurd h hnot

end Sub.S2787s31
