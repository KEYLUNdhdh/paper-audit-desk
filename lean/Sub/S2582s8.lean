import Mathlib
import Audit.A2582
import Audit.A2582s8

set_option autoImplicit false

namespace Sub.S2582s8

theorem aux_xi_eq : Audit.A2582.xi 5 = Audit.A2582s8.xi := by
  unfold Audit.A2582.xi Audit.A2582s8.xi
  congr 1
  push_cast
  ring

theorem aux_shift_sum (F : ℕ → ℂ) (t n : ℕ) :
    (∑ i ∈ Finset.range (t + n), F i) =
      (∑ i ∈ Finset.range t, F i) + ∑ j ∈ Finset.range n, F (t + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show t + (n + 1) = (t + n) + 1 by ring, Finset.sum_range_succ, ih,
        Finset.sum_range_succ]
      ring

theorem aux_ha0 : ∀ i, i < 25 →
    Audit.A2582.listedSeq 0 i = (Audit.A2582s8.f1[i]?).getD 0 := by decide

theorem aux_ha1 : ∀ i, i < 25 →
    Audit.A2582.listedSeq 1 i = (Audit.A2582s8.f2[i]?).getD 0 := by decide

theorem aux_ha2 : ∀ i, i < 25 →
    Audit.A2582.listedSeq 2 i = (Audit.A2582s8.f3[i]?).getD 0 := by decide

theorem aux_ha3 : ∀ i, i < 25 →
    Audit.A2582.listedSeq 3 i = (Audit.A2582s8.f4[i]?).getD 0 := by decide

theorem aux_ha4 : ∀ i, i < 25 →
    Audit.A2582.listedSeq 4 i = (Audit.A2582s8.f5[i]?).getD 0 := by decide

theorem aux_corrPair_eq_corr {a : ℕ → ZMod 5} {f : List (ZMod 5)}
    (ha : ∀ i, i < 25 → a i = (f[i]?).getD 0) (τ : ℤ) :
    Audit.A2582s8.corrPair f f τ = Audit.A2582.corr a a 25 τ := by
  by_cases hτ : 0 ≤ τ
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, τ = (t : ℤ) :=
      ⟨τ.toNat, by rw [Int.toNat_of_nonneg hτ]⟩
    unfold Audit.A2582s8.corrPair Audit.A2582.corr Audit.A2582.corrPos
    rw [if_pos (Int.natCast_nonneg t)]
    simp only [Int.toNat_natCast]
    have hterm : ∀ i ∈ Finset.range 25,
        (if 0 ≤ (i : ℤ) + (t : ℤ) ∧ (i : ℤ) + (t : ℤ) < 25 then
          Audit.A2582s8.xi ^
            (((f[i]?).getD 0 - (f[Int.toNat ((i : ℤ) + (t : ℤ))]?).getD 0).val)
        else 0) =
        if i + t < 25 then
          Audit.A2582s8.xi ^ (((f[i]?).getD 0 - (f[i + t]?).getD 0).val)
        else 0 := by
      intro i hi
      have hi25 : i < 25 := Finset.mem_range.mp hi
      by_cases h : i + t < 25
      · have hcond : 0 ≤ (i : ℤ) + (t : ℤ) ∧ (i : ℤ) + (t : ℤ) < 25 := by
          constructor <;> omega
        have hidx : Int.toNat ((i : ℤ) + (t : ℤ)) = i + t := by
          rw [← Nat.cast_add, Int.toNat_natCast]
        rw [if_pos hcond, if_pos h, hidx]
      · have hcond : ¬ (0 ≤ (i : ℤ) + (t : ℤ) ∧ (i : ℤ) + (t : ℤ) < 25) := by omega
        rw [if_neg hcond, if_neg h]
    have hsum : (∑ i ∈ Finset.range 25,
        if 0 ≤ (i : ℤ) + (t : ℤ) ∧ (i : ℤ) + (t : ℤ) < 25 then
          Audit.A2582s8.xi ^
            (((f[i]?).getD 0 - (f[Int.toNat ((i : ℤ) + (t : ℤ))]?).getD 0).val)
        else 0) =
        ∑ i ∈ Finset.range 25,
          if i + t < 25 then
            Audit.A2582s8.xi ^ (((f[i]?).getD 0 - (f[i + t]?).getD 0).val)
          else 0 :=
      Finset.sum_congr rfl hterm
    rw [hsum]
    have hsubset : (∑ i ∈ Finset.range 25,
        if i + t < 25 then
          Audit.A2582s8.xi ^ (((f[i]?).getD 0 - (f[i + t]?).getD 0).val)
        else 0) =
        ∑ i ∈ Finset.range (25 - t),
          if i + t < 25 then
            Audit.A2582s8.xi ^ (((f[i]?).getD 0 - (f[i + t]?).getD 0).val)
          else 0 := by
      apply Eq.symm
      apply Finset.sum_subset
      · intro i hi
        simp only [Finset.mem_range] at hi ⊢
        omega
      · intro i hi hi2
        simp only [Finset.mem_range] at hi hi2
        have hnot : ¬ i + t < 25 := by omega
        rw [if_neg hnot]
    rw [hsubset]
    apply Finset.sum_congr rfl
    intro i hi
    have hi1 : i < 25 - t := Finset.mem_range.mp hi
    have hlt : i + t < 25 := by omega
    have hi25 : i < 25 := by omega
    rw [if_pos hlt, ← aux_xi_eq, ← ha i hi25, ← ha (i + t) hlt]
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, τ = -(t : ℤ) :=
      ⟨(-τ).toNat, by
        rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ -τ by omega)]
        simp⟩
    unfold Audit.A2582s8.corrPair Audit.A2582.corr
    rw [if_neg hτ]
    simp only [neg_neg, Int.toNat_natCast]
    have hterm : ∀ i ∈ Finset.range 25,
        (if 0 ≤ (i : ℤ) + (-(t : ℤ)) ∧ (i : ℤ) + (-(t : ℤ)) < 25 then
          Audit.A2582s8.xi ^
            (((f[i]?).getD 0 - (f[Int.toNat ((i : ℤ) + (-(t : ℤ)))]?).getD 0).val)
        else 0) =
        if t ≤ i then
          Audit.A2582s8.xi ^ (((f[i]?).getD 0 - (f[i - t]?).getD 0).val)
        else 0 := by
      intro i hi
      have hi25 : i < 25 := Finset.mem_range.mp hi
      by_cases h : t ≤ i
      · have hcond : 0 ≤ (i : ℤ) + (-(t : ℤ)) ∧ (i : ℤ) + (-(t : ℤ)) < 25 := by
          constructor <;> omega
        have hidx : Int.toNat ((i : ℤ) + (-(t : ℤ))) = i - t := by
          have heq : (i : ℤ) + (-(t : ℤ)) = ((i - t : ℕ) : ℤ) := by
            rw [Nat.cast_sub h]
            ring
          rw [heq, Int.toNat_natCast]
        rw [if_pos hcond, if_pos h, hidx]
      · have hcond : ¬ (0 ≤ (i : ℤ) + (-(t : ℤ)) ∧ (i : ℤ) + (-(t : ℤ)) < 25) := by omega
        rw [if_neg hcond, if_neg h]
    have hsum : (∑ i ∈ Finset.range 25,
        if 0 ≤ (i : ℤ) + (-(t : ℤ)) ∧ (i : ℤ) + (-(t : ℤ)) < 25 then
          Audit.A2582s8.xi ^
            (((f[i]?).getD 0 - (f[Int.toNat ((i : ℤ) + (-(t : ℤ)))]?).getD 0).val)
        else 0) =
        ∑ i ∈ Finset.range 25,
          if t ≤ i then
            Audit.A2582s8.xi ^ (((f[i]?).getD 0 - (f[i - t]?).getD 0).val)
          else 0 :=
      Finset.sum_congr rfl hterm
    rw [hsum]
    by_cases ht25 : t ≤ 25
    · have hsplit : (∑ i ∈ Finset.range 25,
          if t ≤ i then
            Audit.A2582s8.xi ^ (((f[i]?).getD 0 - (f[i - t]?).getD 0).val)
          else 0) =
          (∑ i ∈ Finset.range t,
            if t ≤ i then
              Audit.A2582s8.xi ^ (((f[i]?).getD 0 - (f[i - t]?).getD 0).val)
            else 0) +
          ∑ j ∈ Finset.range (25 - t),
            if t ≤ t + j then
              Audit.A2582s8.xi ^ (((f[t + j]?).getD 0 - (f[t + j - t]?).getD 0).val)
            else 0 := by
        have h := aux_shift_sum
          (fun i => if t ≤ i then
            Audit.A2582s8.xi ^ (((f[i]?).getD 0 - (f[i - t]?).getD 0).val)
          else 0) t (25 - t)
        rw [show t + (25 - t) = 25 by omega] at h
        exact h
      rw [hsplit]
      have hfirst : (∑ i ∈ Finset.range t,
          if t ≤ i then
            Audit.A2582s8.xi ^ (((f[i]?).getD 0 - (f[i - t]?).getD 0).val)
          else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hi1 : i < t := Finset.mem_range.mp hi
        rw [if_neg (by omega)]
      rw [hfirst, zero_add]
      apply Finset.sum_congr rfl
      intro j hj
      have hj1 : j < 25 - t := Finset.mem_range.mp hj
      have hlt1 : t + j < 25 := by omega
      have hltj : j < 25 := by omega
      have hle : t ≤ t + j := by omega
      have hsub : t + j - t = j := by omega
      have hcomm : t + j = j + t := by ring
      rw [if_pos hle, hsub, ← aux_xi_eq, ← ha (t + j) hlt1, ← ha j hltj, hcomm]
    · have hzeroR : (∑ i ∈ Finset.range (25 - t),
          (Audit.A2582.xi 5) ^ (a (i + t) - a i).val) = 0 := by
        have hz : 25 - t = 0 := by omega
        rw [hz]
        simp
      rw [hzeroR]
      apply Finset.sum_eq_zero
      intro i hi
      have hi25 : i < 25 := Finset.mem_range.mp hi
      rw [if_neg (by omega)]

theorem aux_corrSet_eq (τ : ℤ) :
    Audit.A2582.corrSet (fun n : Fin 5 => Audit.A2582.listedSeq n.val)
        (fun n : Fin 5 => Audit.A2582.listedSeq n.val) 25 τ =
      Audit.A2582s8.aacfSet
        [Audit.A2582s8.f1, Audit.A2582s8.f2, Audit.A2582s8.f3,
          Audit.A2582s8.f4, Audit.A2582s8.f5] τ := by
  have e0 := aux_corrPair_eq_corr aux_ha0 τ
  have e1 := aux_corrPair_eq_corr aux_ha1 τ
  have e2 := aux_corrPair_eq_corr aux_ha2 τ
  have e3 := aux_corrPair_eq_corr aux_ha3 τ
  have e4 := aux_corrPair_eq_corr aux_ha4 τ
  unfold Audit.A2582.corrSet Audit.A2582s8.aacfSet
  rw [Fin.sum_univ_eq_sum_range
    (fun n => Audit.A2582.corr (Audit.A2582.listedSeq n)
      (Audit.A2582.listedSeq n) 25 τ) 5]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [e0, e1, e2, e3, e4]
  ring

theorem solution : Audit.A2582.claim_8 ↔ Audit.A2582s8.claim_1 := by
  constructor
  · intro h
    have hcss := h
    unfold Audit.A2582.claim_8 Audit.A2582.IsCSS at hcss
    unfold Audit.A2582s8.claim_1
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro τ hτ
    rw [← aux_corrSet_eq τ]
    exact hcss τ hτ
  · intro h
    unfold Audit.A2582s8.claim_1 at h
    obtain ⟨_, _, _, _, _, _, h2⟩ := h
    unfold Audit.A2582.claim_8 Audit.A2582.IsCSS
    intro τ hτ
    rw [aux_corrSet_eq τ]
    exact h2 τ hτ

end Sub.S2582s8
