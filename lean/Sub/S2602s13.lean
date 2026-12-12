import Mathlib
import Audit.A2602
import Audit.A2602s13

set_option autoImplicit false

namespace Sub.S2602s13

theorem aux_nthOr_getD (i : ℕ) (l : List ℕ) :
    Audit.A2602s13.nthOr i l = l.getD i 0 := by
  induction i generalizing l with
  | zero =>
      cases l with
      | nil => simp [Audit.A2602s13.nthOr]
      | cons x xs => simp [Audit.A2602s13.nthOr]
  | succ i ih =>
      cases l with
      | nil => simp [Audit.A2602s13.nthOr]
      | cons x xs => simp [Audit.A2602s13.nthOr, ih xs]

theorem aux_getD_zero_or_mem (i : ℕ) (l : List ℕ) :
    l.getD i 0 = 0 ∨ l.getD i 0 ∈ l := by
  induction i generalizing l with
  | zero =>
      cases l with
      | nil => left; simp
      | cons x xs => right; simp
  | succ i ih =>
      cases l with
      | nil => left; simp
      | cons x xs =>
          rcases ih xs with h | h
          · left
            simp only [List.getD]
            exact h
          · right
            simp only [List.getD]
            exact List.mem_cons_of_mem x h

theorem aux_tabRow_length : ∀ s n, s < 9 → n < 3 →
    (Audit.A2602s13.tabRow s n).length = 27 := by
  intro s n hs hn
  interval_cases s <;> interval_cases n <;> decide

theorem aux_tabRow_lt : ∀ s n, s < 9 → n < 3 →
    ∀ x ∈ Audit.A2602s13.tabRow s n, x < 3 := by
  intro s n hs hn
  interval_cases s <;> interval_cases n <;> decide

theorem aux_tabRow_eq : ∀ s n, s < 9 → n < 3 →
    Audit.A2602s13.tabRow s n =
      (Audit.A2602.tableRows.getD s []).getD n [] := by
  intro s n hs hn
  interval_cases s <;> interval_cases n <;> decide

theorem aux_tabVal_lt : ∀ s n i, s < 9 → n < 3 → i < 27 →
    Audit.A2602s13.tabVal s n i < 3 := by
  intro s n i hs hn hi
  have hrow := aux_tabRow_lt s n hs hn
  have hor := aux_getD_zero_or_mem i (Audit.A2602s13.tabRow s n)
  simp only [Audit.A2602s13.tabVal, aux_nthOr_getD]
  rcases hor with h | h
  · rw [h]; norm_num
  · exact hrow _ h

theorem aux_genVal_lt (p n i : ℕ) : Audit.A2602s13.genVal p n i < 3 := by
  unfold Audit.A2602s13.genVal
  exact Nat.mod_lt _ (by decide)

theorem aux_gen_cast (p n i : ℕ) :
    ((Audit.A2602s13.genVal p n i : ℕ) : ZMod 3) =
      Audit.A2602.zccsSeqExample p n i := by
  have hc00 : Audit.A2602.cEx3 0 0 = 1 := by decide
  have hc01 : Audit.A2602.cEx3 0 1 = 2 := by decide
  have hc02 : Audit.A2602.cEx3 0 2 = 1 := by decide
  have hc10 : Audit.A2602.cEx3 1 0 = 0 := by decide
  have hc11 : Audit.A2602.cEx3 1 1 = 1 := by decide
  have hc12 : Audit.A2602.cEx3 1 2 = 2 := by decide
  simp [Audit.A2602s13.genVal, Audit.A2602s13.digAt, Audit.A2602s13.piVal,
    Audit.A2602s13.cVal, Audit.A2602s13.qv, Audit.A2602s13.mv,
    Audit.A2602s13.vv, Audit.A2602s13.alphaVal, Audit.A2602s13.betaVal,
    Audit.A2602s13.c0Val, Audit.A2602.zccsSeqExample, Audit.A2602.zccsSeq,
    Audit.A2602.zccsVal, Audit.A2602.crossSum, Audit.A2602.uniSum,
    Audit.A2602.digitVec, Audit.A2602.digitZ, Audit.A2602.digit,
    hc00, hc01, hc02, hc10, hc11, hc12, Finset.sum_range_succ] <;> ring

theorem aux_tabVal_cast : ∀ s n i, s < 9 → n < 3 → i < 27 →
    ((Audit.A2602s13.tabVal s n i : ℕ) : ZMod 3) =
      Audit.A2602.tableSeq s n i := by
  intro s n i hs hn hi
  have hlist := aux_tabRow_eq s n hs hn
  simp only [Audit.A2602s13.tabVal, Audit.A2602.tableSeq, aux_nthOr_getD, hlist]

theorem aux_tab_eq_gen : ∀ s n i, s < 9 → n < 3 → i < 27 →
    Audit.A2602s13.tabVal s n i = Audit.A2602s13.genVal s n i := by
  intro s n i hs hn hi
  have h13 := Audit.A2602.prove_claim_13
  unfold Audit.A2602.claim_13 at h13
  have hcast : ((Audit.A2602s13.tabVal s n i : ℕ) : ZMod 3) =
      ((Audit.A2602s13.genVal s n i : ℕ) : ZMod 3) := by
    rw [aux_tabVal_cast s n i hs hn hi, h13 s hs n hn i hi,
      ← aux_gen_cast s n i]
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hmodeq : Audit.A2602s13.tabVal s n i % 3 =
      Audit.A2602s13.genVal s n i % 3 := hmod
  rw [Nat.mod_eq_of_lt (aux_tabVal_lt s n i hs hn hi),
    Nat.mod_eq_of_lt (aux_genVal_lt s n i)] at hmodeq
  exact hmodeq

theorem aux_genVal_lt_bounded : ∀ s n i, s < 9 → n < 3 → i < 27 →
    Audit.A2602s13.genVal s n i < 3 := by
  intro s n i _ _ _
  exact aux_genVal_lt s n i

theorem aux_genVal_cast_table : ∀ s n i, s < 9 → n < 3 → i < 27 →
    ((Audit.A2602s13.genVal s n i : ℕ) : ZMod 3) =
      Audit.A2602.tableSeq s n i := by
  intro s n i hs hn hi
  rw [← aux_tab_eq_gen s n i hs hn hi]
  exact aux_tabVal_cast s n i hs hn hi

theorem aux_xi3_eq : Audit.A2602s13.xi3 = Audit.A2602.xi 3 := by
  simp [Audit.A2602s13.xi3, Audit.A2602.xi]

theorem aux_xi_pow_int_mod (d : ℤ) :
    (Audit.A2602.xi 3) ^ d = (Audit.A2602.xi 3) ^ ((d % 3).toNat) := by
  have hne : Audit.A2602.xi 3 ≠ 0 := by
    unfold Audit.A2602.xi
    exact Complex.exp_ne_zero _
  have h3 : (Audit.A2602.xi 3) ^ (3 : ℤ) = 1 := by
    have h := Audit.A2602.aux_xi_pow (q := 3) (by norm_num)
    simpa using h
  have h3nat : (Audit.A2602.xi 3) ^ 3 = 1 := by
    simpa using h3
  have hmod_nonneg : 0 ≤ d % 3 := Int.emod_nonneg d (by norm_num)
  have hd : d = 3 * (d / 3) + d % 3 := by omega
  have hpow3 : (Audit.A2602.xi 3) ^ (3 * (d / 3)) = 1 := by
    by_cases hk : 0 ≤ d / 3
    · have hcast : ((3 * (d / 3).toNat : ℕ) : ℤ) = 3 * (d / 3) := by
        simp [Int.toNat_of_nonneg hk]
      rw [← hcast, zpow_natCast, pow_mul, h3nat, one_pow]
    · have hk2 : 0 ≤ -(d / 3) := by omega
      have hcast : ((3 * (-(d / 3)).toNat : ℕ) : ℤ) = -(3 * (d / 3)) := by
        simp [Int.toNat_of_nonneg hk2]
      have hcast2 : (3 * (d / 3)) = -((3 * (-(d / 3)).toNat : ℕ) : ℤ) := by
        simp [hcast]
      rw [hcast2, zpow_neg, zpow_natCast, pow_mul, h3nat, one_pow, inv_one]
  have hfin : (Audit.A2602.xi 3) ^ ((d % 3).toNat) =
      (Audit.A2602.xi 3) ^ (d % 3) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nonneg]
  conv_lhs => rw [hd]
  rw [zpow_add₀ hne, hpow3, one_mul, ← hfin]

theorem aux_term_eq (a b : ℕ) (ha : a < 3) (hb : b < 3) :
    Audit.A2602s13.xi3 ^ ((a : ℤ) - (b : ℤ)) =
      (Audit.A2602.xi 3) ^ (((a : ZMod 3) - (b : ZMod 3)).val) := by
  have hexp : (((a : ℤ) - (b : ℤ)) % 3).toNat =
      (((a : ZMod 3) - (b : ZMod 3)).val) := by
    interval_cases a <;> interval_cases b <;> decide
  rw [aux_xi3_eq, aux_xi_pow_int_mod, hexp]

theorem aux_rsets_eq_corr (S : ℕ → ℕ → ℕ → ℕ) (s1 s2 : ℕ)
    (hs1 : s1 < 9) (hs2 : s2 < 9) (τ : ℤ) (hτ : |τ| ≤ 8)
    (hcast : ∀ s n i, s < 9 → n < 3 → i < 27 →
      ((S s n i : ℕ) : ZMod 3) = Audit.A2602.tableSeq s n i)
    (hlt : ∀ s n i, s < 9 → n < 3 → i < 27 → S s n i < 3) :
    Audit.A2602s13.Rsets S s1 s2 τ =
      Audit.A2602.corrSet (fun n : Fin 3 => Audit.A2602.tableSeq s1 n.val)
        (fun n : Fin 3 => Audit.A2602.tableSeq s2 n.val) 27 τ := by
  have habs : -8 ≤ τ ∧ τ ≤ 8 := abs_le.mp hτ
  have hnatAbs : τ.natAbs ≤ 8 := by omega
  unfold Audit.A2602s13.Rsets Audit.A2602.corrSet
  rw [Fin.sum_univ_eq_sum_range
    (fun n => Audit.A2602.corr (Audit.A2602.tableSeq s1 n)
      (Audit.A2602.tableSeq s2 n) 27 τ) 3]
  refine Finset.sum_congr rfl ?_
  intro n hn
  have hn3 : n < 3 := Finset.mem_range.mp hn
  by_cases hpos : 0 ≤ τ
  · have ht8 : τ.toNat ≤ 8 := by
      rw [Audit.A2602.aux_toNat_eq_natAbs_of_nonneg hpos]
      exact hnatAbs
    have hacc : 0 ≤ τ ∧ τ ≤ 26 := ⟨hpos, by omega⟩
    have hL : Audit.A2602s13.accf (fun i => S s1 n i) (fun i => S s2 n i) τ =
        ∑ i ∈ Finset.range (27 - τ.toNat),
          Audit.A2602s13.xi3 ^ ((S s1 n i : ℤ) - (S s2 n (i + τ.toNat) : ℤ)) := by
      unfold Audit.A2602s13.accf
      rw [if_pos hacc]
    have hR : Audit.A2602.corr (Audit.A2602.tableSeq s1 n)
        (Audit.A2602.tableSeq s2 n) 27 τ =
        ∑ i ∈ Finset.range (27 - τ.toNat),
          (Audit.A2602.xi 3) ^
            ((Audit.A2602.tableSeq s1 n i -
              Audit.A2602.tableSeq s2 n (i + τ.toNat)).val) := by
      unfold Audit.A2602.corr Audit.A2602.corrPos
      rw [if_pos hpos]
    rw [hL, hR]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi27 : i < 27 - τ.toNat := Finset.mem_range.mp hi
    have hi1 : i < 27 := by omega
    have hi2 : i + τ.toNat < 27 := by omega
    rw [← hcast s1 n i hs1 hn3 hi1,
      ← hcast s2 n (i + τ.toNat) hs2 hn3 hi2]
    exact aux_term_eq _ _ (hlt s1 n i hs1 hn3 hi1)
      (hlt s2 n (i + τ.toNat) hs2 hn3 hi2)
  · have hneg : τ < 0 := by omega
    have ht8 : (-τ).toNat ≤ 8 := by
      rw [Audit.A2602.aux_toNat_eq_natAbs_of_nonneg
        (show (0 : ℤ) ≤ -τ by omega), Int.natAbs_neg]
      exact hnatAbs
    have hrange : (-τ).toNat = τ.natAbs := by
      rw [Audit.A2602.aux_toNat_eq_natAbs_of_nonneg
        (show (0 : ℤ) ≤ -τ by omega), Int.natAbs_neg]
    have hnot : ¬ (0 ≤ τ ∧ τ ≤ 26) := by omega
    have hacc2 : (1 - 27 : ℤ) ≤ τ ∧ τ ≤ -1 := by omega
    have hL : Audit.A2602s13.accf (fun i => S s1 n i) (fun i => S s2 n i) τ =
        ∑ i ∈ Finset.range (27 - τ.natAbs),
          Audit.A2602s13.xi3 ^ ((S s1 n (i + τ.natAbs) : ℤ) - (S s2 n i : ℤ)) := by
      unfold Audit.A2602s13.accf
      rw [if_neg hnot, if_pos hacc2]
    have hR : Audit.A2602.corr (Audit.A2602.tableSeq s1 n)
        (Audit.A2602.tableSeq s2 n) 27 τ =
        ∑ i ∈ Finset.range (27 - τ.natAbs),
          (Audit.A2602.xi 3) ^
            ((Audit.A2602.tableSeq s1 n (i + τ.natAbs) -
              Audit.A2602.tableSeq s2 n i).val) := by
      unfold Audit.A2602.corr
      rw [if_neg hpos, hrange]
    rw [hL, hR]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi27 : i < 27 - τ.natAbs := Finset.mem_range.mp hi
    have hi1 : i + τ.natAbs < 27 := by omega
    have hi2 : i < 27 := by omega
    rw [← hcast s1 n (i + τ.natAbs) hs1 hn3 hi1,
      ← hcast s2 n i hs2 hn3 hi2]
    exact aux_term_eq _ _ (hlt s1 n (i + τ.natAbs) hs1 hn3 hi1)
      (hlt s2 n i hs2 hn3 hi2)

theorem aux_isZCCS_of (S : ℕ → ℕ → ℕ → ℕ)
    (hcast : ∀ s n i, s < 9 → n < 3 → i < 27 →
      ((S s n i : ℕ) : ZMod 3) = Audit.A2602.tableSeq s n i)
    (hlt : ∀ s n i, s < 9 → n < 3 → i < 27 → S s n i < 3) :
    Audit.A2602s13.IsZCCS S := by
  have h20 := Audit.A2602.prove_claim_20
  unfold Audit.A2602.claim_20 Audit.A2602.IsZCCS at h20
  obtain ⟨h0, hmid, hcross⟩ := h20
  unfold Audit.A2602s13.IsZCCS
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [aux_rsets_eq_corr S p p hp hp 0 (by norm_num) hcast hlt]
    have h := h0 ⟨p, hp⟩
    simpa using h
  · intro p hp τ hτ1 hτ8
    rw [aux_rsets_eq_corr S p p hp hp τ hτ8 hcast hlt]
    refine hmid ⟨p, hp⟩ τ ?_ ?_
    · intro hτ0
      subst hτ0
      simp at hτ1
    · have habs : -8 ≤ τ ∧ τ ≤ 8 := abs_le.mp hτ8
      have hna : τ.natAbs ≤ 8 := by omega
      omega
  · intro p hp r hr hne τ _hτ0 hτ8
    rw [aux_rsets_eq_corr S p r hp hr τ hτ8 hcast hlt]
    refine hcross ⟨p, hp⟩ ⟨r, hr⟩ ?_ τ ?_
    · intro hfin
      apply hne
      exact congrArg Fin.val hfin
    · have habs : -8 ≤ τ ∧ τ ≤ 8 := abs_le.mp hτ8
      have hna : τ.natAbs ≤ 8 := by omega
      omega

theorem aux_isZCCS_tab : Audit.A2602s13.IsZCCS Audit.A2602s13.tabVal :=
  aux_isZCCS_of _ aux_tabVal_cast aux_tabVal_lt

theorem aux_isZCCS_gen : Audit.A2602s13.IsZCCS Audit.A2602s13.genVal :=
  aux_isZCCS_of _ aux_genVal_cast_table aux_genVal_lt_bounded

theorem aux_claim1 : Audit.A2602s13.claim_1 := by
  unfold Audit.A2602s13.claim_1
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact fun p hp n hn => aux_tabRow_length p n hp hn
  · exact fun p hp n hn i hi => aux_tab_eq_gen p n i hp hn hi
  · exact fun p hp n hn i hi => aux_tabVal_lt p n i hp hn hi
  · exact fun p _ n _ i _ => aux_genVal_lt p n i
  · exact aux_isZCCS_tab
  · exact aux_isZCCS_gen

theorem solution : Audit.A2602.claim_13 ↔ Audit.A2602s13.claim_1 := by
  constructor
  · intro _
    exact aux_claim1
  · intro _
    exact Audit.A2602.prove_claim_13

end Sub.S2602s13
