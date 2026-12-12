import Mathlib
import Audit.A2602
import Audit.A2602s8

set_option autoImplicit false

namespace Sub.S2602s8

theorem aux_xi_eq : Audit.A2602.xi 5 = Audit.A2602s8.xi := by
  simp [Audit.A2602.xi, Audit.A2602s8.xi]

theorem aux_seq_nat : ∀ n (hn : n < 5) i (hi : i < 25),
    Audit.A2602.listedSeq n i = Audit.A2602s8.Fseq ⟨n, hn⟩ ⟨i, hi⟩ := by
  decide

theorem aux_seq_eq (n : Fin 5) (i : Fin 25) :
    Audit.A2602.listedSeq n.val i.val = Audit.A2602s8.Fseq n i := by
  simpa using aux_seq_nat n.val n.isLt i.val i.isLt

theorem aux_toNat_le {τ : ℤ} (h0 : 0 ≤ τ) (h24 : τ ≤ 24) : τ.toNat ≤ 25 := by
  have hcast : ((τ.toNat : ℤ)) = τ := Int.toNat_of_nonneg h0
  have hle : ((τ.toNat : ℤ)) ≤ 24 := by
    rw [hcast]
    exact h24
  have hleNat : τ.toNat ≤ 24 := by exact_mod_cast hle
  exact le_trans hleNat (by norm_num)

theorem aux_negToNat_le {τ : ℤ} (h1 : -24 ≤ τ) (h2 : τ ≤ -1) : (-τ).toNat ≤ 25 := by
  have hnonneg : (0 : ℤ) ≤ -τ := by omega
  have hcast : (((-τ).toNat : ℤ)) = -τ := Int.toNat_of_nonneg hnonneg
  have hle : (((-τ).toNat : ℤ)) ≤ 24 := by
    rw [hcast]
    omega
  have hleNat : (-τ).toNat ≤ 24 := by exact_mod_cast hle
  exact le_trans hleNat (by norm_num)

theorem aux_sub_toNat_eq_zero {τ : ℤ} (h0 : 0 ≤ τ) (h24 : 24 < τ) :
    25 - τ.toNat = 0 := by
  have hcast : ((τ.toNat : ℤ)) = τ := Int.toNat_of_nonneg h0
  have hge : (25 : ℤ) ≤ ((τ.toNat : ℤ)) := by
    rw [hcast]
    omega
  have hgeNat : 25 ≤ τ.toNat := by exact_mod_cast hge
  exact Nat.sub_eq_zero_of_le hgeNat

theorem aux_sub_negToNat_eq_zero {τ : ℤ} (h : τ < -24) :
    25 - (-τ).toNat = 0 := by
  have hnonneg : (0 : ℤ) ≤ -τ := by omega
  have hcast : (((-τ).toNat : ℤ)) = -τ := Int.toNat_of_nonneg hnonneg
  have hge : (25 : ℤ) ≤ (((-τ).toNat : ℤ)) := by
    rw [hcast]
    omega
  have hgeNat : 25 ≤ (-τ).toNat := by exact_mod_cast hge
  exact Nat.sub_eq_zero_of_le hgeNat

theorem aux_dite_sum {t : ℕ} (ht : t ≤ 25) (F : ℕ → ℂ)
    (H : ∀ i : Fin 25, i.val + t < 25 → ℂ)
    (hH : ∀ i (hi : i.val + t < 25), H i hi = F i.val) :
    (∑ i : Fin 25, if h : i.val + t < 25 then H i h else 0)
      = ∑ i ∈ Finset.range (25 - t), F i := by
  have h1 : (∑ i : Fin 25, if h : i.val + t < 25 then H i h else 0)
      = ∑ i : Fin 25, (if i.val < 25 - t then F i.val else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val + t < 25
    · have hi2 : i.val < 25 - t := by omega
      rw [dif_pos hi, if_pos hi2, hH i hi]
    · have hi2 : ¬ i.val < 25 - t := by omega
      rw [dif_neg hi, if_neg hi2]
  rw [h1, Fin.sum_univ_eq_sum_range (fun k => if k < 25 - t then F k else 0) 25]
  have h2 : (Finset.range 25).filter (fun i => i < 25 - t) = Finset.range (25 - t) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨by omega, h⟩
  rw [← h2, Finset.sum_filter]

theorem aux_corr_eq (n : Fin 5) (τ : ℤ) :
    Audit.A2602.corr (Audit.A2602.listedSeq n.val) (Audit.A2602.listedSeq n.val) 25 τ =
      Audit.A2602s8.Rpair (Audit.A2602s8.Fseq n) (Audit.A2602s8.Fseq n) τ := by
  by_cases h0 : 0 ≤ τ
  · by_cases h24 : τ ≤ 24
    · have hterm : ∀ i (hi : i.val + τ.toNat < 25),
          Audit.A2602s8.xi ^ ((Audit.A2602s8.Fseq n i - Audit.A2602s8.Fseq n ⟨i.val + τ.toNat, hi⟩).val : ℤ)
            = (Audit.A2602.xi 5) ^ ((Audit.A2602.listedSeq n.val i.val - Audit.A2602.listedSeq n.val (i.val + τ.toNat)).val) := by
        intro i hi
        rw [← aux_xi_eq, zpow_natCast, ← aux_seq_eq n i, ← aux_seq_eq n ⟨i.val + τ.toNat, hi⟩]
      have hR : (∑ i : Fin 25, if h : i.val + τ.toNat < 25 then
            Audit.A2602s8.xi ^ ((Audit.A2602s8.Fseq n i - Audit.A2602s8.Fseq n ⟨i.val + τ.toNat, h⟩).val : ℤ) else 0)
          = ∑ i ∈ Finset.range (25 - τ.toNat),
            (Audit.A2602.xi 5) ^ ((Audit.A2602.listedSeq n.val i - Audit.A2602.listedSeq n.val (i + τ.toNat)).val) :=
        aux_dite_sum (t := τ.toNat) (aux_toNat_le h0 h24)
          (fun i => (Audit.A2602.xi 5) ^ ((Audit.A2602.listedSeq n.val i - Audit.A2602.listedSeq n.val (i + τ.toNat)).val))
          (fun i hi => Audit.A2602s8.xi ^ ((Audit.A2602s8.Fseq n i - Audit.A2602s8.Fseq n ⟨i.val + τ.toNat, hi⟩).val : ℤ))
          hterm
      unfold Audit.A2602.corr Audit.A2602.corrPos Audit.A2602s8.Rpair
      rw [if_pos h0, if_pos ⟨h0, h24⟩, hR]
    · unfold Audit.A2602.corr Audit.A2602.corrPos Audit.A2602s8.Rpair
      rw [if_pos h0, if_neg (show ¬ (0 ≤ τ ∧ τ ≤ 24) by omega), if_neg (show ¬ (-24 ≤ τ ∧ τ ≤ -1) by omega)]
      have hz : 25 - τ.toNat = 0 := aux_sub_toNat_eq_zero h0 (by omega)
      simp [hz]
  · by_cases hm24 : -24 ≤ τ
    · have hterm : ∀ i (hi : i.val + (-τ).toNat < 25),
          Audit.A2602s8.xi ^ ((Audit.A2602s8.Fseq n ⟨i.val + (-τ).toNat, hi⟩ - Audit.A2602s8.Fseq n i).val : ℤ)
            = (Audit.A2602.xi 5) ^ ((Audit.A2602.listedSeq n.val (i.val + (-τ).toNat) - Audit.A2602.listedSeq n.val i.val).val) := by
        intro i hi
        rw [← aux_xi_eq, zpow_natCast, ← aux_seq_eq n ⟨i.val + (-τ).toNat, hi⟩, ← aux_seq_eq n i]
      have hR : (∑ i : Fin 25, if h : i.val + (-τ).toNat < 25 then
            Audit.A2602s8.xi ^ ((Audit.A2602s8.Fseq n ⟨i.val + (-τ).toNat, h⟩ - Audit.A2602s8.Fseq n i).val : ℤ) else 0)
          = ∑ i ∈ Finset.range (25 - (-τ).toNat),
            (Audit.A2602.xi 5) ^ ((Audit.A2602.listedSeq n.val (i + (-τ).toNat) - Audit.A2602.listedSeq n.val i).val) :=
        aux_dite_sum (t := (-τ).toNat) (aux_negToNat_le hm24 (by omega))
          (fun i => (Audit.A2602.xi 5) ^ ((Audit.A2602.listedSeq n.val (i + (-τ).toNat) - Audit.A2602.listedSeq n.val i).val))
          (fun i hi => Audit.A2602s8.xi ^ ((Audit.A2602s8.Fseq n ⟨i.val + (-τ).toNat, hi⟩ - Audit.A2602s8.Fseq n i).val : ℤ))
          hterm
      unfold Audit.A2602.corr Audit.A2602s8.Rpair
      rw [if_neg h0, if_neg (show ¬ (0 ≤ τ ∧ τ ≤ 24) by omega), if_pos (show -24 ≤ τ ∧ τ ≤ -1 by omega), hR]
    · unfold Audit.A2602.corr Audit.A2602s8.Rpair
      rw [if_neg h0, if_neg (show ¬ (0 ≤ τ ∧ τ ≤ 24) by omega), if_neg (show ¬ (-24 ≤ τ ∧ τ ≤ -1) by omega)]
      have hz : 25 - (-τ).toNat = 0 := aux_sub_negToNat_eq_zero (by omega)
      simp [hz]

theorem aux_corrSet_eq_RF (τ : ℤ) :
    Audit.A2602.corrSet (fun n : Fin 5 => Audit.A2602.listedSeq n.val)
        (fun n : Fin 5 => Audit.A2602.listedSeq n.val) 25 τ = Audit.A2602s8.RF τ := by
  unfold Audit.A2602.corrSet Audit.A2602s8.RF
  apply Finset.sum_congr rfl
  intro n _
  exact aux_corr_eq n τ

theorem solution : Audit.A2602.claim_8 ↔ Audit.A2602s8.claim_1 := by
  constructor
  · intro h τ hτ
    rw [← aux_corrSet_eq_RF τ]
    exact h τ hτ
  · intro h τ hτ
    rw [aux_corrSet_eq_RF τ]
    exact h τ hτ

end Sub.S2602s8
