import Mathlib
import Audit.A2602
import Audit.A2602s20

set_option autoImplicit false

namespace Sub.S2602s20

theorem solution : Audit.A2602.claim_20 ↔ Audit.A2602s20.claim_1 := by
  have hxi : Audit.A2602.xi 3 = Audit.A2602s20.xi3 := by
    simp [Audit.A2602.xi, Audit.A2602s20.xi3]
  have hpow3 : Audit.A2602s20.xi3 ^ 3 = 1 := by
    rw [← hxi]
    exact Audit.A2602.aux_xi_pow (by norm_num)
  have hmul21 : Audit.A2602s20.xi3 ^ 2 * Audit.A2602s20.xi3 = 1 := by
    have he : Audit.A2602s20.xi3 ^ 2 * Audit.A2602s20.xi3 = Audit.A2602s20.xi3 ^ 3 := by ring
    rw [he]
    exact hpow3
  have hmul12 : Audit.A2602s20.xi3 * Audit.A2602s20.xi3 ^ 2 = 1 := by
    have he : Audit.A2602s20.xi3 * Audit.A2602s20.xi3 ^ 2 = Audit.A2602s20.xi3 ^ 3 := by ring
    rw [he]
    exact hpow3
  have he2 : Audit.A2602s20.xi3 ^ (2 : ℤ) = Audit.A2602s20.xi3 ^ (2 : ℕ) := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast]
  have he0 : Audit.A2602s20.xi3 ^ (0 : ℤ) = Audit.A2602s20.xi3 ^ (0 : ℕ) := by simp
  have he1 : Audit.A2602s20.xi3 ^ (1 : ℤ) = Audit.A2602s20.xi3 ^ (1 : ℕ) := by simp
  have hem1 : Audit.A2602s20.xi3 ^ (-1 : ℤ) = Audit.A2602s20.xi3 ^ (2 : ℕ) := by
    rw [zpow_neg_one]
    exact (eq_inv_of_mul_eq_one_left hmul21).symm
  have hem2 : Audit.A2602s20.xi3 ^ (-2 : ℤ) = Audit.A2602s20.xi3 ^ (1 : ℕ) := by
    rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg, he2, pow_one]
    exact (eq_inv_of_mul_eq_one_left hmul12).symm
  have hterm : ∀ x y : ZMod 3,
      Audit.A2602s20.xi3 ^ (x - y).val =
        Audit.A2602s20.xi3 ^ ((x.val : ℤ) - (y.val : ℤ)) := by
    intro x y
    have hcases : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
    have hv0 : (0 : ZMod 3).val = 0 := by decide
    have hv1 : (1 : ZMod 3).val = 1 := by decide
    have hv2 : (2 : ZMod 3).val = 2 := by decide
    have hd00 : ((0 : ZMod 3) - 0).val = 0 := by decide
    have hd01 : ((0 : ZMod 3) - 1).val = 2 := by decide
    have hd02 : ((0 : ZMod 3) - 2).val = 1 := by decide
    have hd10 : ((1 : ZMod 3) - 0).val = 1 := by decide
    have hd11 : ((1 : ZMod 3) - 1).val = 0 := by decide
    have hd12 : ((1 : ZMod 3) - 2).val = 2 := by decide
    have hd20 : ((2 : ZMod 3) - 0).val = 2 := by decide
    have hd21 : ((2 : ZMod 3) - 1).val = 1 := by decide
    have hd22 : ((2 : ZMod 3) - 2).val = 0 := by decide
    rcases hcases x with rfl | rfl | rfl <;> rcases hcases y with rfl | rfl | rfl <;>
      simp only [hv0, hv1, hv2, hd00, hd01, hd02, hd10, hd11, hd12, hd20, hd21, hd22,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;>
      norm_num [hem1, hem2, he2, he0, he1]
  have hseq : ∀ r : ℕ, r < 9 → ∀ n : ℕ, n < 3 → ∀ i : ℕ, i < 27 →
      Audit.A2602s20.seqZ r n i = Audit.A2602.tableSeq r n i := by decide
  have hcorr_eq : ∀ r : ℕ, r < 9 → ∀ t : ℕ, t < 9 → ∀ τ : ℤ, τ.natAbs ≤ 8 →
      Audit.A2602.corrSet (fun n : Fin 3 => Audit.A2602.tableSeq r n.val)
        (fun n : Fin 3 => Audit.A2602.tableSeq t n.val) 27 τ =
        Audit.A2602s20.famCorr r t τ := by
    intro r hr t ht τ hτle
    have hτ8 : τ ≤ 8 := by omega
    have hτm8 : -8 ≤ τ := by omega
    unfold Audit.A2602.corrSet Audit.A2602s20.famCorr
    rw [Fin.sum_univ_eq_sum_range
      (fun j : ℕ => Audit.A2602.corr (fun i : ℕ => Audit.A2602.tableSeq r j i)
        (fun i : ℕ => Audit.A2602.tableSeq t j i) 27 τ) 3]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_range] at hn
    unfold Audit.A2602.corr Audit.A2602.corrPos Audit.A2602s20.accf
    split_ifs with h1 h2 h3 <;> try (exfalso <;> omega)
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hi27 : i < 27 := by omega
      have hiτ27 : i + τ.toNat < 27 := by omega
      simp only [← hseq r hr n hn i hi27, ← hseq t ht n hn (i + τ.toNat) hiτ27, hxi]
      exact hterm _ _
    · have hshift : (-τ).toNat = τ.natAbs := by
        rw [Audit.A2602.aux_toNat_eq_natAbs_of_nonneg (show (0 : ℤ) ≤ -τ by omega),
          Int.natAbs_neg]
      rw [hshift]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hi27 : i < 27 := by omega
      have hiτ27 : i + τ.natAbs < 27 := by omega
      simp only [← hseq r hr n hn (i + τ.natAbs) hiτ27, ← hseq t ht n hn i hi27, hxi]
      exact hterm _ _
  have habs : ∀ τ : ℤ, (τ.natAbs : ℤ) = |τ| := by
    intro τ
    by_cases hτ : 0 ≤ τ
    · have h1 : τ.toNat = τ.natAbs :=
        Audit.A2602.aux_toNat_eq_natAbs_of_nonneg hτ
      have h2 : (τ.toNat : ℤ) = τ := Int.toNat_of_nonneg hτ
      rw [← h1, h2, abs_of_nonneg hτ]
    · have hτneg : τ < 0 := by omega
      have h1 : (-τ).toNat = τ.natAbs := by
        rw [Audit.A2602.aux_toNat_eq_natAbs_of_nonneg (show (0 : ℤ) ≤ -τ by omega),
          Int.natAbs_neg]
      have h2 : ((-τ).toNat : ℤ) = -τ := Int.toNat_of_nonneg (by omega)
      rw [← h1, h2, abs_of_neg hτneg]
  constructor
  · intro h20
    unfold Audit.A2602.claim_20 Audit.A2602.IsZCCS at h20
    unfold Audit.A2602s20.claim_1
    intro r t hr ht τ
    refine ⟨?_, ?_, ?_⟩
    · intro hcase
      obtain ⟨rfl, rfl⟩ := hcase
      rw [← hcorr_eq r hr r hr 0 (by norm_num)]
      have h0 := h20.1 ⟨r, hr⟩
      norm_num at h0
      exact h0
    · intro hcase
      obtain ⟨rfl, hτ1, hτ8abs⟩ := hcase
      have habsτ : (τ.natAbs : ℤ) = |τ| := habs τ
      have hne : τ ≠ 0 := by omega
      have hlt : τ.natAbs < 9 := by omega
      have hle : τ.natAbs ≤ 8 := by omega
      rw [← hcorr_eq r hr r hr τ hle]
      exact h20.2.1 ⟨r, hr⟩ τ hne hlt
    · intro hcase
      obtain ⟨hrne, hτ8abs⟩ := hcase
      have habsτ : (τ.natAbs : ℤ) = |τ| := habs τ
      have hle : τ.natAbs ≤ 8 := by omega
      rw [← hcorr_eq r hr t ht τ hle]
      exact h20.2.2 ⟨r, hr⟩ ⟨t, ht⟩
        (by intro hfin; exact hrne (congrArg Fin.val hfin)) τ (by omega)
  · intro h1
    unfold Audit.A2602s20.claim_1 at h1
    unfold Audit.A2602.claim_20 Audit.A2602.IsZCCS
    refine ⟨?_, ?_, ?_⟩
    · intro i
      show Audit.A2602.corrSet (fun n : Fin 3 => Audit.A2602.tableSeq i.val n.val)
        (fun n : Fin 3 => Audit.A2602.tableSeq i.val n.val) 27 0 = ((3 * 27 : ℕ) : ℂ)
      rw [hcorr_eq i.val i.isLt i.val i.isLt 0 (by norm_num)]
      have hz := (h1 i.val i.val i.isLt i.isLt 0).1 ⟨rfl, rfl⟩
      rw [hz]
      norm_num
    · intro i τ hτne hτlt
      show Audit.A2602.corrSet (fun n : Fin 3 => Audit.A2602.tableSeq i.val n.val)
        (fun n : Fin 3 => Audit.A2602.tableSeq i.val n.val) 27 τ = 0
      have habsτ : (τ.natAbs : ℤ) = |τ| := habs τ
      have hpos : 0 < τ.natAbs := Int.natAbs_pos.mpr hτne
      have hle : τ.natAbs ≤ 8 := by omega
      rw [hcorr_eq i.val i.isLt i.val i.isLt τ hle]
      exact (h1 i.val i.val i.isLt i.isLt τ).2.1 ⟨rfl, by omega, by omega⟩
    · intro i j hij τ hτlt
      have hijv : i.val ≠ j.val := by
        intro hv
        exact hij (Fin.ext hv)
      show Audit.A2602.corrSet (fun n : Fin 3 => Audit.A2602.tableSeq i.val n.val)
        (fun n : Fin 3 => Audit.A2602.tableSeq j.val n.val) 27 τ = 0
      have habsτ : (τ.natAbs : ℤ) = |τ| := habs τ
      have hle : τ.natAbs ≤ 8 := by omega
      rw [hcorr_eq i.val i.isLt j.val j.isLt τ hle]
      exact (h1 i.val j.val i.isLt j.isLt τ).2.2 ⟨hijv, by omega⟩

end Sub.S2602s20
