import Mathlib
import Audit.A2582
import Audit.A2582s20

set_option autoImplicit false

namespace Sub.S2582s20

theorem solution : Audit.A2582.claim_20 ↔ Audit.A2582s20.claim_1 := by
  have hseq : ∀ p : ℕ, p < 9 → ∀ n : ℕ, n < 3 → ∀ i : ℕ, i < 27 →
      Audit.A2582s20.sseq p n i = Audit.A2582.tableSeq p n i := by decide
  have hxi : Audit.A2582.xi 3 = Audit.A2582s20.xi3 := by
    unfold Audit.A2582.xi Audit.A2582s20.xi3
    congr 1
    push_cast
    ring
  have hzpow3 : Audit.A2582s20.xi3 ^ 3 = 1 := by
    rw [← hxi]
    exact Audit.A2582.aux_xi_pow (by norm_num)
  have hzne : Audit.A2582s20.xi3 ≠ 0 := by
    intro hz
    rw [hz] at hzpow3
    norm_num at hzpow3
  have hmul21 : Audit.A2582s20.xi3 ^ 2 * Audit.A2582s20.xi3 = 1 := by
    calc Audit.A2582s20.xi3 ^ 2 * Audit.A2582s20.xi3 = Audit.A2582s20.xi3 ^ 3 := by ring
      _ = 1 := hzpow3
  have hneg1 : Audit.A2582s20.xi3 ^ (-1 : ℤ) = Audit.A2582s20.xi3 ^ 2 := by
    rw [zpow_neg_one]
    exact (eq_inv_of_mul_eq_one_left hmul21).symm
  have hneg2 : Audit.A2582s20.xi3 ^ (-2 : ℤ) = Audit.A2582s20.xi3 ^ 1 := by
    have h1 : (-2 : ℤ) = (-1 : ℤ) + (-1 : ℤ) := by norm_num
    rw [h1, zpow_add₀ hzne, hneg1]
    have h2 : Audit.A2582s20.xi3 ^ 2 * Audit.A2582s20.xi3 ^ 2 =
        Audit.A2582s20.xi3 ^ 3 * Audit.A2582s20.xi3 := by ring
    rw [h2, hzpow3, one_mul, pow_one]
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
  have hcases : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have habs : ∀ τ : ℤ, (τ.natAbs : ℤ) = |τ| := by
    intro τ
    by_cases h : 0 ≤ τ
    · rw [Int.natAbs_of_nonneg h, abs_of_nonneg h]
    · have hlt : τ < 0 := by omega
      rw [Int.ofNat_natAbs_of_nonpos (le_of_lt hlt), abs_of_neg hlt]
  have hterm : ∀ a b : ZMod 3,
      Audit.A2582s20.xi3 ^ (((a.val : ℤ) - (b.val : ℤ))) =
        Audit.A2582s20.xi3 ^ ((a - b).val) := by
    intro a b
    rcases hcases a with rfl | rfl | rfl <;> rcases hcases b with rfl | rfl | rfl <;>
      simp only [hv0, hv1, hv2, hd00, hd01, hd02, hd10, hd11, hd12, hd20, hd21, hd22,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;>
      simp [hneg1, hneg2]
  have hpoint : ∀ (u w : Fin 9) (n : ℕ) (τ : ℤ), n < 3 → τ.natAbs < 9 →
      Audit.A2582s20.Rseq (Audit.A2582s20.sseq u.val n) (Audit.A2582s20.sseq w.val n) τ =
        Audit.A2582.corr (Audit.A2582.tableSeq u.val n) (Audit.A2582.tableSeq w.val n) 27 τ := by
    intro u w n τ hn hτlt
    have hu9 : u.val < 9 := u.isLt
    have hw9 : w.val < 9 := w.isLt
    have hτint : (τ.natAbs : ℤ) < 9 := by exact_mod_cast hτlt
    by_cases hτ0 : 0 ≤ τ
    · have eτ : (τ.natAbs : ℤ) = τ := Int.natAbs_of_nonneg hτ0
      have hτle : τ ≤ 26 := by omega
      have hc1 : 0 ≤ τ ∧ τ ≤ 26 := ⟨hτ0, hτle⟩
      unfold Audit.A2582s20.Rseq Audit.A2582.corr Audit.A2582.corrPos
      rw [if_pos hc1, if_pos hτ0]
      refine Finset.sum_congr rfl ?_
      intro i hi
      simp only [Finset.mem_range] at hi
      have hi27 : i < 27 := by omega
      have hiτ27 : i + τ.toNat < 27 := by omega
      rw [hseq u.val hu9 n hn i hi27, hseq w.val hw9 n hn (i + τ.toNat) hiτ27, hxi]
      exact hterm _ _
    · have hτneg : τ < 0 := by omega
      have eτ : (τ.natAbs : ℤ) = -τ := Int.ofNat_natAbs_of_nonpos (le_of_lt hτneg)
      have hτge : -26 ≤ τ := by omega
      have hτle1 : τ ≤ -1 := by omega
      have hc1 : ¬ (0 ≤ τ ∧ τ ≤ 26) := by omega
      have hc2 : -26 ≤ τ ∧ τ ≤ -1 := ⟨hτge, hτle1⟩
      unfold Audit.A2582s20.Rseq Audit.A2582.corr Audit.A2582.corrPos
      rw [if_neg hc1, if_pos hc2, if_neg hτ0]
      refine Finset.sum_congr rfl ?_
      intro i hi
      simp only [Finset.mem_range] at hi
      have hi27 : i < 27 := by omega
      have hishift : i + (-τ).toNat < 27 := by omega
      rw [hseq u.val hu9 n hn (i + (-τ).toNat) hishift, hseq w.val hw9 n hn i hi27, hxi]
      exact hterm _ _
  have hcorr_eq : ∀ (u w : Fin 9) (τ : ℤ), τ.natAbs < 9 →
      Audit.A2582s20.Rset u.val w.val τ =
        Audit.A2582.corrSet (fun n : Fin 3 => Audit.A2582.tableSeq u.val n.val)
          (fun n : Fin 3 => Audit.A2582.tableSeq w.val n.val) 27 τ := by
    intro u w τ hτlt
    unfold Audit.A2582s20.Rset Audit.A2582.corrSet
    rw [Fin.sum_univ_eq_sum_range
      (fun j : ℕ => Audit.A2582.corr (Audit.A2582.tableSeq u.val j) (Audit.A2582.tableSeq w.val j) 27 τ) 3]
    refine Finset.sum_congr rfl ?_
    intro n hn
    simp only [Finset.mem_range] at hn
    exact hpoint u w n τ hn hτlt
  constructor
  · intro hleft
    have hZ : Audit.A2582.IsZCCS (fun s : Fin 9 => fun n : Fin 3 => Audit.A2582.tableSeq s.val n.val) 27 9 := hleft
    obtain ⟨h0, h1, h2⟩ := hZ
    unfold Audit.A2582s20.claim_1
    intro u w τ
    refine ⟨?_, ?_, ?_⟩
    · intro hcase
      obtain ⟨huw, hτ0⟩ := hcase
      subst huw
      subst hτ0
      rw [hcorr_eq u u 0 (by norm_num), h0 u]
      norm_num
    · intro hcase
      obtain ⟨huw, hge, hle⟩ := hcase
      subst huw
      have hτne : τ ≠ 0 := by
        intro hz
        rw [hz] at hge
        norm_num at hge
      have hτlt : τ.natAbs < 9 := by
        have hle2 : (τ.natAbs : ℤ) ≤ 8 := by rw [habs τ]; exact hle
        omega
      rw [hcorr_eq u u τ hτlt]
      exact h1 u τ hτne hτlt
    · intro hcase
      obtain ⟨huw, hge, hle⟩ := hcase
      have hτlt : τ.natAbs < 9 := by
        have hle2 : (τ.natAbs : ℤ) ≤ 8 := by rw [habs τ]; exact hle
        omega
      rw [hcorr_eq u w τ hτlt]
      exact h2 u w huw τ hτlt
  · intro _
    exact Audit.A2582.prove_claim_20

end Sub.S2582s20
