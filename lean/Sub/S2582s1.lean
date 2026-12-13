import Mathlib
import Audit.A2582
import Audit.A2582s1

set_option autoImplicit false

namespace Sub.S2582s1

theorem aux_term_eq_2582 {q : ℕ} (hq : 0 < q) {x y : ℤ}
    (hx0 : 0 ≤ x) (hxq : x < (q : ℤ)) (hy0 : 0 ≤ y) (hyq : y < (q : ℤ)) :
    (Audit.A2582.xi q) ^ (((x : ZMod q) - (y : ZMod q)).val)
      = (Audit.A2582s1.xiQ q) ^ (x - y) := by
  have hqpow : (Audit.A2582.xi q) ^ q = 1 := Audit.A2582.aux_xi_pow (by omega)
  have hxi : Audit.A2582s1.xiQ q = Audit.A2582.xi q := rfl
  obtain ⟨a, hax, ha_lt⟩ : ∃ a : ℕ, x = (a : ℤ) ∧ a < q := by
    refine ⟨x.toNat, ?_, ?_⟩
    · exact (Int.toNat_of_nonneg hx0).symm
    · have h1 : ((x.toNat : ℤ)) < (q : ℤ) := by
        rw [Int.toNat_of_nonneg hx0]
        exact hxq
      exact_mod_cast h1
  obtain ⟨b, hby, hb_lt⟩ : ∃ b : ℕ, y = (b : ℤ) ∧ b < q := by
    refine ⟨y.toNat, ?_, ?_⟩
    · exact (Int.toNat_of_nonneg hy0).symm
    · have h1 : ((y.toNat : ℤ)) < (q : ℤ) := by
        rw [Int.toNat_of_nonneg hy0]
        exact hyq
      exact_mod_cast h1
  subst hax
  subst hby
  rw [hxi]
  simp only [Int.cast_natCast]
  by_cases hba : b ≤ a
  · obtain ⟨c, hc⟩ : ∃ c : ℕ, a = b + c := ⟨a - b, by omega⟩
    subst hc
    have hc_lt : c < q := by omega
    have helem : (((b + c : ℕ) : ZMod q)) - (b : ZMod q) = (c : ZMod q) := by
      rw [Nat.cast_add]
      ring
    have hv : ((c : ZMod q)).val = c := ZMod.val_natCast_of_lt hc_lt
    have hexp : (((b + c : ℕ) : ℤ)) - ((b : ℕ) : ℤ) = ((c : ℕ) : ℤ) := by
      rw [Nat.cast_add]
      ring
    rw [helem, hv, hexp, zpow_natCast]
  · have hab : a < b := by omega
    obtain ⟨c, hc⟩ : ∃ c : ℕ, b = a + c := ⟨b - a, by omega⟩
    subst hc
    have hc_pos : 0 < c := by omega
    have hc_le : c ≤ q := by omega
    have hnegcast : (((q - c : ℕ)) : ZMod q) = -((c : ℕ) : ZMod q) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, Nat.sub_add_cancel hc_le, ZMod.natCast_self]
    have helem : (a : ZMod q) - (((a + c : ℕ)) : ZMod q) = (((q - c : ℕ)) : ZMod q) := by
      rw [hnegcast, Nat.cast_add]
      ring
    have hv : (((q - c : ℕ) : ZMod q)).val = q - c := ZMod.val_natCast_of_lt (by omega)
    have hexp : ((a : ℤ)) - (((a + c : ℕ)) : ℤ) = -((c : ℕ) : ℤ) := by
      rw [Nat.cast_add]
      ring
    rw [helem, hv, hexp, zpow_neg, zpow_natCast]
    have hmul : (Audit.A2582.xi q) ^ (q - c) * (Audit.A2582.xi q) ^ c = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hc_le]
      exact hqpow
    exact eq_inv_of_mul_eq_one_left hmul

theorem aux_corr_eq_r {q L : ℕ} (hq : 0 < q) (a b : ℕ → ℤ) (tau : ℤ)
    (ha : ∀ i, i < L → 0 ≤ a i ∧ a i < (q : ℤ))
    (hb : ∀ i, i < L → 0 ≤ b i ∧ b i < (q : ℤ)) :
    Audit.A2582.corr (fun i => (a i : ZMod q)) (fun i => (b i : ZMod q)) L tau
      = Audit.A2582s1.Rcorr q L a b tau := by
  unfold Audit.A2582.corr Audit.A2582s1.Rcorr
  by_cases hpos : 0 ≤ tau ∧ tau ≤ (L : ℤ) - 1
  · rw [if_pos hpos, if_pos hpos.1]
    unfold Audit.A2582.corrPos
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hiL : i < L := by omega
    have hiL2 : i + tau.toNat < L := by omega
    exact aux_term_eq_2582 hq (ha i hiL).1 (ha i hiL).2
      (hb (i + tau.toNat) hiL2).1 (hb (i + tau.toNat) hiL2).2
  · by_cases hneg : 1 - (L : ℤ) ≤ tau ∧ tau ≤ -1
    · rw [if_neg hpos, if_pos hneg]
      have htau_neg : ¬ (0 ≤ tau) := by omega
      rw [if_neg htau_neg]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hiL : i < L := by omega
      have hiL2 : i + (-tau).toNat < L := by omega
      exact aux_term_eq_2582 hq (ha (i + (-tau).toNat) hiL2).1
        (ha (i + (-tau).toNat) hiL2).2 (hb i hiL).1 (hb i hiL).2
    · rw [if_neg hpos, if_neg hneg]
      by_cases htau : 0 ≤ tau
      · rw [if_pos htau]
        have hle : L ≤ tau.toNat := by
          have hnot : ¬ tau ≤ (L : ℤ) - 1 := by
            intro hle2
            exact hpos ⟨htau, hle2⟩
          have hcast : ((tau.toNat : ℤ)) = tau := Int.toNat_of_nonneg htau
          omega
        unfold Audit.A2582.corrPos
        rw [Nat.sub_eq_zero_of_le hle]
        simp
      · rw [if_neg htau]
        have hle : L ≤ (-tau).toNat := by
          have hnot : ¬ (1 - (L : ℤ) ≤ tau) := by
            intro hle2
            exact hneg ⟨hle2, by omega⟩
          have hcast : (((-tau).toNat : ℤ)) = -tau :=
            Int.toNat_of_nonneg (by omega)
          omega
        rw [Nat.sub_eq_zero_of_le hle]
        simp

theorem aux_second_claim_2582 : Audit.A2582s1.claim_1 := by
  intro q L a b tau ha hb
  by_cases hq0 : q = 0
  · subst hq0
    by_cases hL0 : L = 0
    · subst hL0
      unfold Audit.A2582s1.Rcorr
      have c1 : ¬ ((0 ≤ -tau) ∧ (-tau ≤ (((0 : ℕ) : ℤ) - 1))) := by omega
      have c2 : ¬ (((1 : ℤ) - (((0 : ℕ) : ℤ)) ≤ -tau) ∧ (-tau ≤ -1)) := by omega
      have c3 : ¬ ((0 ≤ tau) ∧ (tau ≤ (((0 : ℕ) : ℤ) - 1))) := by omega
      have c4 : ¬ (((1 : ℤ) - (((0 : ℕ) : ℤ)) ≤ tau) ∧ (tau ≤ -1)) := by omega
      rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4]
      simp
    · exfalso
      have hposL : 0 < L := Nat.pos_of_ne_zero hL0
      have h1 := (ha 0 hposL).1
      have h2 := (ha 0 hposL).2
      omega
  · have hq : 0 < q := Nat.pos_of_ne_zero hq0
    have hmain := Audit.A2582.prove_claim_1 q L (fun i => (a i : ZMod q))
      (fun i => (b i : ZMod q)) tau
    rw [← aux_corr_eq_r hq b a (-tau) hb ha, ← aux_corr_eq_r hq a b tau ha hb]
    exact hmain

theorem solution : Audit.A2582.claim_1 ↔ Audit.A2582s1.claim_1 := by
  constructor
  · intro _
    exact aux_second_claim_2582
  · intro _
    exact Audit.A2582.prove_claim_1

end Sub.S2582s1
