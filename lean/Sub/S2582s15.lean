import Mathlib
import Audit.A2582
import Audit.A2582s15

set_option autoImplicit false

namespace Sub.S2582s15

theorem sol_xi_ne_zero {q : ℕ} : Audit.A2582s15.xi q ≠ 0 := by
  unfold Audit.A2582s15.xi
  exact Complex.exp_ne_zero _

theorem sol_xi_pow {q : ℕ} (hq : q ≠ 0) : (Audit.A2582s15.xi q) ^ q = 1 := by
  have h := Audit.A2582.aux_xi_pow hq
  exact h

theorem sol_pow_eq {q : ℕ} (hq : q ≠ 0) (x y : ZMod q) :
    (Audit.A2582s15.xi q) ^ (x - y).val =
      (Audit.A2582s15.xi q) ^ (((x.val : ℤ) - (y.val : ℤ))) := by
  haveI : NeZero q := ⟨hq⟩
  have hxlt : x.val < q := ZMod.val_lt x
  have hylt : y.val < q := ZMod.val_lt y
  have hz : Audit.A2582s15.xi q ≠ 0 := sol_xi_ne_zero
  by_cases hyx : y.val ≤ x.val
  · have hrval : (x - y).val = x.val - y.val := by
      have hcast : (((x.val - y.val : ℕ) : ZMod q)) = x - y := by
        rw [Nat.cast_sub hyx]
        simp
      have hlt : x.val - y.val < q := lt_of_le_of_lt (Nat.sub_le _ _) hxlt
      have hval := congrArg (fun z : ZMod q => z.val) hcast
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval
      exact hval.symm
    have hint : (((x.val - y.val : ℕ) : ℤ)) = ((x.val : ℤ) - (y.val : ℤ)) := by
      rw [Nat.cast_sub hyx]
    rw [hrval, ← zpow_natCast, hint]
  · push_neg at hyx
    have hrval : (x - y).val = x.val + q - y.val := by
      have hcast : (((x.val + q - y.val : ℕ) : ZMod q)) = x - y := by
        have hle : y.val ≤ x.val + q := by omega
        rw [Nat.cast_sub hle]
        simp
      have hlt : x.val + q - y.val < q := by omega
      have hval := congrArg (fun z : ZMod q => z.val) hcast
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval
      exact hval.symm
    have hle : y.val ≤ x.val + q := by omega
    have hint : (((x.val + q - y.val : ℕ) : ℤ)) =
        (((x.val : ℤ) - (y.val : ℤ)) + (q : ℤ)) := by
      rw [Nat.cast_sub hle]
      push_cast
      ring
    have hqpow : (Audit.A2582s15.xi q) ^ ((q : ℤ)) = 1 := by
      rw [zpow_natCast]
      exact sol_xi_pow hq
    rw [hrval, ← zpow_natCast, hint, zpow_add₀ hz, hqpow, mul_one]

theorem sol_seqCorr {q : ℕ} [NeZero q] (a b : ℕ → ZMod q) (L : ℕ) (τ : ℤ) :
    Audit.A2582s15.seqCorr q L a b τ = Audit.A2582.corr a b L τ := by
  have hq : q ≠ 0 := NeZero.ne q
  by_cases hτ : 0 ≤ τ
  · unfold Audit.A2582s15.seqCorr Audit.A2582.corr Audit.A2582.corrPos
    rw [if_pos hτ, if_pos hτ]
    apply Finset.sum_congr rfl
    intro i _
    exact (sol_pow_eq hq (a i) (b (i + τ.toNat))).symm
  · unfold Audit.A2582s15.seqCorr Audit.A2582.corr
    rw [if_neg hτ, if_neg hτ]
    have hrange : ((L : ℤ) + τ).toNat = L - (-τ).toNat := by
      have hs : (((-τ).toNat : ℤ)) = -τ := Int.toNat_of_nonneg (by omega)
      by_cases hle : (-τ).toNat ≤ L
      · have hcast : (((L - (-τ).toNat : ℕ) : ℤ)) = (L : ℤ) + τ := by
          rw [Nat.cast_sub hle, hs]
          ring
        rw [← hcast]
        simp
      · have hle2 : L ≤ (-τ).toNat := by omega
        rw [Int.toNat_of_nonpos (by omega), Nat.sub_eq_zero_of_le hle2]
    rw [hrange]
    apply Finset.sum_congr rfl
    intro i _
    exact (sol_pow_eq hq (a (i + (-τ).toNat)) (b i)).symm

theorem sol_matCorr {q N L : ℕ} [NeZero q] (X Y : ℕ → ℕ → ZMod q) (τ : ℤ) :
    Audit.A2582s15.matCorr q L N X Y τ =
      Audit.A2582.corrSet (fun n : Fin N => X n.val) (fun n : Fin N => Y n.val) L τ := by
  unfold Audit.A2582s15.matCorr Audit.A2582.corrSet
  rw [Fin.sum_univ_eq_sum_range (fun n => Audit.A2582.corr (X n) (Y n) L τ) N]
  apply Finset.sum_congr rfl
  intro n _
  exact sol_seqCorr (X n) (Y n) L τ

theorem sol_isCCC {q M L : ℕ} [NeZero q] {S : ℕ → ℕ → ℕ → ZMod q}
    (h : Audit.A2582s15.IsCCC q L M S) :
    Audit.A2582.IsCCC (fun a b : Fin M => S a.val b.val) L := by
  unfold Audit.A2582s15.IsCCC at h
  obtain ⟨h0, hcss, hcross⟩ := h
  unfold Audit.A2582.IsCCC Audit.A2582.IsMOCSS Audit.A2582.IsZCCS
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have h1 := h0 i.val i.isLt
    rw [sol_matCorr] at h1
    have hcast : (((M * L : ℕ)) : ℂ) = (M : ℂ) * (L : ℂ) := by
      push_cast
      ring
    rw [hcast]
    exact h1
  · intro i τ hτ _
    have h1 := hcss i.val i.isLt τ hτ
    rw [sol_matCorr] at h1
    exact h1
  · intro i j hij τ _
    have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
    have h1 := hcross i.val j.val i.isLt j.isLt hne τ
    rw [sol_matCorr] at h1
    exact h1

theorem sol_claim15_to_claim1 (h : Audit.A2582.claim_15) :
    Audit.A2582s15.claim_1 := by
  intro q M L inst hM S hccc extra m1 m2 hm1 hm2 hmne τ hτeven
  have hneFin : (⟨m1, hm1⟩ : Fin M) ≠ ⟨m2, hm2⟩ := by
    intro hv
    apply hmne
    exact congrArg Fin.val hv
  have hA := h q M L hM S (sol_isCCC hccc) ⟨m1, hm1⟩ ⟨m2, hm2⟩ hneFin τ hτeven
  rw [sol_matCorr]
  exact hA

theorem solution : Audit.A2582.claim_15 ↔ Audit.A2582s15.claim_1 := by
  constructor
  · intro h
    exact sol_claim15_to_claim1 h
  · intro _
    exact Audit.A2582.prove_claim_15

end Sub.S2582s15
