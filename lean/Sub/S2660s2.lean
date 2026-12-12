import Mathlib
import Audit.A2660
import Audit.A2660s2

set_option autoImplicit false

namespace Sub.S2660s2

open Filter

lemma aux_weak {n : ℕ} (H : Finset (Finset (Fin n))) (y : Fin n → ℝ)
    (hy0 : ∀ v, 0 ≤ y v) (hy1 : ∀ e ∈ H, 1 ≤ ∑ v ∈ e, y v) :
    Audit.A2660.nuStar H ≤ ∑ v : Fin n, y v := by
  unfold Audit.A2660.nuStar
  refine csSup_le ?_ ?_
  · exact ⟨0, fun _ => 0, ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ => by simp⟩, by simp⟩
  · rintro t ⟨w, hw, rfl⟩
    have h1 : ∑ e ∈ H, w e ≤ ∑ e ∈ H, w e * ∑ v ∈ e, y v := by
      refine Finset.sum_le_sum (fun e he => ?_)
      have hwe := (hw.1 e he).1
      have hye := hy1 e he
      nlinarith
    have h2 : ∑ e ∈ H, w e * ∑ v ∈ e, y v =
        ∑ v : Fin n, y v * ∑ e ∈ H.filter (fun e => v ∈ e), w e := by
      simp_rw [Finset.mul_sum]
      have hl : ∀ e ∈ H, ∑ v ∈ e, w e * y v = ∑ v : Fin n, if v ∈ e then w e * y v else 0 := by
        intro e _
        rw [← Finset.sum_filter]
        congr 1
        ext v
        simp
      rw [Finset.sum_congr rfl hl, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases hv : v ∈ e <;> simp [hv, mul_comm]
    have h3 : ∑ v : Fin n, y v * ∑ e ∈ H.filter (fun e => v ∈ e), w e ≤ ∑ v : Fin n, y v := by
      refine Finset.sum_le_sum (fun v _ => ?_)
      have hyv := hy0 v
      have hwv := hw.2 v
      nlinarith
    linarith

lemma aux_paperDelta_zero {n : ℕ} (H : Finset (Finset (Fin n))) :
    Audit.A2660s2.paperDelta 0 H = H.card := by
  have hfil : H.filter (fun e => (∅ : Finset (Fin n)) ⊆ e) = H :=
    Finset.filter_true_of_mem (fun e _ => Finset.empty_subset e)
  simp [Audit.A2660s2.paperDelta, Finset.powersetCard_zero, hfil]

lemma aux_paperNuStar_eq {n : ℕ} (H : Finset (Finset (Fin n))) :
    Audit.A2660s2.paperNuStar H = Audit.A2660.nuStar H := by
  unfold Audit.A2660s2.paperNuStar Audit.A2660.nuStar Audit.A2660.isFracMatching
  congr 1
  ext t
  constructor
  · rintro ⟨w, h1, h2, h3⟩
    exact ⟨w, ⟨h1, h2⟩, h3⟩
  · rintro ⟨w, ⟨h1, h2⟩, h3⟩
    exact ⟨w, h1, h2, h3⟩

lemma aux_lower {n : ℕ} (hn : 5 ≤ n) :
    Nat.choose (n - 1) 4 + 1 ≤ Audit.A2660s2.paperF 0 4 (n := n) := by
  have hne : {m : ℕ | ∀ H : Finset (Finset (Fin n)), Audit.A2660s2.paperKGraph 4 H → m ≤ Audit.A2660s2.paperDelta 0 H → (n : ℝ) / ((4 : ℕ) : ℝ) ≤ Audit.A2660s2.paperNuStar H}.Nonempty := by
    refine ⟨Nat.choose n 4 + 1, ?_⟩
    intro H hH hm
    exfalso
    have hsub : H ⊆ (Finset.univ : Finset (Fin n)).powersetCard 4 := by
      intro e he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hH e he⟩
    have hcard : H.card ≤ Nat.choose n 4 := by
      calc H.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard 4).card := Finset.card_le_card hsub
        _ = Nat.choose n 4 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [aux_paperDelta_zero] at hm
    omega
  have hmem : Audit.A2660s2.paperF 0 4 (n := n) ∈ {m : ℕ | ∀ H : Finset (Finset (Fin n)), Audit.A2660s2.paperKGraph 4 H → m ≤ Audit.A2660s2.paperDelta 0 H → (n : ℝ) / ((4 : ℕ) : ℝ) ≤ Audit.A2660s2.paperNuStar H} := Nat.sInf_mem hne
  let v0 : Fin n := ⟨0, by omega⟩
  let H0 : Finset (Finset (Fin n)) := (Finset.univ.erase v0).powersetCard 4
  have hH0 : Audit.A2660s2.paperKGraph 4 H0 := by
    intro e he
    exact (Finset.mem_powersetCard.mp he).2
  let y4 : Fin n → ℝ := fun v => if v = v0 then 0 else (1 : ℝ) / 4
  have hy4_0 : ∀ v, 0 ≤ y4 v := fun v => by simp only [y4]; split_ifs <;> norm_num
  have hy4_cov : ∀ e ∈ H0, 1 ≤ ∑ v ∈ e, y4 v := by
    intro e he
    have hsub : e ⊆ Finset.univ.erase v0 := (Finset.mem_powersetCard.mp he).1
    have hcard : e.card = 4 := (Finset.mem_powersetCard.mp he).2
    have hsum : ∑ v ∈ e, y4 v = (e.card : ℝ) * ((1 : ℝ) / 4) := by
      calc ∑ v ∈ e, y4 v = ∑ _v ∈ e, ((1 : ℝ) / 4) := by
            refine Finset.sum_congr rfl (fun v hv => ?_)
            have hne' : v ≠ v0 := (Finset.mem_erase.mp (hsub hv)).1
            simp [y4, hne']
        _ = (e.card : ℝ) * ((1 : ℝ) / 4) := by simp
    rw [hsum, hcard]
    norm_num
  have hy4_sum : ∑ v : Fin n, y4 v = ((n - 1 : ℕ) : ℝ) / 4 := by
    have h1 : ∑ v : Fin n, y4 v = ∑ v ∈ Finset.univ.erase v0, ((1 : ℝ) / 4) := by
      rw [← Finset.add_sum_erase _ y4 (Finset.mem_univ v0)]
      simp only [y4, ite_true, zero_add]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      simp [(Finset.mem_erase.mp hv).1]
    rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v0),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hnu : Audit.A2660.nuStar H0 < (n : ℝ) / 4 := by
    have hle := aux_weak H0 y4 hy4_0 hy4_cov
    rw [hy4_sum, Nat.cast_sub (by omega)] at hle
    linarith
  have hcardH0 : H0.card = Nat.choose (n - 1) 4 := by
    simp only [H0, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
  by_contra hlt
  push_neg at hlt
  have hle_delta : Audit.A2660s2.paperF 0 4 (n := n) ≤ Audit.A2660s2.paperDelta 0 H0 := by
    rw [aux_paperDelta_zero, hcardH0]
    omega
  have hle_nu := hmem H0 hH0 hle_delta
  rw [aux_paperNuStar_eq] at hle_nu
  simp only [Nat.cast_ofNat] at hle_nu
  linarith

lemma aux_ratio {n : ℕ} (hn : 20 ≤ n) :
    (11 / 10 : ℝ) ≤ (Audit.A2660s2.paperF 0 4 (n := n) : ℝ) /
      ((175 / 256 : ℝ) * (Nat.choose n 4 : ℝ)) := by
  have h1 : (Nat.choose (n - 1) 4 : ℝ) ≤ (Audit.A2660s2.paperF 0 4 (n := n) : ℝ) := by
    have hnatle := aux_lower (n := n) (by omega)
    exact_mod_cast (show Nat.choose (n - 1) 4 ≤ Audit.A2660s2.paperF 0 4 (n := n) by omega)
  have hch_pos : (0 : ℝ) < (Nat.choose n 4 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 4 ≤ n)
  have hch_rel : (n : ℝ) * (Nat.choose (n - 1) 4 : ℝ) =
      ((n - 4 : ℕ) : ℝ) * (Nat.choose n 4 : ℝ) := by
    have hnat : n * Nat.choose (n - 1) 4 = (n - 4) * Nat.choose n 4 := by
      have hfac1 : Nat.choose (n - 1) 4 * Nat.factorial 4 * (n - 5).factorial = (n - 1).factorial := by
        have hcc1 := Nat.choose_mul_factorial_mul_factorial (by omega : 4 ≤ n - 1)
        have hsub1 : n - 1 - 4 = n - 5 := by omega
        rwa [hsub1] at hcc1
      have hfac2 : Nat.choose n 4 * Nat.factorial 4 * (n - 4).factorial = n.factorial :=
        Nat.choose_mul_factorial_mul_factorial (by omega : 4 ≤ n)
      have hfn : n * (n - 1).factorial = n.factorial :=
        Nat.mul_factorial_pred (show n ≠ 0 by omega)
      have hfn4 : (n - 4) * (n - 5).factorial = (n - 4).factorial := by
        have hcc4 := Nat.mul_factorial_pred (show n - 4 ≠ 0 by omega)
        have hsub4 : n - 4 - 1 = n - 5 := by omega
        rwa [hsub4] at hcc4
      have hpos : 0 < Nat.factorial 4 * (n - 5).factorial := by positivity
      have heq : (n * Nat.choose (n - 1) 4) * (Nat.factorial 4 * (n - 5).factorial) =
          ((n - 4) * Nat.choose n 4) * (Nat.factorial 4 * (n - 5).factorial) := by
        calc (n * Nat.choose (n - 1) 4) * (Nat.factorial 4 * (n - 5).factorial)
            = n * (Nat.choose (n - 1) 4 * Nat.factorial 4 * (n - 5).factorial) := by ring
          _ = n * (n - 1).factorial := by rw [hfac1]
          _ = n.factorial := hfn
          _ = Nat.choose n 4 * Nat.factorial 4 * (n - 4).factorial := hfac2.symm
          _ = Nat.choose n 4 * Nat.factorial 4 * ((n - 4) * (n - 5).factorial) := by rw [← hfn4]
          _ = ((n - 4) * Nat.choose n 4) * (Nat.factorial 4 * (n - 5).factorial) := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos heq
    exact_mod_cast hnat
  have hden_pos : (0 : ℝ) < (175 / 256 : ℝ) * (Nat.choose n 4 : ℝ) := by positivity
  rw [le_div_iff₀ hden_pos]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrat : ((n - 4 : ℕ) : ℝ) / (n : ℝ) * (Nat.choose n 4 : ℝ) =
      (Nat.choose (n - 1) 4 : ℝ) := by
    field_simp
    linarith [hch_rel]
  have h20 : (4 : ℝ) / 5 ≤ ((n - 4 : ℕ) : ℝ) / (n : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hn_pos, Nat.cast_sub (by omega), Nat.cast_ofNat]
    have h20n : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h3 : (4 : ℝ) / 5 * (Nat.choose n 4 : ℝ) ≤ (Nat.choose (n - 1) 4 : ℝ) := by
    rw [← hrat]
    exact mul_le_mul_of_nonneg_right h20 hch_pos.le
  nlinarith

lemma aux_denom (n : ℕ) :
    (1 - ((((4 : ℕ) : ℝ) - 1) / ((4 : ℕ) : ℝ)) ^ (4 - 0)) *
      (((Nat.choose (n - 0) (4 - 0)) : ℕ) : ℝ) =
      (175 / 256 : ℝ) * (Nat.choose n 4 : ℝ) := by
  simp only [Nat.sub_zero, Nat.cast_ofNat]
  ring

theorem solution : Audit.A2660.claim_2 ↔ Audit.A2660s2.claim_1 := by
  constructor
  · intro h2
    exact absurd h2 Audit.A2660.refute_claim_2
  · intro h1
    exfalso
    have hs := h1 4 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hbound := Asymptotics.IsLittleO.bound hs (show (0 : ℝ) < 1 / 20 by norm_num)
    rw [Filter.eventually_inf_principal] at hbound
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbound
    obtain ⟨n0, hn0N, hn020, hn0dvd⟩ :
        ∃ n0 : ℕ, N ≤ n0 ∧ 20 ≤ n0 ∧ 4 ∣ n0 :=
      ⟨4 * (max N 20 + 1), by omega, by omega, ⟨max N 20 + 1, rfl⟩⟩
    have hle := hN n0 hn0N hn0dvd
    simp only [Pi.sub_apply] at hle
    rw [aux_denom] at hle
    have hch_pos : (0 : ℝ) < (Nat.choose n0 4 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 4 ≤ n0)
    have hDpos : (0 : ℝ) < (175 / 256 : ℝ) * (Nat.choose n0 4 : ℝ) :=
      mul_pos (by norm_num) hch_pos
    simp only [Real.norm_eq_abs, abs_of_pos hDpos] at hle
    have hF_le : (Audit.A2660s2.paperF 0 4 (n := n0) : ℝ) ≤
        (21 / 20 : ℝ) * ((175 / 256 : ℝ) * (Nat.choose n0 4 : ℝ)) := by
      have h2 := (abs_le.mp hle).2
      linarith
    have hge := aux_ratio (n := n0) hn020
    have hF_ge : (11 / 10 : ℝ) * ((175 / 256 : ℝ) * (Nat.choose n0 4 : ℝ)) ≤
        (Audit.A2660s2.paperF 0 4 (n := n0) : ℝ) :=
      (le_div_iff₀ hDpos).mp hge
    linarith

end Sub.S2660s2
