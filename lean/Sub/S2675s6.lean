import Mathlib
import Audit.A2675
import Audit.A2675s6

set_option autoImplicit false

namespace Sub.S2675s6

theorem solution : Audit.A2675.claim_6 ↔ Audit.A2675s6.claim_1 := by
  constructor
  · intro h6
    intro N K Ns M0 M1 hKpos hM1pos h100 hNsM0le hM0eq hM1real
    have hM0pos_nat : 0 < M0 := by
      rw [hM0eq]
      exact Nat.mul_pos hKpos hM1pos
    have hN1 : 1 ≤ N := by omega
    have hK1 : 1 ≤ K := hKpos
    have h100R : 100 * (M0 : ℝ) < (Ns : ℝ) - 1 / 2 := by
      have h100nat : 100 * M0 + 1 ≤ Ns := by omega
      have hc : ((100 * M0 + 1 : ℕ) : ℝ) ≤ (Ns : ℝ) := by exact_mod_cast h100nat
      push_cast at hc
      linarith
    have hM0Rpos : 0 < (M0 : ℝ) := by exact_mod_cast hM0pos_nat
    have hleR : (Ns : ℝ) - 1 / 2 + (M0 : ℝ) ≤ (N : ℝ) := by
      have hc : ((Ns + M0 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNsM0le
      push_cast at hc
      linarith
    have aux_le : ∀ m n : ℕ, (m : ℝ) - 1 / 2 ≤ (n : ℝ) → m ≤ n := by
      intro m n h
      have h1 : (m : ℝ) < (n : ℝ) + 1 := by linarith
      have h2 : (m : ℤ) < (n : ℤ) + 1 := by exact_mod_cast h1
      have h3 : (m : ℤ) ≤ (n : ℤ) := by omega
      exact_mod_cast h3
    have aux_lt_half : ∀ m n : ℕ, (n : ℝ) < (m : ℝ) - 1 / 2 → n < m := by
      intro m n h
      have h1 : (n : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast h1
    have aux_le_half : ∀ m n : ℕ, (n : ℝ) ≤ (m : ℝ) - 1 / 2 → n < m := by
      intro m n h
      have h1 : (n : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast h1
    have hsqrt : Real.sqrt (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have hnonneg1 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
      have hnonneg2 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_nonneg (Nat.cast_nonneg N) _
      have hsq1 : (Real.sqrt (N : ℝ)) ^ (2 : ℕ) = (N : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg N)
      have hsq2 : ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = (N : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N),
          show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      have hsq : (Real.sqrt (N : ℝ)) ^ (2 : ℕ) =
          ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) := by rw [hsq1, hsq2]
      exact (sq_eq_sq₀ hnonneg1 hnonneg2).mp hsq
    have hesum : ∀ (I : Finset ℕ) (x₁ x₂ x₃ x₄ : ℝ),
        Audit.A2675s6.esum N I x₁ x₂ x₃ x₄ =
          ∑ n ∈ I, Audit.A2675.expPhase N n x₁ x₂ x₃ x₄ := by
      intro I x₁ x₂ x₃ x₄
      simp only [Audit.A2675s6.esum, Audit.A2675s6.phase, Audit.A2675.expPhase,
        Audit.A2675.exp2pi]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hsqrt]
      congr 1
      push_cast
      ring
    have hIcc : ∀ (a b : ℝ) (f : ℝ → ℝ), a ≤ b →
        (∫ x in Set.Icc a b, f x) = ∫ x in a..b, f x := by
      intro a b f hab
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hab]
    have hint12 : ∀ I : Finset ℕ, Audit.A2675s6.int12 N I =
        ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1,
          ∫ x₄ in (-1 : ℝ)..1,
            ‖∑ n ∈ I, Audit.A2675.expPhase N n x₁ x₂ x₃ x₄‖ ^ (12 : ℕ) := by
      intro I
      have h01 : ∀ f : ℝ → ℝ, (∫ x in Set.Icc (0 : ℝ) 1, f x) =
          ∫ x in (0 : ℝ)..1, f x := fun f => hIcc 0 1 f (by norm_num)
      have hm1 : ∀ f : ℝ → ℝ, (∫ x in Set.Icc (-1 : ℝ) 1, f x) =
          ∫ x in (-1 : ℝ)..1, f x := fun f => hIcc (-1) 1 f (by norm_num)
      unfold Audit.A2675s6.int12
      simp_rw [hesum, hm1, h01]
    have hint66 : ∀ I J : Finset ℕ, Audit.A2675s6.int66 N I J =
        ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1,
          ∫ x₄ in (-1 : ℝ)..1,
            ‖∑ n ∈ I, Audit.A2675.expPhase N n x₁ x₂ x₃ x₄‖ ^ (6 : ℕ) *
              ‖∑ n ∈ J, Audit.A2675.expPhase N n x₁ x₂ x₃ x₄‖ ^ (6 : ℕ) := by
      intro I J
      have h01 : ∀ f : ℝ → ℝ, (∫ x in Set.Icc (0 : ℝ) 1, f x) =
          ∫ x in (0 : ℝ)..1, f x := fun f => hIcc 0 1 f (by norm_num)
      have hm1 : ∀ f : ℝ → ℝ, (∫ x in Set.Icc (-1 : ℝ) 1, f x) =
          ∫ x in (-1 : ℝ)..1, f x := fun f => hIcc (-1) 1 f (by norm_num)
      unfold Audit.A2675s6.int66
      simp_rw [hesum, hm1, h01]
    have hmainset : (Finset.Icc 1 N).filter
        (fun n : ℕ => (Ns : ℝ) - 1 / 2 ≤ (n : ℝ) ∧
          (n : ℝ) ≤ (Ns : ℝ) - 1 / 2 + (M0 : ℝ)) =
        Audit.A2675s6.ivMain Ns M0 := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Audit.A2675s6.ivMain,
        Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hn1, hnN⟩, hlo, hhi⟩
        have h1 : Ns ≤ n := aux_le Ns n hlo
        have h2 : n < Ns + M0 := by
          apply aux_le_half
          push_cast
          linarith
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
        · have hc : (Ns : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
          linarith
        · have hc1 : n + 1 ≤ Ns + M0 := h2
          have hc : ((n + 1 : ℕ) : ℝ) ≤ ((Ns + M0 : ℕ) : ℝ) := by
            exact_mod_cast hc1
          push_cast at hc
          linarith
    have hsubsets : ∀ k : Fin K,
        Audit.A2675.subInterval N K ((Ns : ℝ) - 1 / 2) (M0 : ℝ) k =
          Audit.A2675s6.ivSub Ns M1 (k.val + 1) := by
      intro k
      have hklt : k.val < K := k.isLt
      have hkm1 : k.val + 1 - 1 = k.val := by omega
      have hle1 : (k.val + 1) * M1 ≤ M0 := by
        rw [hM0eq]
        exact Nat.mul_le_mul (by omega) le_rfl
      ext n
      simp only [Audit.A2675.subInterval, Audit.A2675s6.ivSub, Finset.mem_filter,
        Finset.mem_Icc, Finset.mem_Ico, hkm1]
      rw [← hM1real]
      constructor
      · rintro ⟨⟨hn1, hnN⟩, hlo, hhi⟩
        have hlo_nat : Ns + k.val * M1 ≤ n := by
          apply aux_le
          push_cast
          linarith
        have hhi_nat : n < Ns + (k.val + 1) * M1 := by
          by_cases hcase : k.val + 1 < K
          · rw [if_pos hcase] at hhi
            apply aux_lt_half
            push_cast
            linarith
          · rw [if_neg hcase] at hhi
            have hk_eq : k.val + 1 = K := by omega
            have hnat_eq : Ns + (k.val + 1) * M1 = Ns + M0 := by
              rw [hk_eq, ← hM0eq]
            rw [hnat_eq]
            apply aux_le_half
            push_cast
            linarith
        exact ⟨hlo_nat, hhi_nat⟩
      · rintro ⟨hlo_nat, hhi_nat⟩
        refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
        · have hc : ((Ns + k.val * M1 : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast hlo_nat
          push_cast at hc
          linarith
        · by_cases hcase : k.val + 1 < K
          · rw [if_pos hcase]
            have hc1 : n + 1 ≤ Ns + (k.val + 1) * M1 := hhi_nat
            have hc : ((n + 1 : ℕ) : ℝ) ≤
                ((Ns + (k.val + 1) * M1 : ℕ) : ℝ) := by exact_mod_cast hc1
            push_cast at hc
            linarith
          · rw [if_neg hcase]
            have hk_eq : k.val + 1 = K := by omega
            have hnat_eq : Ns + (k.val + 1) * M1 = Ns + M0 := by
              rw [hk_eq, ← hM0eq]
            have hc1 : n + 1 ≤ Ns + M0 := by
              rw [← hnat_eq]
              exact hhi_nat
            have hc : ((n + 1 : ℕ) : ℝ) ≤ ((Ns + M0 : ℕ) : ℝ) := by
              exact_mod_cast hc1
            push_cast at hc
            linarith
    have hreindex : ∀ F : ℕ → ℝ,
        (∑ k : Fin K, F (k.val + 1)) = ∑ s ∈ Finset.Icc 1 K, F s := by
      intro F
      refine Finset.sum_nbij (fun k : Fin K => k.val + 1) ?_ ?_ ?_ ?_
      · intro k _
        have hklt : k.val < K := k.isLt
        show k.val + 1 ∈ Finset.Icc 1 K
        simp only [Finset.mem_Icc]
        exact ⟨by omega, by omega⟩
      · intro a _ b _ hab
        dsimp only at hab
        exact Fin.ext (by omega)
      · intro s hs
        simp only [Finset.mem_coe, Finset.mem_Icc] at hs
        obtain ⟨hs1, hs2⟩ := hs
        refine ⟨⟨s - 1, by omega⟩, by simp, ?_⟩
        show s - 1 + 1 = s
        omega
      · intro k _
        rfl
    have hsum1 : (∑ k : Fin K,
          Audit.A2675s6.int12 N (Audit.A2675s6.ivSub Ns M1 (k.val + 1))) =
        ∑ s ∈ Finset.Icc 1 K,
          Audit.A2675s6.int12 N (Audit.A2675s6.ivSub Ns M1 s) :=
      hreindex (fun s : ℕ => Audit.A2675s6.int12 N (Audit.A2675s6.ivSub Ns M1 s))
    have hinner : ∀ k : Fin K,
        (∑ s₂ ∈ Finset.univ.filter
          (fun s₂ : Fin K => 2 ≤ |(k.val : ℤ) - (s₂.val : ℤ)|),
            Audit.A2675s6.int66 N (Audit.A2675s6.ivSub Ns M1 (k.val + 1))
              (Audit.A2675s6.ivSub Ns M1 (s₂.val + 1))) =
        ∑ t ∈ Finset.Icc 1 K,
          if (2 : ℤ) ≤ |(((k.val + 1 : ℕ) : ℤ)) - (t : ℤ)| then
            Audit.A2675s6.int66 N (Audit.A2675s6.ivSub Ns M1 (k.val + 1))
              (Audit.A2675s6.ivSub Ns M1 t)
          else 0 := by
      intro k
      have hdiffterm : ∀ k₂ : Fin K,
          |(k.val : ℤ) - (k₂.val : ℤ)| =
            |(((k.val + 1 : ℕ) : ℤ)) - (((k₂.val + 1 : ℕ) : ℤ))| := by
        intro k₂
        congr 1
        push_cast
        ring
      rw [Finset.sum_filter]
      rw [← hreindex (fun t : ℕ =>
        if (2 : ℤ) ≤ |(((k.val + 1 : ℕ) : ℤ)) - (t : ℤ)| then
          Audit.A2675s6.int66 N (Audit.A2675s6.ivSub Ns M1 (k.val + 1))
            (Audit.A2675s6.ivSub Ns M1 t)
        else 0)]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [hdiffterm k₂]
    have hsum2 : (∑ s₁ : Fin K,
          ∑ s₂ ∈ Finset.univ.filter
            (fun s₂ : Fin K => 2 ≤ |(s₁.val : ℤ) - (s₂.val : ℤ)|),
              Audit.A2675s6.int66 N (Audit.A2675s6.ivSub Ns M1 (s₁.val + 1))
                (Audit.A2675s6.ivSub Ns M1 (s₂.val + 1))) =
        ∑ s₁ ∈ Finset.Icc 1 K, ∑ s₂ ∈ Finset.Icc 1 K,
          if (2 : ℤ) ≤ |(s₁ : ℤ) - (s₂ : ℤ)| then
            Audit.A2675s6.int66 N (Audit.A2675s6.ivSub Ns M1 s₁)
              (Audit.A2675s6.ivSub Ns M1 s₂)
          else 0 := by
      have step : (∑ s₁ : Fin K,
            ∑ s₂ ∈ Finset.univ.filter
              (fun s₂ : Fin K => 2 ≤ |(s₁.val : ℤ) - (s₂.val : ℤ)|),
                Audit.A2675s6.int66 N (Audit.A2675s6.ivSub Ns M1 (s₁.val + 1))
                  (Audit.A2675s6.ivSub Ns M1 (s₂.val + 1))) =
          ∑ s₁ : Fin K, ∑ t ∈ Finset.Icc 1 K,
            if (2 : ℤ) ≤ |(((s₁.val + 1 : ℕ) : ℤ)) - (t : ℤ)| then
              Audit.A2675s6.int66 N (Audit.A2675s6.ivSub Ns M1 (s₁.val + 1))
                (Audit.A2675s6.ivSub Ns M1 t)
            else 0 :=
        Finset.sum_congr rfl fun s₁ _ => hinner s₁
      rw [step]
      exact hreindex (fun s₁ : ℕ => ∑ s₂ ∈ Finset.Icc 1 K,
        if (2 : ℤ) ≤ |(s₁ : ℤ) - (s₂ : ℤ)| then
          Audit.A2675s6.int66 N (Audit.A2675s6.ivSub Ns M1 s₁)
            (Audit.A2675s6.ivSub Ns M1 s₂)
        else 0)
    have h := h6 N K hN1 hK1 ((Ns : ℝ) - 1 / 2) (M0 : ℝ) hM0Rpos h100R hleR
    simp_rw [hmainset, hsubsets, ← hint12, ← hint66] at h
    rw [hsum1, hsum2] at h
    exact h
  · intro _
    exact Audit.A2675.prove_claim_6

end Sub.S2675s6
