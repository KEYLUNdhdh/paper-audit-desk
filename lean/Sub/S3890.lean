import Mathlib
import Audit.A3749

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3890

open Audit.A3749
open scoped Pointwise

theorem prove_claim_5 : Audit.A3749.claim_5 := by
  intro n hn
  refine ⟨((2 * n + 2 : ℕ) : ℝ), by positivity, ?_⟩
  intro G _ _ A B K hAne hBne hhyp i j hij
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAne
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hBne
  have hminpos : (0 : ℝ) < min (A.card : ℝ) (B.card : ℝ) := lt_min hApos hBpos
  have hAne' := hAne
  have hBne' := hBne
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨b₀, hb₀⟩ := hBne
  have hAle : (A.card : ℝ) ≤ ((A + B).card : ℝ) := by
    have hsub : A.image (· + b₀) ⊆ A + B := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_add.mpr ⟨a, ha, b₀, hb₀, rfl⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)] at hcard
    exact_mod_cast hcard
  have hBle : (B.card : ℝ) ≤ ((A + B).card : ℝ) := by
    have hsub : B.image (a₀ + ·) ⊆ A + B := by
      intro z hz
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_add.mpr ⟨a₀, ha₀, b, hb, rfl⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)] at hcard
    exact_mod_cast hcard
  have hK1 : (1 : ℝ) ≤ K := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : min (A.card : ℝ) (B.card : ℝ) ≤ K * min (A.card : ℝ) (B.card : ℝ) :=
      le_trans ((min_le_iff).mpr (Or.inl hAle)) hhyp
    have h2 : K * min (A.card : ℝ) (B.card : ℝ)
        < 1 * min (A.card : ℝ) (B.card : ℝ) :=
      mul_lt_mul_of_pos_right hcon hminpos
    linarith
  have hK0 : (0 : ℝ) ≤ K := le_trans zero_le_one hK1
  have hAB_KA : ((A + B).card : ℝ) ≤ K * (A.card : ℝ) :=
    le_trans hhyp (mul_le_mul_of_nonneg_left (min_le_left _ _) hK0)
  have hB_le_KA : (B.card : ℝ) ≤ K * (A.card : ℝ) := le_trans hBle hAB_KA
  have hA_le_KB : (A.card : ℝ) ≤ K * (B.card : ℝ) :=
    le_trans hAle (le_trans hhyp (mul_le_mul_of_nonneg_left (min_le_right _ _) hK0))
  -- Mathlib Plünnecke–Ruzsa (their A := B, their B := A), cast ℝ≥0 → ℝ
  have hPR0 := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hBne' A i j
  have hPR : ((i • A - j • A).card : ℝ)
      ≤ (((A + B).card : ℝ) / (B.card : ℝ)) ^ (i + j) * (B.card : ℝ) := by
    have hcard : ((B + A).card : ℝ) = ((A + B).card : ℝ) := by rw [add_comm B A]
    have h2Q : ((i • A - j • A).card : ℚ)
        ≤ (((B + A).card : ℚ) / (B.card : ℚ)) ^ (i + j) * (B.card : ℚ) := by
      exact_mod_cast hPR0
    have h2 : ((i • A - j • A).card : ℝ)
        ≤ (((B + A).card : ℝ) / (B.card : ℝ)) ^ (i + j) * (B.card : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr h2Q
      push_cast at h'
      exact h'
    rwa [hcard] at h2
  rw [hij] at hPR
  have hratio : ((A + B).card : ℝ) / (B.card : ℝ) ≤ K * K := by
    have hr1 : ((A + B).card : ℝ) / (B.card : ℝ) ≤ K * (A.card : ℝ) / (B.card : ℝ) := by
      rw [div_le_iff₀ hBpos, div_mul_cancel₀ _ hBpos.ne']
      exact hAB_KA
    have hr2 : (A.card : ℝ) / (B.card : ℝ) ≤ K := by
      rw [div_le_iff₀ hBpos]
      exact hA_le_KB
    calc ((A + B).card : ℝ) / (B.card : ℝ) ≤ K * (A.card : ℝ) / (B.card : ℝ) := hr1
      _ = K * ((A.card : ℝ) / (B.card : ℝ)) := by ring
      _ ≤ K * K := mul_le_mul_of_nonneg_left hr2 hK0
  have hKn : (K * K) ^ n * (B.card : ℝ)
      ≤ ((2 * n + 2 : ℕ) : ℝ) * K ^ (((2 * n + 2 : ℕ) : ℝ)) * (A.card : ℝ) := by
    have h1 : (K * K) ^ n * (B.card : ℝ) ≤ (K * K) ^ n * (K * (A.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hB_le_KA (by positivity)
    have e : (K * K) ^ n * (K * (A.card : ℝ)) = K ^ (2 * n + 1) * (A.card : ℝ) := by
      calc (K * K) ^ n * (K * (A.card : ℝ)) = ((K * K) ^ n * K) * (A.card : ℝ) := by ring
        _ = (K ^ (2 * n) * K ^ 1) * (A.card : ℝ) := by
            rw [show (K * K) ^ n = (K ^ 2) ^ n by ring_nf, ← pow_mul, pow_one]
        _ = K ^ (2 * n + 1) * (A.card : ℝ) := by rw [← pow_add]
    have h3 : K ^ (2 * n + 1) * (A.card : ℝ)
        ≤ ((2 * n + 2 : ℕ) : ℝ) * K ^ (((2 * n + 2 : ℕ) : ℝ)) * (A.card : ℝ) := by
      have hrpow : K ^ (((2 * n + 2 : ℕ) : ℝ)) = K ^ (2 * n + 2) := by
        rw [Real.rpow_natCast]
      have hpowle : K ^ (2 * n + 1) ≤ K ^ (2 * n + 2) :=
        pow_le_pow_right₀ hK1 (by omega)
      have hC1 : (1 : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ) := by
        have hnn : (1 : ℕ) ≤ 2 * n + 2 := by omega
        exact_mod_cast hnn
      rw [hrpow]
      apply mul_le_mul_of_nonneg_right _ hApos.le
      calc K ^ (2 * n + 1) = 1 * K ^ (2 * n + 1) := (one_mul _).symm
        _ ≤ ((2 * n + 2 : ℕ) : ℝ) * K ^ (2 * n + 2) :=
            mul_le_mul hC1 hpowle (by positivity) (by positivity)
    rw [e] at h1
    exact le_trans h1 h3
  calc ((i • A - j • A).card : ℝ)
      ≤ (((A + B).card : ℝ) / (B.card : ℝ)) ^ n * (B.card : ℝ) := hPR
    _ ≤ (K * K) ^ n * (B.card : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hBpos.le
        exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hBpos.le) hratio n
    _ ≤ ((2 * n + 2 : ℕ) : ℝ) * K ^ (((2 * n + 2 : ℕ) : ℝ)) * (A.card : ℝ) := hKn

end Sub.S3890
