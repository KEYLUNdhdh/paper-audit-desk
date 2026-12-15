import Mathlib
import Audit.A3749

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3878

open Audit.A3749

theorem prove_claim_12 : Audit.A3749.claim_12 := by
  intro c₀ hc₀
  refine ⟨2 / c₀, c₀ ^ 2 / 4, by positivity, by positivity, ?_⟩
  intro α β A B R X hX0 hXC hRel
  classical
  set e : β → ℝ := fun b => ((A.filter (fun a => R a b)).card : ℝ) with hedef
  have hRelEq : (auditRelationCount A B R : ℝ) = ∑ b ∈ B, e b := by
    simp only [auditRelationCount, hedef]
    push_cast
    rfl
  have hRel' : c₀ * X ≤ ∑ b ∈ B, e b := by rwa [hRelEq] at hRel
  have hTripEq : (auditTripleCount A B R : ℝ) = ∑ b ∈ B, (e b * (e b - 1)) := by
    simp only [auditTripleCount, hedef]
    push_cast
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.offDiag_card]
    by_cases hb : (A.filter (fun a => R a b)).card = 0
    · simp [hb]
    · have hle : (A.filter (fun a => R a b)).card
          ≤ (A.filter (fun a => R a b)).card * (A.filter (fun a => R a b)).card :=
        Nat.le_mul_self _
      rw [Nat.cast_sub hle, Nat.cast_mul]
      ring
  have hTeq : (auditTripleCount A B R : ℝ)
      = (∑ b ∈ B, (e b) ^ 2) - ∑ b ∈ B, e b := by
    rw [hTripEq]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hCS : (∑ b ∈ B, e b) ^ 2 ≤ (B.card : ℝ) * ∑ b ∈ B, (e b) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq B (fun b => e b) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow] at h
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [mul_comm ((B.card : ℝ)) ((∑ b ∈ B, (e b) ^ 2))]
    exact h
  have hAM : ∑ b ∈ B, e b ≤ (∑ b ∈ B, (e b) ^ 2) / 2 + (B.card : ℝ) / 2 := by
    have hterm : ∀ b ∈ B, e b ≤ (e b) ^ 2 / 2 + 1 / 2 := by
      intro b _
      nlinarith [sq_nonneg (e b - 1)]
    calc ∑ b ∈ B, e b ≤ ∑ b ∈ B, ((e b) ^ 2 / 2 + 1 / 2) :=
          Finset.sum_le_sum hterm
      _ = (∑ b ∈ B, (e b) ^ 2) / 2 + (B.card : ℝ) / 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
            nsmul_eq_mul]
          ring
  by_cases hB0 : (B.card : ℝ) = 0
  · rw [hB0]
    simp
  · have hBpos : 0 < (B.card : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hB0)
    rw [div_le_iff₀ hBpos]
    have hS1nn : 0 ≤ ∑ b ∈ B, e b :=
      Finset.sum_nonneg (fun b _ => Nat.cast_nonneg _)
    have hS1sq : (c₀ * X) ^ 2 ≤ (∑ b ∈ B, e b) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hRel')
        (add_nonneg hS1nn (mul_nonneg hc₀.le hX0))]
    have hXsq : ((2 / c₀) * (B.card : ℝ)) ^ 2 ≤ X ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hXC)
        (add_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 / c₀ by positivity)
          (Nat.cast_nonneg B.card)) hX0)]
    have hb2 : (B.card : ℝ) ^ 2 ≤ (c₀ ^ 2 / 4) * X ^ 2 := by
      have h1 : (4 / c₀ ^ 2) * (B.card : ℝ) ^ 2 ≤ X ^ 2 := by
        have he : ((2 / c₀) * (B.card : ℝ)) ^ 2 = (4 / c₀ ^ 2) * (B.card : ℝ) ^ 2 := by
          field_simp
          ring
        rwa [he] at hXsq
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ c₀ ^ 2 / 4 by positivity)
      have he2 : (c₀ ^ 2 / 4) * ((4 / c₀ ^ 2) * (B.card : ℝ) ^ 2) = (B.card : ℝ) ^ 2 := by
        field_simp
      rwa [he2] at h2
    have hbAM : (B.card : ℝ) * (∑ b ∈ B, e b)
        ≤ (B.card : ℝ) * ((∑ b ∈ B, (e b) ^ 2) / 2 + (B.card : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hAM (Nat.cast_nonneg _)
    rw [hTeq]
    nlinarith [hCS, hbAM, hS1sq, hb2, show (0 : ℝ) ≤ (B.card : ℝ) from Nat.cast_nonneg _]

end Sub.S3878
