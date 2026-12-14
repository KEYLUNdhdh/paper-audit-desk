import Mathlib
import Audit.A3506
import Audit.A3506s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3506s18

theorem solution : Audit.A3506.claim_18 ↔ Audit.A3506s18.claim_1 := by
  have key : ∀ (δ Δ : ℝ) (n : ℝ) (k : ℕ),
      0 < δ → 0 < n → 0 ≤ Real.log n → 1 < Δ →
      n / (Δ - 1) ≤ (k : ℝ) →
      δ * Real.log n ≤ δ * Δ * Real.log n / n * (k : ℝ) := by
    intro δ Δ n k hδ hn hlog hΔ hnk
    have hΔ1 : (0 : ℝ) < Δ - 1 := by linarith
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : n ≤ (k : ℝ) * (Δ - 1) := (div_le_iff₀ hΔ1).mp hnk
    have h2 : n ≤ (k : ℝ) * Δ := by
      have hmul : (k : ℝ) * (Δ - 1) ≤ (k : ℝ) * Δ :=
        mul_le_mul_of_nonneg_left (by linarith) hk
      linarith
    have h3 : (1 : ℝ) ≤ (k : ℝ) * Δ / n := by
      rw [le_div_iff₀ hn, one_mul]
      exact h2
    have hδlog : 0 ≤ δ * Real.log n := mul_nonneg hδ.le hlog
    have h4 := mul_le_mul_of_nonneg_left h3 hδlog
    rw [mul_one] at h4
    have h5 : δ * Real.log n * ((k : ℝ) * Δ / n)
        = δ * Δ * Real.log n / n * (k : ℝ) := by ring
    rw [h5] at h4
    exact h4
  have hA : Audit.A3506.claim_18 := by
    intro δ Δ p n k hδ hn hΔ hnk hp
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    rw [hp]
    exact key δ Δ (n : ℝ) k hδ hnpos hlog hΔ hnk
  have hB : Audit.A3506s18.claim_1 := by
    intro n Δ ε δ h
    obtain ⟨hε, hn, hΔ, hδ, hεΔ, hΔn⟩ := h
    have hlogpos : 0 < Real.log n := by
      by_contra hcon
      push_neg at hcon
      have hnonpos : n / Real.log n ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos hn.le hcon
      linarith
    show δ * Real.log n
      ≤ δ * Δ * Real.log n / n * (Nat.ceil (n / (Δ - 1)) : ℝ)
    exact key δ Δ n (Nat.ceil (n / (Δ - 1))) hδ hn hlogpos.le hΔ (Nat.le_ceil _)
  exact ⟨fun _ => hB, fun _ => hA⟩

end Sub.S3506s18
