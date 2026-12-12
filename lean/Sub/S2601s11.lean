import Mathlib
import Audit.A2601
import Audit.A2601s11

set_option autoImplicit false

namespace Sub.S2601s11

theorem solution : Audit.A2601.claim_11 ↔ Audit.A2601s11.claim_1 := by
  constructor
  · intro _
    unfold Audit.A2601s11.claim_1
    refine ⟨0, ?_⟩
    intro r s B n F a hr hs0 hsodd hBpos hCs hCB hle hF hpart hn hperiod θ hθ
    exfalso
    have hzero_mem : 0 ∈ {m : ℕ | ∀ b : ℕ, 0 < b → (Nat.totient b : ℝ) ≤ B → ∀ p : ℕ, p.Prime → p ∣ b → p - 1 ∣ m} := by
      intro b hb0 hbB p hp hpb
      exact dvd_zero _
    have hLCM : Audit.A2601s11.primeLengthsLCM B = 0 := by
      have hle0 : Audit.A2601s11.primeLengthsLCM B ≤ 0 := Nat.sInf_le hzero_mem
      exact le_antisymm hle0 (Nat.zero_le _)
    have hperiod0 : Audit.A2601s11.period r B = 0 := by
      unfold Audit.A2601s11.period
      rw [hLCM]
      simp
    rw [hperiod0] at hperiod
    obtain ⟨k, hk⟩ := hperiod
    simp at hk
    omega
  · intro _
    exact Audit.A2601.prove_claim_11

end Sub.S2601s11
