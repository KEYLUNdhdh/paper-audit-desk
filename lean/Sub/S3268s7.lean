import Mathlib
import Audit.A3268
import Audit.A3268s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3268s7

theorem solution : Audit.A3268.claim_7 ↔ Audit.A3268s7.claim_1 := by
  constructor
  · intro h lam h0 h1 s hs
    have hdom : Audit.A3268.diffDomain lam s := by
      have h1' : ∀ k : ℕ, s ≠ -(k : ℂ) := fun k => (hs k).1
      have h2' : ∀ k : ℕ, Audit.A3268.param lam - s ≠ -(k : ℂ) := by
        intro k hk
        have hsk : s = 1 / (lam : ℂ) + (k : ℂ) := by
          have hp : Audit.A3268.param lam = 1 / (lam : ℂ) := by
            unfold Audit.A3268.param
            rw [one_div]
          rw [hp] at hk
          have : s = 1 / (lam : ℂ) + (k : ℂ) := by
            calc s = 1 / (lam : ℂ) - (1 / (lam : ℂ) - s) := by ring
            _ = 1 / (lam : ℂ) - (-(k : ℂ)) := by rw [hk]
            _ = 1 / (lam : ℂ) + (k : ℂ) := by ring
          exact this
        exact (hs k).2.1 hsk
      have h3' : s ≠ Audit.A3268.param lam - 1 := by
        intro hk
        have h0n := (hs 0).2.2.2
        have hp : Audit.A3268.param lam = 1 / (lam : ℂ) := by
          unfold Audit.A3268.param
          rw [one_div]
        apply h0n
        have : s + 1 = Audit.A3268.param lam := by
          calc s + 1 = (Audit.A3268.param lam - 1) + 1 := by rw [hk]
          _ = Audit.A3268.param lam := by ring
        rw [this, hp]
        simp
      exact ⟨⟨h1', h2'⟩, h3'⟩
    have h2 := h lam ⟨h0, h1⟩ s hdom
    constructor
    · have e1 : -(s + 1) = -s - 1 := by ring
      have e2 : 1 / (lam : ℂ) - (s + 1) = 1 / (lam : ℂ) - s - 1 := by ring
      rw [e1, e2]
    · have hp : (1 : ℂ) / (lam : ℂ) = (lam : ℂ)⁻¹ := one_div _
      rw [hp]
      unfold Audit.A3268.dgamma Audit.A3268.middleLine Audit.A3268.param at h2
      linear_combination h2
  · intro h lam hg s hd
    obtain ⟨h0, h1⟩ := hg
    obtain ⟨⟨hreg1, hreg2⟩, hne⟩ := hd
    have hp : Audit.A3268.param lam = 1 / (lam : ℂ) := by
      unfold Audit.A3268.param
      rw [one_div]
    have hs : ∀ n : ℕ, s ≠ -(n : ℂ) ∧ s ≠ 1 / (lam : ℂ) + (n : ℂ) ∧
        s + 1 ≠ -(n : ℂ) ∧ s + 1 ≠ 1 / (lam : ℂ) + (n : ℂ) := by
      intro n
      refine ⟨hreg1 n, ?_, ?_, ?_⟩
      · intro hk
        apply hreg2 n
        rw [hp]
        calc 1 / (lam : ℂ) - s = 1 / (lam : ℂ) - (1 / (lam : ℂ) + (n : ℂ)) := by rw [hk]
        _ = -(n : ℂ) := by ring
      · intro hk
        apply hreg1 (n + 1)
        have : s = -((n + 1 : ℕ) : ℂ) := by
          push_cast
          calc s = (s + 1) - 1 := by ring
          _ = -(n : ℂ) - 1 := by rw [hk]
          _ = -((n : ℂ) + 1) := by ring
        exact this
      · intro hk
        cases n with
        | zero =>
          apply hne
          rw [hp, one_div]
          have hk0 : s + 1 = (lam : ℂ)⁻¹ := by simpa using hk
          calc s = (s + 1) - 1 := by ring
            _ = (lam : ℂ)⁻¹ - 1 := by rw [hk0]
        | succ m =>
          apply hreg2 m
          rw [hp]
          have hsm : s = 1 / (lam : ℂ) + (m : ℂ) := by
            have hk' : s + 1 = 1 / (lam : ℂ) + ((m + 1 : ℕ) : ℂ) := hk
            push_cast at hk'
            calc s = (s + 1) - 1 := by ring
            _ = (1 / (lam : ℂ) + ((m : ℂ) + 1)) - 1 := by rw [hk']
            _ = 1 / (lam : ℂ) + (m : ℂ) := by ring
          calc 1 / (lam : ℂ) - s = 1 / (lam : ℂ) - (1 / (lam : ℂ) + (m : ℂ)) := by rw [hsm]
          _ = -(m : ℂ) := by ring
    have h2 := (h lam h0 h1 s hs).2
    have hp2 : (1 : ℂ) / (lam : ℂ) = (lam : ℂ)⁻¹ := one_div _
    rw [hp2] at h2
    unfold Audit.A3268.dgamma Audit.A3268.middleLine Audit.A3268.param
    linear_combination h2

end Sub.S3268s7
