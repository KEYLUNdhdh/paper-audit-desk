import Mathlib
import Audit.A3331
import Audit.A3331s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3331s7

theorem solution : Audit.A3331.claim_7 ↔ Audit.A3331s7.claim_1 := by
  constructor
  · intro h lam hlam0 hlam1 s hs
    have hgood : Audit.A3331.good lam := ⟨hlam0, hlam1⟩
    have hdiff : Audit.A3331.diffDomain lam s := by
      refine ⟨⟨fun k => (hs k).1, fun k => ?_⟩, ?_⟩
      · intro heq
        apply (hs k).2.1
        rw [Audit.A3331.param] at heq
        linear_combination -heq
      · intro heq
        apply (hs 0).2.2.2
        rw [Audit.A3331.param] at heq
        push_cast
        linear_combination heq
    have h7 := h lam hgood s hdiff
    simp only [Audit.A3331.dgamma, Audit.A3331.middleLine, Audit.A3331.param] at h7
    refine ⟨?_, ?_⟩
    · ring_nf
    · convert h7 using 2 <;> ring_nf
  · intro h l hl s hs
    have hs' : ∀ n : ℕ, s ≠ -(n : ℂ) ∧ s ≠ 1 / (l : ℂ) + (n : ℂ) ∧
        s + 1 ≠ -(n : ℂ) ∧ s + 1 ≠ 1 / (l : ℂ) + (n : ℂ) := by
      intro n
      refine ⟨hs.1.1 n, ?_, ?_, ?_⟩
      · intro heq
        apply hs.1.2 n
        rw [Audit.A3331.param]
        linear_combination -heq
      · intro heq
        apply hs.1.1 (n + 1)
        push_cast
        linear_combination heq
      · cases n with
        | zero =>
          intro heq
          apply hs.2
          rw [Audit.A3331.param]
          push_cast at heq
          linear_combination heq
        | succ m =>
          intro heq
          apply hs.1.2 m
          rw [Audit.A3331.param]
          push_cast at heq
          linear_combination -heq
    have h1 := (h l hl.1 hl.2 s hs').2
    simp only [Audit.A3331.dgamma, Audit.A3331.middleLine, Audit.A3331.param]
    convert h1 using 2 <;> ring_nf

end Sub.S3331s7
