import Mathlib
import Audit.A3485
import Audit.A3485s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3485s5

theorem solution : Audit.A3485.claim_5 ↔ Audit.A3485s5.claim_1 := by
  have hI : ∀ m : ℕ, Finset.Ioc 0 m = Finset.Icc 1 m := by
    intro m
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  constructor
  · intro h n e w lam he hlam
    by_cases hn : n = 0
    · subst hn
      simp
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      obtain ⟨h1, h2⟩ := h n hnpos e he w
      constructor
      · rw [← hI n, ← hI (n / e)]
        refine Eq.trans ?_ (Eq.trans h1 ?_)
        · apply Finset.sum_congr rfl
          intro b hb
          rw [hlam]
          simp [Audit.A3485.additive]
        · apply Finset.sum_congr rfl
          intro c hc
          simp [Audit.A3485.additive]
      · rw [← hI (n / e)]
        refine Eq.trans ?_ h2
        apply Finset.sum_congr rfl
        intro c hc
        simp [Audit.A3485.additive]
  · intro h n hn e he w
    obtain ⟨h1, h2⟩ := h n e w
      (fun b => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w : ℂ) * (b : ℂ) / (n : ℂ)))
      he (fun b => rfl)
    constructor
    · rw [hI n, hI (n / e)]
      refine Eq.trans ?_ (Eq.trans h1 ?_)
      · apply Finset.sum_congr rfl
        intro b hb
        simp [Audit.A3485.additive]
      · apply Finset.sum_congr rfl
        intro c hc
        simp [Audit.A3485.additive]
    · rw [hI (n / e)]
      refine Eq.trans ?_ h2
      apply Finset.sum_congr rfl
      intro c hc
      simp [Audit.A3485.additive]

end Sub.S3485s5
