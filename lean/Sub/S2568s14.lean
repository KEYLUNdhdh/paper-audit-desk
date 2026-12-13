import Mathlib
import Audit.A2568
import Audit.A2568s14

set_option autoImplicit false

namespace Sub.S2568s14

theorem solution : Audit.A2568.claim_14 ↔ Audit.A2568s14.claim_1 := by
  have hstab : ∀ {n : ℕ} (p : MvPolynomial (Fin n) ℝ),
      Audit.A2568.realStable p ↔ Audit.A2568s14.IsRealStable p := by
    intro n p
    have heq : algebraMap ℝ ℂ = Complex.ofRealHom := by
      ext x
      simp
    constructor
    · intro h z hz
      rw [heq, ← MvPolynomial.eval₂_eq_eval_map]
      exact h z hz
    · intro h z hz
      rw [MvPolynomial.eval₂_eq_eval_map, ← heq]
      exact h z hz
  constructor
  · intro h14 m hm
    cases m with
    | zero => simp at hm
    | succ n =>
      intro p hp
      have hr := h14 n p ((hstab p).mpr hp)
      have hi : (⟨0, hm⟩ : Fin (n + 1)) = 0 := by ext <;> simp
      rw [hi]
      exact (hstab _).mp hr
  · intro h1 m p hp
    have hr := h1 (m + 1) (Nat.succ_pos m) p ((hstab p).mp hp)
    have hi : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := by ext <;> simp
    rw [hi] at hr
    exact (hstab _).mpr hr

end Sub.S2568s14
