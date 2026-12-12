import Mathlib
import Audit.A2678
import Audit.A2678s14

set_option autoImplicit false

namespace Sub.S2678s14

theorem solution : Audit.A2678.claim_14 ↔ Audit.A2678s14.claim_1 := by
  have evalEq : ∀ {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (z : Fin n → ℂ),
      MvPolynomial.eval z (MvPolynomial.map (algebraMap ℝ ℂ) q) =
        MvPolynomial.eval₂ Complex.ofRealHom z q := by
    intro n q z
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha => simp [ha]
  have stableEq : ∀ {n : ℕ} (q : MvPolynomial (Fin n) ℝ),
      Audit.A2678s14.IsRealStable q ↔ Audit.A2678.realStable q := by
    intro n q
    unfold Audit.A2678s14.IsRealStable Audit.A2678s14.IsStable Audit.A2678.realStable Audit.A2678.upper
    constructor
    · intro h z hz
      rw [← evalEq q z]
      exact h z hz
    · intro h z hz
      rw [evalEq q z]
      exact h z hz
  constructor
  · intro h14 m hm p hp
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hstab : Audit.A2678.realStable p := (stableEq p).mp hp
    have hder := h14 k p hstab
    have hidx : (⟨0, hm⟩ : Fin (k + 1)) = 0 := by simp [Fin.ext_iff]
    apply (stableEq _).mpr
    unfold Audit.A2678s14.oneSubDerivAt Audit.A2678s14.derivAt
    rw [hidx]
    exact hder
  · intro h1 m p hp
    have hstab : Audit.A2678s14.IsRealStable p := (stableEq p).mpr hp
    have hm : 0 < m + 1 := Nat.succ_pos m
    have hder := h1 (m + 1) hm p hstab
    have hidx : (⟨0, hm⟩ : Fin (m + 1)) = 0 := by simp [Fin.ext_iff]
    apply (stableEq _).mp
    unfold Audit.A2678s14.oneSubDerivAt Audit.A2678s14.derivAt at hder
    rw [hidx] at hder
    exact hder

end Sub.S2678s14
