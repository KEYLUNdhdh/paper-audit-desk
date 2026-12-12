import Mathlib
import Audit.A2580
import Audit.A2580s14

set_option autoImplicit false

namespace Sub.S2580s14

theorem solution : Audit.A2580.claim_14 ↔ Audit.A2580s14.claim_1 := by
  have hhom : (algebraMap ℝ ℂ) = Complex.ofRealHom := by
    ext r
    simp
  have heval : ∀ {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (z : Fin n → ℂ),
      MvPolynomial.eval z (Audit.A2580s14.toComplexMv p) =
        MvPolynomial.eval₂ Complex.ofRealHom z p := by
    intro n p z
    show MvPolynomial.eval z (MvPolynomial.map (algebraMap ℝ ℂ) p) = _
    rw [hhom, MvPolynomial.eval₂_eq_eval_map]
  have hequiv : ∀ {n : ℕ} (p : MvPolynomial (Fin n) ℝ),
      Audit.A2580s14.IsRealStable p ↔ Audit.A2580.realStable p := by
    intro n p
    constructor
    · intro hp z hz
      rw [← heval p z]
      exact hp z hz
    · intro hp z hz
      rw [heval p z]
      exact hp z hz
  constructor
  · intro h m hm p hp
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    apply (hequiv _).mpr
    have hi : (⟨0, hm⟩ : Fin (n + 1)) = 0 := by
      ext
      simp
    rw [hi]
    exact h n p ((hequiv _).mp hp)
  · intro h m p hp
    apply (hequiv _).mp
    have hm1 : 0 < m + 1 := by omega
    have hi : (⟨0, hm1⟩ : Fin (m + 1)) = 0 := by
      ext
      simp
    rw [← hi]
    exact h (m + 1) hm1 p ((hequiv _).mpr hp)

end Sub.S2580s14
