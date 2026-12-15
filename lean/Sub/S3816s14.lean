import Mathlib
import Audit.A3816
import Audit.A3816s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3816s14

theorem solution : Audit.A3816.claim_14 ↔ Audit.A3816s14.claim_1 := by
  apply iff_of_false
  · intro h
    have h' : Audit.A3816.hlPrintedHomogenizationEquiv := h
    obtain ⟨hq, -⟩ := h'
    have hcontra := hq 0 1 (0 : Fin 1 → Fin 0 → Fin 0 → ℚ)
      (0 : Fin 1 → Fin 0 → ℚ) (0 : Fin 1 → ℚ)
    have hfeas : Audit.A3816.hlAffineFeasible (0 : Fin 1 → Fin 0 → Fin 0 → ℚ)
        (0 : Fin 1 → Fin 0 → ℚ) (0 : Fin 1 → ℚ) :=
      ⟨Fin.elim0, fun k => by simp [Audit.A3816.hlQuad]⟩
    have hnfeas : ¬ Audit.A3816.hlPrintedHomogenization (0 : Fin 1 → Fin 0 → Fin 0 → ℚ)
        (0 : Fin 1 → Fin 0 → ℚ) (0 : Fin 1 → ℚ) := by
      rintro ⟨x, z, hne, -, h2⟩
      have hx : x = 0 := by
        funext i
        exact Fin.elim0 i
      have hz : z ≠ 0 := by
        rcases hne with h1 | h1
        · exact absurd hx h1
        · exact h1
      have hsum : (∑ i : Fin 0, x i ^ 2) = 0 := by simp
      rw [hsum] at h2
      have hz2 : z ^ 2 = 0 := by linarith
      have hz0 : z = 0 := by simpa using hz2
      exact hz hz0
    exact hnfeas (hcontra.mp hfeas)
  · intro h
    have h' := h
    unfold Audit.A3816s14.claim_1 at h'
    obtain ⟨h1, -, -, -⟩ := h'
    have hcontra := h1 1 0 (0 : Fin 1 → Fin 0 → Fin 0 → ℚ)
      (0 : Fin 1 → Fin 0 → ℚ) (0 : Fin 1 → ℚ)
    have hfeas : ∃ x : Fin 0 → ℚ, ∀ i,
        Audit.A3816s14.quadFormQ (0 : Fin 1 → Fin 0 → Fin 0 → ℚ)
          (0 : Fin 1 → Fin 0 → ℚ) (0 : Fin 1 → ℚ) x i = 0 :=
      ⟨Fin.elim0, fun i => by simp [Audit.A3816s14.quadFormQ]⟩
    have hnfeas : ¬ ∃ x : Fin 0 → ℚ, ∃ z : ℚ, (x ≠ 0 ∨ z ≠ 0) ∧
        (∀ i, Audit.A3816s14.homogQuadFormQ (0 : Fin 1 → Fin 0 → Fin 0 → ℚ)
          (0 : Fin 1 → Fin 0 → ℚ) (0 : Fin 1 → ℚ) x z i = 0) ∧
        ((∑ p, x p ^ 2) - z ^ 2 = 0) := by
      rintro ⟨x, z, hne, -, h2⟩
      have hx : x = 0 := by
        funext i
        exact Fin.elim0 i
      have hz : z ≠ 0 := by
        rcases hne with h1 | h1
        · exact absurd hx h1
        · exact h1
      have hsum : (∑ p : Fin 0, x p ^ 2) = 0 := by simp
      rw [hsum] at h2
      have hz2 : z ^ 2 = 0 := by linarith
      have hz0 : z = 0 := by simpa using hz2
      exact hz hz0
    exact hnfeas (hcontra.mp hfeas)

end Sub.S3816s14
