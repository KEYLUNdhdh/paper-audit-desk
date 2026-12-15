import Mathlib
import Audit.A3311
import Audit.A3311s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3311s8

theorem solution : Audit.A3311.claim_8 ↔ Audit.A3311s8.claim_1 := by
  have h8 : Audit.A3311.claim_8 := by
    intro x y hx hy
    constructor
    · simp [Audit.A3311.chiXB, Audit.A3311.S23B] <;>
        field_simp <;> ring
    · simp [Audit.A3311.chiYB, Audit.A3311.S23B] <;>
        field_simp <;> ring
  have h1 : Audit.A3311s8.claim_1 := by
    intro x y hx hy
    have hne : ¬ (x = 0 ∨ y = 0) := not_or.mpr ⟨hx, hy⟩
    have hc : Audit.A3311s8.chi x y =
        1 / x + 1 / y + x + y + x / y := by
      simp [Audit.A3311s8.chi, hne]
    have hxeq : x ^ 2 * y * Audit.A3311s8.chiX x y =
        Audit.A3311s8.numeratorX x y := by
      simp [Audit.A3311s8.chiX, Audit.A3311s8.numeratorX, hne] <;>
        field_simp <;> ring
    have hyeq : y ^ 2 * Audit.A3311s8.chiY x y =
        Audit.A3311s8.numeratorY x y := by
      simp [Audit.A3311s8.chiY, Audit.A3311s8.numeratorY, hne] <;>
        field_simp <;> ring
    exact ⟨hc, hxeq, rfl, hyeq, rfl⟩
  exact ⟨fun _ => h1, fun _ => h8⟩

end Sub.S3311s8
