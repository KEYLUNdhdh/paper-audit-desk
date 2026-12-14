import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3420s7

noncomputable def pochhammerTerm : ℂ → ℕ → ℂ
  | _, 0 => 1
  | a, n + 1 => pochhammerTerm a n * (a + (n : ℂ))
noncomputable def hyper2F1 (w : ℂ) : ℂ :=
  ∑' n : ℕ, pochhammerTerm (1 / 4 : ℂ) n * pochhammerTerm (-1 / 4 : ℂ) n / pochhammerTerm (1 : ℂ) n * (w ^ n / (Nat.factorial n : ℂ))
noncomputable def Pbcc (z : ℂ) : ℂ :=
  ((Real.pi : ℂ) ^ 3)⁻¹ * ∫ k1 in (0 : ℝ)..Real.pi, ∫ k2 in (0 : ℝ)..Real.pi, ∫ k3 in (0 : ℝ)..Real.pi, (1 - z * (Real.cos k1 : ℂ) * (Real.cos k2 : ℂ) * (Real.cos k3 : ℂ))⁻¹
def claim_1 : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 → Pbcc z = (hyper2F1 (z ^ 2)) ^ 2

end Audit.A3420s7
