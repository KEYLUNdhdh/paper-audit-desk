import Audit.A4011
import Audit.A4011s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4045

open Audit.A4011 Audit.A4011s10
open scoped Classical Topology
open Filter Finset

theorem same_series (a r n : ℕ) (z : ℂ) : rivoalSeries a r n z = valueS a r n z := by
  unfold rivoalSeries valueS
  refine tsum_congr fun i => ?_
  simp [rivoalTerm,rivoalRational,rivoalNumerator,rising,summandS,rfP,mul_assoc]

theorem same_cube (a : ℕ) :
    rivoalCube a = Set.Icc (0 : Fin (a+1) → ℝ) (fun _ => 1) := by
  ext x
  simp only [rivoalCube,Set.mem_pi,Set.mem_univ,forall_const,Set.mem_Icc,Pi.le_def,
    Pi.zero_apply,forall_and]

theorem factor (r n : ℕ) (z : ℂ) :
    (((2*r+1)*n+1).factorial:ℂ) /
      ((n.factorial:ℂ) ^ (2*r+1) * z ^ (-(r+1:ℤ)*n-2)) =
    (((2*r+1)*n+1).factorial:ℂ) / (n.factorial:ℂ) ^ (2*r+1) * z^((r+1)*n+2) := by
  rw [show -(r+1:ℤ)*n-2 = -(((r+1)*n+2 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg,zpow_natCast,← div_div,div_inv_eq_mul]

theorem solution : Audit.A4011.claim_10 ↔ Audit.A4011s10.claim_1 := by
  constructor
  · intro h a r n h₁ h₂ z hz
    have t := h a r n z ⟨h₁,h₂⟩ hz
    rw [same_series,same_cube,factor] at t
    exact t
  · rintro h a r n z ⟨h₁,h₂⟩ hz
    rw [same_series,same_cube,factor]
    exact h a r n h₁ h₂ z hz

end Sub.S4045
