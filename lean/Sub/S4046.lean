import Audit.A4011
import Audit.A4011s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4046

open Audit.A4011 Audit.A4011s11
open scoped Classical Topology
open Filter Finset

theorem same_series (a r n : ℕ) (z : ℂ) : rivoalSeries a r n z = valueS a r n z := by
  unfold rivoalSeries valueS
  refine tsum_congr fun i => ?_
  simp [rivoalTerm,rivoalRational,rivoalNumerator,rising,summandS,rfP,mul_assoc]

theorem solution : Audit.A4011.claim_11 ↔ Audit.A4011s11.claim_1 := by
  constructor
  · intro h a r h₁ h₂
    simpa only [same_series,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,mul_assoc] using
      h a r ⟨h₁,h₂⟩
  · rintro h a r ⟨h₁,h₂⟩
    simpa only [same_series,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,mul_assoc] using
      h a r h₁ h₂

end Sub.S4046
