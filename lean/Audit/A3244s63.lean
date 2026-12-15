import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3244s63

noncomputable def lehmerBase (r : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => if r ∣ n then (Nat.factorial n : ℂ)⁻¹ else 0

noncomputable def lehmerGen (r α n : ℕ) : ℂ :=
  (Nat.factorial n : ℂ) * PowerSeries.coeff n ((Ring.inverse (lehmerBase r)) ^ α)

noncomputable def lehmerW (n : ℕ) : ℂ :=
  (Nat.factorial n : ℂ) * PowerSeries.coeff n (Ring.inverse (lehmerBase 3))

def claim_1 : Prop := ∀ n : ℕ, lehmerW n = lehmerGen 1 1 n

end Audit.A3244s63
