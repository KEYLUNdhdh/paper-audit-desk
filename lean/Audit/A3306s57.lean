import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s57

def auxSeries : PowerSeries ℚ := PowerSeries.mk fun n => if 3 ∣ n then (Nat.factorial n : ℚ)⁻¹ else 0
def expGen (W : ℕ → ℚ) : PowerSeries ℚ := PowerSeries.mk fun n => W n / (Nat.factorial n : ℚ)
def detMat (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := fun i j => if j.val = i.val + 1 then 1 else if j.val ≤ i.val then (Nat.factorial (3 * (i.val - j.val + 1)) : ℚ)⁻¹ else 0
def claim_1 : Prop := ∀ W : ℕ → ℚ, expGen W * auxSeries = 1 → ∀ n : ℕ, 1 ≤ n → W (3 * n) = (-1) ^ n * (Nat.factorial (3 * n) : ℚ) * Matrix.det (detMat n)

end Audit.A3306s57
