import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s51

noncomputable def lehmerEulerSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => if 3 ∣ n then ((Nat.factorial n : ℚ))⁻¹ else 0

noncomputable def lehmerEuler : ℕ → ℚ :=
  fun n => (Nat.factorial n : ℚ) * PowerSeries.coeff n (lehmerEulerSeries⁻¹)

def compositionSum (n k : ℕ) : ℚ :=
  ∑ f ∈ Finset.filter (fun f => ∑ i : Fin k, f i = n)
      (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 n),
    ∏ i : Fin k, ((Nat.factorial (3 * f i) : ℚ))⁻¹

def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    lehmerEuler (3 * n) =
      (Nat.factorial (3 * n) : ℚ) *
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ k * compositionSum n k

end Audit.A3306s51
