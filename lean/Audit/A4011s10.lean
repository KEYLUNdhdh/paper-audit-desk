import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4011s10

open Filter Finset MeasureTheory
open scoped Topology

noncomputable def rfP (x : ℂ) (m : ℕ) : ℂ :=
  ∏ j ∈ range m, (x + (j:ℂ))

noncomputable def summandS (a r n k : ℕ) : ℂ :=
  (n.factorial:ℂ)^(a-2*r) *
    (rfP ((k:ℂ) - (r:ℂ)*n + 1) (r*n) * rfP ((k:ℂ)+n+2) (r*n)) /
    (rfP ((k:ℂ)+1) (n+1)) ^ a

noncomputable def valueS (a r n : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, summandS a r n k * (z⁻¹)^k

noncomputable def cubeTerm (a r n : ℕ) (z : ℂ) (x : Fin (a+1) → ℝ) : ℂ :=
  let v := z - ∏ j, (x j : ℂ)
  ((∏ j, (x j:ℂ)^r * (1-(x j:ℂ))) / v^(2*r+1))^n / v^2

def claim_1 : Prop :=
  ∀ a r n : ℕ, 1 ≤ r → 2*r < a → ∀ z : ℂ, 1 ≤ ‖z‖ →
    valueS a r n z =
      (((2*r+1)*n+1).factorial:ℂ) / (n.factorial:ℂ)^(2*r+1) *
      z^((r+1)*n+2) *
      ∫ x in Set.Icc (0 : Fin (a+1) → ℝ) (fun _ => 1), cubeTerm a r n z x

end Audit.A4011s10
