import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4011s11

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

def claim_1 : Prop :=
  ∀ a r : ℕ, 1 ≤ r → 2*r < a →
    ∃ s : ℝ,
      Tendsto (fun n : ℕ => ‖valueS a r n 1‖ ^ (1 / (n:ℝ))) atTop (𝓝 s) ∧
      s ≤ ((2*r+1:ℕ):ℝ)^(2*r+1) *
        (((r*a+r:ℕ):ℝ)^(r*a+r) * ((a-2*r:ℕ):ℝ)^(a-2*r)) /
        ((r*a+a-r:ℕ):ℝ)^(r*a+a-r)

end Audit.A4011s11
