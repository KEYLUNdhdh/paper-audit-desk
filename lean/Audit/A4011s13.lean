import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4011s13

open Filter Finset MeasureTheory
open scoped Topology

noncomputable def removePole (a r n j : ℕ) (t : ℝ) : ℝ :=
  (n.factorial:ℝ)^(a-2*r) *
    (∏ h ∈ range (r*n), (t-(r:ℝ)*n+1+h)*(t+n+2+h)) /
      (∏ h ∈ (range (n+1)).erase j, (t+1+h))^a

noncomputable def residueC (a r n i j : ℕ) : ℝ :=
  iteratedDeriv (a-i) (removePole a r n j) (-(j:ℝ)-1) / (a-i).factorial

noncomputable def coeffOne (a r n i : ℕ) : ℝ :=
  if i = 0 then
    -(∑ h ∈ Icc 1 a, ∑ j ∈ Icc 1 n,
      residueC a r n h j * ∑ k ∈ range j, 1/((k:ℝ)+1)^h)
  else ∑ j ∈ range (n+1), residueC a r n i j

def sharedDen (n : ℕ) : ℕ :=
  (Icc 1 n).lcm id

def claim_1 : Prop :=
  ∀ a r n : ℕ, 1 ≤ r → 2*r < a → ∀ i : ℕ, i ≤ a →
    ∃ b : ℤ, (sharedDen n : ℝ)^(a-i) * coeffOne a r n i = (b:ℝ)

end Audit.A4011s13
