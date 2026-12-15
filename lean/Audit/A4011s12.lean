import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4011s12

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

def claim_1 : Prop :=
  ∀ a r : ℕ, 1 ≤ r → 2*r < a → ∀ i : ℕ, i ≤ a →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      |coeffOne a r n i| ^ (1 / (n:ℝ)) ≤
        (2:ℝ)^(a-2*r) * ((2*r+1:ℕ):ℝ)^(2*r+1) + ε

end Audit.A4011s12
