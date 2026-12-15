import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4011s4

open Filter Finset MeasureTheory
open scoped Topology

noncomputable def nikL (i : ℕ) (w : ℂ) : ℂ :=
  ∑' k : ℕ, w^k / ((k:ℂ)+1)^i

def claim_1 : Prop :=
  ∀ (a : ℕ), 1 ≤ a → ∀ p q : ℤ,
    |p|^a * (4*(a:ℤ))^(a*(a-1)) < |q| →
      LinearIndependent ℚ (fun j : Fin (a+1) =>
        if j.val = 0 then (1:ℂ) else nikL j.val ((p:ℂ)/q))

end Audit.A4011s4
