import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s2

noncomputable def claim_1 : Prop :=
∀ (p m : ℕ) [Fact p.Prime], Odd p → 0 < m →
∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K] [Module.Free (ZMod p) K],
Nat.card K = p ^ m → Module.finrank (ZMod p) K = m →
∀ (Q : K → ZMod p),
Nat.card {y : K // ∀ x, Q (x + y) - Q x - Q y = 0} = p ^ (m - m) →
∀ lam : K, ‖∑ x : K, (Complex.exp (2 * Real.pi * Complex.I / p)) ^ (Q x - Algebra.trace (ZMod p) K (lam * x)).val‖ = (p : ℝ) ^ (m / 2)

end Audit.A3140s2
