import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s17

noncomputable def trsum4 {K : Type} [Field K] (p m : ℕ) (x : K) : K := ∑ i ∈ Finset.range m, x ^ (p ^ i)
noncomputable def wgt4 {K : Type} [Field K] (Q : K → K) (b : K) : ℕ := Nat.card {d : {x : K // x ≠ 0 ∧ Q x = 0} // trsum4 3 5 (b * d.val) ≠ 0}
noncomputable def cnt4 {K : Type} [Field K] (Q : K → K) (w : ℕ) : ℕ := Nat.card {b : K // wgt4 Q b = w}
noncomputable def claim_1 : Prop :=
∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 3) K] [Module.Free (ZMod 3) K], Nat.card K = 3 ^ 5 → Module.finrank (ZMod 3) K = 5 →
let Q : K → K := fun x => trsum4 3 5 (x ^ 2 + 2 * x ^ (3 + 1) + x ^ (3 ^ 2 + 1));
(∀ lam : K, ‖∑ x : K, (Complex.exp (2 * Real.pi * Complex.I / 3)) ^ (Algebra.trace (ZMod 3) K (lam * (x ^ 2 + 2 * x ^ (3 + 1) + x ^ (3 ^ 2 + 1)))).val‖ = (3 : ℝ) ^ ((5 : ℝ) / 2)) →
Nat.card {x : K // x ≠ 0 ∧ Q x = 0} = 80 ∧ Module.finrank (ZMod 3) K = 5 ∧ (∀ b, b ≠ 0 → 48 ≤ wgt4 Q b) ∧ (∃ b, wgt4 Q b = 48) ∧
Function.Injective (fun b (d : {x : K // x ≠ 0 ∧ Q x = 0}) => trsum4 3 5 (b * d.val)) ∧
cnt4 Q 0 = 1 ∧ cnt4 Q 48 = 90 ∧ cnt4 Q 54 = 80 ∧ cnt4 Q 60 = 72 ∧ (∀ w, w ≠ 0 → w ≠ 48 → w ≠ 54 → w ≠ 60 → cnt4 Q w = 0)

end Audit.A3140s17
