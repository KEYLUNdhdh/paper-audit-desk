import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s12

noncomputable def trsum2 {K : Type} [Field K] (p m : ℕ) (x : K) : K := ∑ i ∈ Finset.range m, x ^ (p ^ i)
noncomputable def wgt2 {K : Type} [Field K] (Q : K → K) (b : K) : ℕ := Nat.card {d : {x : K // x ≠ 0 ∧ Q x = 0} // trsum2 3 4 (b * d.val) ≠ 0}
noncomputable def cnt2 {K : Type} [Field K] (Q : K → K) (w : ℕ) : ℕ := Nat.card {b : K // wgt2 Q b = w}
noncomputable def claim_1 : Prop :=
∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 3) K], Nat.card K = 3 ^ 4 → Module.finrank (ZMod 3) K = 4 →
let Q : K → K := fun x => trsum2 3 4 (x ^ (3 ^ 2 + 1));
Nat.card {x : K // x ≠ 0 ∧ Q x = 0} = 20 ∧ Module.finrank (ZMod 3) K = 4 ∧ (∀ b, b ≠ 0 → 12 ≤ wgt2 Q b) ∧ (∃ b, wgt2 Q b = 12) ∧
Function.Injective (fun b (d : {x : K // x ≠ 0 ∧ Q x = 0}) => trsum2 3 4 (b * d.val)) ∧
cnt2 Q 0 = 1 ∧ cnt2 Q 12 = 60 ∧ cnt2 Q 18 = 20 ∧ (∀ w, w ≠ 0 → w ≠ 12 → w ≠ 18 → cnt2 Q w = 0)

end Audit.A3140s12
