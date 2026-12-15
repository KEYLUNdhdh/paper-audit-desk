import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s20

noncomputable def trsum6 {K : Type} [Field K] (p m : ℕ) (x : K) : K := ∑ i ∈ Finset.range m, x ^ (p ^ i)
noncomputable def wgt6 {K : Type} [Field K] (Q : K → K) (S : K → Prop) (b : K) : ℕ := Nat.card {d : {x : K // S x} // trsum6 3 4 (b * d.val) ≠ 0}
noncomputable def cnt6 {K : Type} [Field K] (Q : K → K) (S : K → Prop) (w : ℕ) : ℕ := Nat.card {b : K // wgt6 Q S b = w}
noncomputable def claim_1 : Prop :=
∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 3) K], Nat.card K = 3 ^ 4 → Module.finrank (ZMod 3) K = 4 →
let Q : K → K := fun x => trsum6 3 4 (x ^ (3 ^ 2 + 1));
Nat.card {x : K // x ≠ 0 ∧ Q x = 0} = 20 ∧ Module.finrank (ZMod 3) K = 4 ∧ (∀ b, b ≠ 0 → 12 ≤ Nat.card {d : {x : K // x ≠ 0 ∧ Q x = 0} // trsum6 3 4 (b * d.val) ≠ 0}) →
∃ S : K → Prop, (∀ z, S z → z ≠ 0 ∧ Q z = 0) ∧
(∀ x, x ≠ 0 ∧ Q x = 0 → ∃! z : K, S z ∧ ∃ y : ZMod 3, y ≠ 0 ∧ x = algebraMap (ZMod 3) K y * z) ∧
Nat.card {z : K // S z} = 10 ∧ Module.finrank (ZMod 3) K = 4 ∧ (∀ b, b ≠ 0 → 6 ≤ wgt6 Q S b) ∧ (∃ b, wgt6 Q S b = 6) ∧
Function.Injective (fun b (d : {x : K // S x}) => trsum6 3 4 (b * d.val)) ∧
cnt6 Q S 0 = 1 ∧ cnt6 Q S 6 = 60 ∧ cnt6 Q S 9 = 20 ∧ (∀ w, w ≠ 0 → w ≠ 6 → w ≠ 9 → cnt6 Q S w = 0)

end Audit.A3140s20
