import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s21

noncomputable def trsum7 {K : Type} [Field K] (p m : ℕ) (x : K) : K := ∑ i ∈ Finset.range m, x ^ (p ^ i)
noncomputable def wgt7 {K : Type} [Field K] (Q : K → K) (S : K → Prop) (b : K) : ℕ := Nat.card {d : {x : K // S x} // trsum7 5 4 (b * d.val) ≠ 0}
noncomputable def cnt7 {K : Type} [Field K] (Q : K → K) (S : K → Prop) (w : ℕ) : ℕ := Nat.card {b : K // wgt7 Q S b = w}
noncomputable def claim_1 : Prop :=
∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 5) K], Nat.card K = 5 ^ 4 → Module.finrank (ZMod 5) K = 4 →
let Q : K → K := fun x => trsum7 5 4 (x ^ (5 ^ 2 + 1));
Nat.card {x : K // x ≠ 0 ∧ Q x = 0} = 104 ∧ Module.finrank (ZMod 5) K = 4 ∧ (∀ b, b ≠ 0 → 80 ≤ Nat.card {d : {x : K // x ≠ 0 ∧ Q x = 0} // trsum7 5 4 (b * d.val) ≠ 0}) →
∃ S : K → Prop, (∀ z, S z → z ≠ 0 ∧ Q z = 0) ∧
(∀ x, x ≠ 0 ∧ Q x = 0 → ∃! z : K, S z ∧ ∃ y : ZMod 5, y ≠ 0 ∧ x = algebraMap (ZMod 5) K y * z) ∧
Nat.card {z : K // S z} = 26 ∧ Module.finrank (ZMod 5) K = 4 ∧ (∀ b, b ≠ 0 → 20 ≤ wgt7 Q S b) ∧ (∃ b, wgt7 Q S b = 20) ∧
Function.Injective (fun b (d : {x : K // S x}) => trsum7 5 4 (b * d.val)) ∧
cnt7 Q S 0 = 1 ∧ cnt7 Q S 20 = 520 ∧ cnt7 Q S 25 = 104 ∧ (∀ w, w ≠ 0 → w ≠ 20 → w ≠ 25 → cnt7 Q S w = 0)

end Audit.A3140s21
