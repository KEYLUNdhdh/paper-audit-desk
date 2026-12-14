import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s5

noncomputable def wtOf {p : ℕ} {K : Type} [Field K] [Algebra (ZMod p) K] (Q : K → ZMod p) (b : K) : ℕ :=
  Nat.card {x : K // x ≠ 0 ∧ Q x = 0 ∧ Algebra.trace (ZMod p) K (b * x) ≠ 0}
def quadBent {p : ℕ} {K : Type} [Field K] [Algebra (ZMod p) K] (Q : K → ZMod p) : Prop :=
  Q 0 = 0 ∧
  (∀ (a : ZMod p) (x : K), Q ((algebraMap (ZMod p) K a) * x) = a ^ 2 * Q x) ∧
  (∀ x y z : K, Q (x + y + z) - Q (x + y) - Q z = (Q (x + z) - Q x - Q z) + (Q (y + z) - Q y - Q z)) ∧
  (∀ b : K, (∀ x : K, Q (x + b) - Q x - Q b = 0) → b = 0)
noncomputable def claim_1 : Prop :=
  ∀ (p m : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K],
    Nat.Prime p → Odd p → 0 < m → Fintype.card K = p ^ m → Module.finrank (ZMod p) K = m →
    ∀ (Q : K → ZMod p), quadBent Q →
    Odd m →
      Nat.card {x : K // x ≠ 0 ∧ Q x = 0} = p ^ (m - 1) - 1 ∧
      Function.Injective (fun b : K => fun x : {x : K // x ≠ 0 ∧ Q x = 0} => Algebra.trace (ZMod p) K (b * x.1)) ∧
      (∀ b : K, (wtOf Q b : ℤ) = 0 ∨ (wtOf Q b : ℤ) = (p - 1 : ℤ) * ((p : ℤ) ^ (m - 2) - (p : ℤ) ^ ((m - 3) / 2)) ∨ (wtOf Q b : ℤ) = (p - 1 : ℤ) * (p : ℤ) ^ (m - 2) ∨ (wtOf Q b : ℤ) = (p - 1 : ℤ) * ((p : ℤ) ^ (m - 2) + (p : ℤ) ^ ((m - 3) / 2))) ∧
      (Nat.card {b : K // (wtOf Q b : ℤ) = (p - 1 : ℤ) * ((p : ℤ) ^ (m - 2) - (p : ℤ) ^ ((m - 3) / 2))} : ℤ) = (((p - 1) / 2 * (p ^ (m - 1) + p ^ ((m - 1) / 2))) : ℤ) ∧
      (Nat.card {b : K // (wtOf Q b : ℤ) = (p - 1 : ℤ) * (p : ℤ) ^ (m - 2)} : ℤ) = ((p ^ (m - 1) - 1 : ℕ) : ℤ) ∧
      (Nat.card {b : K // (wtOf Q b : ℤ) = (p - 1 : ℤ) * ((p : ℤ) ^ (m - 2) + (p : ℤ) ^ ((m - 3) / 2))} : ℤ) = (((p - 1) / 2 * (p ^ (m - 1) - p ^ ((m - 1) / 2))) : ℤ)

end Audit.A3140s5
