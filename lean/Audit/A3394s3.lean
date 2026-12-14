import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s3

def claim_1 : Prop :=
  ∀ (m : ℕ) (hm : 0 < m) (n : ℕ) (hn : n = 2 * m),
  ∀ (p : ℕ) [Fact (Nat.Prime p)], Odd p →
  let q : ℕ := p ^ m
  ∀ (K : Type*) (_ : Field K) (_ : Fintype K) (_ : CharP K p),
  Fintype.card K = q ^ 2 →
  let Uq1 : Set K := {x : K | x ^ (q + 1) = 1}
  let subFq : Set K := {x : K | x ^ q = x}
  ∀ b : K, b ≠ 0 →
  (∃ x y : K, x ≠ y ∧ x ∈ Uq1 ∧ y ∈ Uq1 ∧ x ^ 2 + b * x + (b ^ (q - 1))⁻¹ = 0 ∧ y ^ 2 + b * y + (b ^ (q - 1))⁻¹ = 0) ↔
  let theta : K := (b ^ (q + 1) - 4) / b ^ (q + 1)
  ¬ ∃ y : K, y ≠ 0 ∧ y ∈ subFq ∧ y ^ 2 = theta

end Audit.A3394s3
