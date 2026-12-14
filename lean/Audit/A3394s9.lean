import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s9

def claim_1 : Prop :=
  ∀ (m k : ℕ), 0 < m → 0 < k →
  ∀ (p : ℕ) [Fact (Nat.Prime p)], Odd p →
  let q : ℕ := p ^ m
  Nat.gcd k (q + 1) = 1 →
  ∀ (K : Type*) (_ : Field K) (_ : Fintype K) (_ : CharP K p),
  Fintype.card K = q ^ 2 →
  let F : K → K := fun x => x ^ (k * (q - 1))
  let βF : K → K → ℕ := fun a b =>
    Set.ncard {(x, y) : K × K | x ≠ 0 ∧ y ≠ 0 ∧ F x - F y = b ∧ F (x + a) - F (y + a) = b}
  (q % 3 = 2 →
    Set.ncard {b : K | b ≠ 0 ∧ βF 1 b = 0} = (q ^ 2 - 1) / 2 + 2 * q - 6 ∧
    Set.ncard {b : K | b ≠ 0 ∧ βF 1 b = 2} = (q ^ 2 - 1) / 2 - 2 * q + 6 ∧
    ∀ i : ℕ, i ≠ 0 ∧ i ≠ 2 → Set.ncard {b : K | b ≠ 0 ∧ βF 1 b = i} = 0) ∧
  (q % 3 ≠ 2 →
    Set.ncard {b : K | b ≠ 0 ∧ βF 1 b = 0} = (q ^ 2 - 1) / 2 + 2 * (q - 1) ∧
    Set.ncard {b : K | b ≠ 0 ∧ βF 1 b = 2} = (q ^ 2 - 1) / 2 - 2 * (q - 1) ∧
    ∀ i : ℕ, i ≠ 0 ∧ i ≠ 2 → Set.ncard {b : K | b ≠ 0 ∧ βF 1 b = i} = 0)

end Audit.A3394s9
