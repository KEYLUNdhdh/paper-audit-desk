import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s4

def claim_1 : Prop :=
  ∀ (m k : ℕ), 0 < m → 0 < k →
  let q : ℕ := 2 ^ m
  Nat.gcd k (q + 1) = 1 →
  ∀ (K : Type*) (_ : Field K) (_ : Fintype K) (_ : CharP K 2),
  Fintype.card K = q ^ 2 →
  let F : K → K := fun x => x ^ (k * (q - 1))
  let δF : K → K → ℕ := fun a b => Set.ncard {x : K | F (x + a) - F x = b}
  let subFq : Set K := {x : K | x ^ q = x}
  (∀ b : K, b ∉ subFq → δF 1 b ≤ 2) ∧
  (∃ b : K, b ∉ subFq ∧ δF 1 b = 2) ∧
  ((Even m →
    Set.ncard {b : K | δF 1 b = 0} = 2 ^ (2 * m - 1) + 2 ^ (m - 1) - 2 ∧
    Set.ncard {b : K | δF 1 b = 2} = 2 ^ (2 * m - 1) - 2 ^ (m - 1) + 1 ∧
    Set.ncard {b : K | δF 1 b = 2 ^ m - 2} = 1 ∧
    ∀ i : ℕ, i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 2 ^ m - 2 → Set.ncard {b : K | δF 1 b = i} = 0) ∧
   (¬ Even m →
    Set.ncard {b : K | δF 1 b = 0} = 2 ^ (2 * m - 1) + 2 ^ (m - 1) - 1 ∧
    Set.ncard {b : K | δF 1 b = 2} = 2 ^ (2 * m - 1) - 2 ^ (m - 1) - 1 ∧
    Set.ncard {b : K | δF 1 b = 4} = 1 ∧
    Set.ncard {b : K | δF 1 b = 2 ^ m - 2} = 1 ∧
    ∀ i : ℕ, i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 2 ^ m - 2 → Set.ncard {b : K | δF 1 b = i} = 0))

end Audit.A3394s4
