import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s7

def claim_1 : Prop :=
  ∀ (m k : ℕ), 0 < m → 0 < k →
  ∀ (p : ℕ) [Fact (Nat.Prime p)], Odd p →
  let q : ℕ := p ^ m
  Nat.gcd k (q + 1) = 1 →
  ∀ (K : Type*) (_ : Field K) (_ : Fintype K) (_ : CharP K p),
  Fintype.card K = q ^ 2 →
  let F : K → K := fun x => x ^ (k * (q - 1))
  let δF : K → K → ℕ := fun a b => Set.ncard {x : K | F (x + a) - F x = b}
  let subFq : Set K := {x : K | x ^ q = x}
  (∀ b : K, b ∉ subFq → δF 1 b ≤ 2) ∧
  (∃ b : K, b ∉ subFq ∧ δF 1 b = 2) ∧
  ((q % 3 = 2 →
    Set.ncard {b : K | δF 1 b = 0} = (q ^ 2 - 1) / 2 - (q - 1) ∧
    Set.ncard {b : K | δF 1 b = 1} = 3 * (q - 1) ∧
    Set.ncard {b : K | δF 1 b = 2} = (q ^ 2 - 1) / 2 - 2 * q ∧
    Set.ncard {b : K | δF 1 b = 3} = 2 ∧
    Set.ncard {b : K | δF 1 b = q - 2} = 1 ∧
    ∀ i : ℕ, i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ q - 2 → Set.ncard {b : K | δF 1 b = i} = 0) ∧
   (q % 3 ≠ 2 →
    Set.ncard {b : K | δF 1 b = 0} = (q ^ 2 - 1) / 2 - (q + 1) ∧
    Set.ncard {b : K | δF 1 b = 1} = 3 * q - 1 ∧
    Set.ncard {b : K | δF 1 b = 2} = (q ^ 2 - 1) / 2 - 2 * (q - 1) ∧
    Set.ncard {b : K | δF 1 b = q - 2} = 1 ∧
    ∀ i : ℕ, i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ q - 2 → Set.ncard {b : K | δF 1 b = i} = 0))

end Audit.A3394s7
