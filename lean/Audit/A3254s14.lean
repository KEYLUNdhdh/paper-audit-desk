import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s14

def incidenceCount {α β : Type*}
    (P : Finset α) (L : Finset β) (rel : α → β → Prop)
    [DecidableRel rel] : Nat :=
  ∑ p ∈ P, (L.filter fun l => rel p l).card

def claim_1 : Prop :=
  ∀ (K : Type*) [Field K]
    (A B : Finset K) (L : Finset (K × K × K))
    (rel : K × K → K × K × K → Prop)
    (vertical : K × K × K → Prop)
    [DecidableRel rel] [DecidablePred vertical]
    (a b n : Nat),
    A.card = a ∧ B.card = b ∧ a ≤ b ∧
    a * b ^ 2 ≤ n ^ 3 ∧ L.card = n →
    ∀ p ∈ A.product B, ∀ l ∈ L, vertical l → rel p l →
      incidenceCount (A.product B) L rel ≤ a * n →
    ∀ p ∈ A.product B, ∀ l ∈ L, vertical l → rel p l →
      b ^ 2 > a * n →
      incidenceCount (A.product B) L rel ≤ a * n ∧
      (a * n : ℝ) ≤
        (a : ℝ) ^ (3 / 4 : ℝ) * (b : ℝ) ^ (1 / 2 : ℝ) *
        (n : ℝ) ^ (3 / 4 : ℝ)

end Audit.A3254s14
