import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s71

def IsRS (α : Type) [Field α] {n : ℕ} (xs : Fin n → α) (k : ℕ) (c : Fin n → α) : Prop :=
  ∃ f : Polynomial α, f.natDegree < k ∧ ∀ i, Polynomial.eval (xs i) f = c i
def hammingDist (α : Type) [DecidableEq α] {n : ℕ} (c1 c2 : Fin n → α) : ℕ :=
  Finset.card (Finset.univ.filter (fun i => c1 i ≠ c2 i))
def claim_1 : Prop :=
  ∀ (α : Type) [Field α] [DecidableEq α] (p q n k : ℕ) (xs : Fin n → α),
    p.Prime → CharP α p → q = p → 0 < n → Finset.card (Finset.univ.image xs) = n →
    Function.Injective xs → 1 ≤ k → k ≤ n →
    (∀ c1 c2 : Fin n → α, IsRS α xs k c1 → IsRS α xs k c2 → c1 ≠ c2 → n - k + 1 ≤ hammingDist α c1 c2) ∧
    (∃ c1 c2 : Fin n → α, IsRS α xs k c1 ∧ IsRS α xs k c2 ∧ c1 ≠ c2 ∧ hammingDist α c1 c2 = n - k + 1)

end Audit.A3348s71
