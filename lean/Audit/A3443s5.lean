import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s5

def CycloClass {K : Type*} [Field K] (α : K) (N i : ℕ) : Set K :=
  {x | ∃ t : ℕ, x = α ^ i * (α ^ N) ^ t}

noncomputable def cycloNum {K : Type*} [Field K] (α : K) (N i j : ℕ) : ℕ :=
  Set.ncard (((fun x : K => x + 1) '' CycloClass α N i) ∩ CycloClass α N j)

def claim_1 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] (p s m q n N k : ℕ) (α : K),
    Nat.Prime p → 0 < s → 0 < m → 1 < n → 1 < N →
    q = p ^ s → Fintype.card K = q ^ m → CharP K p →
    (∀ x : K, x ≠ 0 → ∃ i : ℕ, α ^ i = x) →
    q ^ m - 1 = n * N → k < N →
    (∑ u ∈ Finset.range N, cycloNum α N u ((u + k) % N)) =
      if k = 0 then n - 1 else n

end Audit.A3443s5
