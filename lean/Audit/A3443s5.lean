import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s5

def inCyc {F : Type} [Field F] (α : F) (N i : ℕ) (x : F) : Prop :=
  x ≠ 0 ∧ ∃ k : ℕ, x = α ^ i * (α ^ N) ^ k

noncomputable def cycNum {F : Type} [Field F] (α : F) (N i j : ℕ) : ℕ :=
  Nat.card {x : F // inCyc α N i (x - 1) ∧ inCyc α N j x}

open scoped Classical in
noncomputable def claim_1 : Prop :=
  ∀ (p s m n N k q r : ℕ) (F : Type) [Field F] [Fintype F] (α : F),
    p.Prime → 0 < s → 0 < m → 0 < n → 0 < N → q = p ^ s → r = q ^ m →
    r - 1 = n * N → Nat.card F = r → IsPrimitiveRoot α (r - 1) →
    (∑ u ∈ Finset.range N, cycNum α N u (u + k)) = if k = 0 then n - 1 else n

end Audit.A3443s5
