import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3391s18

noncomputable def chiQ {K : Type} [Field K] [DecidableEq K] [Fintype K] (x : K) : ℤ :=
  if x = 0 then 0 else if IsSquare x then 1 else -1
noncomputable def sqrtQ {K : Type} [Field K] [DecidableEq K] [Fintype K] (u : K) : K :=
  if h : ∃ s : K, s ^ 2 = 1 - u ^ 2 ∧ chiQ s = 1 then Classical.choose h else 0
def fuQ {K : Type} [Field K] (u x : K) (n : ℕ) : K :=
  u * x ^ ((3 ^ n - 1) / 2 - 1) + x ^ (3 ^ n - 2)
def NSolQ {K : Type} [Field K] [DecidableEq K] [Fintype K] (u a b : K) (n : ℕ) : ℕ :=
  Fintype.card {x : K // fuQ u (x + a) n - fuQ u x n = b}
noncomputable def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] [Fintype K] (n : ℕ),
    0 < n → Odd n → Fintype.card K = 3 ^ n → CharP K 3 →
    ∀ (u a b : K),
      chiQ (u + 1) ≠ chiQ (u - 1) → u ≠ 0 → u ≠ 1 → u ≠ -1 → a ≠ 0 → b ≠ 0 →
      (NSolQ u a b n = 4 ↔
        chiQ ((u + 1) / (a * b)) = -1 ∧
        chiQ (1 - (u + 1) / (a * b)) = 1 ∧
        chiQ (1 - (u - 1) / (a * b)) = 1 ∧
        chiQ (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 1 ∧
        chiQ (-u ^ 2 - a * b - a * b * sqrtQ u) = 1)

end Audit.A3391s18
