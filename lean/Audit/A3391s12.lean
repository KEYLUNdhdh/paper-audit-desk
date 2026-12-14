import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3391s12

noncomputable def chiQ {K : Type} [Field K] [DecidableEq K] [Fintype K] (x : K) : ℤ :=
  if x = 0 then 0 else if IsSquare x then 1 else -1
def fuQ {K : Type} [Field K] (u x : K) (n : ℕ) : K :=
  u * x ^ ((3 ^ n - 1) / 2 - 1) + x ^ (3 ^ n - 2)
def N1Q {K : Type} [Field K] [DecidableEq K] [Fintype K] (u a b : K) (n : ℕ) : ℕ :=
  Fintype.card {x : K // (x = 0 ∨ x = -a) ∧ fuQ u (x + a) n - fuQ u x n = b}
def N2Q {K : Type} [Field K] [DecidableEq K] [Fintype K] (u a b : K) (n : ℕ) : ℕ :=
  Fintype.card {x : K // x ≠ 0 ∧ x ≠ -a ∧ fuQ u (x + a) n - fuQ u x n = b}
noncomputable def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] [Fintype K] (n : ℕ),
    0 < n → Odd n → Fintype.card K = 3 ^ n → CharP K 3 →
    ∀ (u a b : K), a ≠ 0 →
      ((u = 0 ∧ b = a⁻¹) → N1Q u a b n = 2) ∧
      ((u ≠ 0 ∧ (b = a⁻¹ * (1 + u * chiQ a) ∨ b = a⁻¹ * (1 - u * chiQ a))) →
        N1Q u a b n = 1) ∧
      ((¬(u = 0 ∧ b = a⁻¹) ∧
        ¬(u ≠ 0 ∧ (b = a⁻¹ * (1 + u * chiQ a) ∨ b = a⁻¹ * (1 - u * chiQ a)))) →
        N1Q u a b n = 0) ∧
      ((b = 0 ∧ (u = 1 ∨ u = -1)) → N2Q u a b n = (3 ^ n - 3) / 4) ∧
      ((b = 0 ∧ chiQ (u + 1) ≠ chiQ (u - 1) ∧ u ≠ 1 ∧ u ≠ -1) →
        N2Q u a b n = 0)

end Audit.A3391s12
