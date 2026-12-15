import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3825s8

noncomputable def mutualInfo (dI dO : ℕ) (N : Fin dI → Fin dO → ℝ) (q : Fin dI → ℝ) : ℝ :=
  ∑ x : Fin dI, ∑ y : Fin dO,
    q x * N x y * Real.logb 2 ((N x y) / (∑ x' : Fin dI, q x' * N x' y))

def claim_1 : Prop :=
  ∀ (dI dO : ℕ), 0 < dI → 0 < dO →
  ∀ (N : Fin dI → Fin dO → ℝ) (q : Fin dI → ℝ),
    (∀ x y, 0 ≤ N x y) →
    (∀ x, ∑ y, N x y = 1) →
    (∀ x, 0 ≤ q x) →
    (∑ x, q x = 1) →
    ∃ (K : ℕ → ℕ)
      (f : ∀ n, Fin (K n) → (Fin n → Fin dI) → (Fin n → Fin dO))
      (c : ∀ n, Fin (K n) → (Fin n → Fin dI) → ℕ),
      (∀ n, 0 < K n) ∧
      (∀ n (x : Fin n → Fin dI) (y : Fin n → Fin dO),
        ((Finset.univ.filter (fun ω => f n ω x = y)).card : ℝ) / (K n : ℝ)
          = ∏ i, N (x i) (y i)) ∧
      (∀ ε : ℝ, 0 < ε →
        Filter.Tendsto
          (fun n : ℕ =>
            ∑ ω : Fin (K n), ∑ x : Fin n → Fin dI,
              if (n : ℝ) * (mutualInfo dI dO N q + ε) < (c n ω x : ℝ) then
                (1 / (K n : ℝ)) * ∏ i, q (x i)
              else 0)
          Filter.atTop (nhds 0))

end Audit.A3825s8
