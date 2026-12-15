import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3919s12

def claim_1 : Prop :=
  ∀ (m n : ℕ) (_hm : 0 < m) (_hn : 0 < n) (lam : ℕ → ℕ → ℝ),
    (∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 n, 0 < lam i j) →
    ∀ l : ℕ,
      ((∏ i ∈ Finset.Icc 1 m, (∏ j ∈ Finset.Icc 1 n, (∑ k ∈ Finset.Icc 1 n, lam i k) ^ (lam i j)) / (∏ j ∈ Finset.Icc 1 n, (lam i j) ^ (lam i j))) *
        (∏ j ∈ Finset.Icc 1 n, (∏ i ∈ Finset.Icc 1 m, (∑ k ∈ Finset.Icc 1 m, lam k j) ^ (lam j l)) / (∏ i ∈ Finset.Icc 1 m, (lam i j) ^ (lam i j)))) =
      ((∏ i ∈ Finset.Icc 1 m, ∏ j ∈ Finset.Icc 1 n, ((∑ k ∈ Finset.Icc 1 n, lam i k) / (lam i j)) ^ (lam i j)) *
        (∏ j ∈ Finset.Icc 1 n, ∏ i ∈ Finset.Icc 1 m, ((∑ k ∈ Finset.Icc 1 m, lam k j) / (lam i j)) ^ (lam j l)))

end Audit.A3919s12
