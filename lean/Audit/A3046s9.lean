import Mathlib

set_option autoImplicit false

namespace Audit.A3046s9

def claim_1 : Prop :=
∀ (q : ℕ) (η : ℝ) (r k : ℕ) (a : Fin q → ℕ) (c : Fin r → ℕ),
1 ≤ q → q ≤ 3 → 0 ≤ η → η < 1 → η * (r : ℝ) = (k : ℝ) →
(∀ j : Fin r, c j = 0 ∨ c j = 1 ∨ c j = 2) →
(∀ i j : Fin r, i ≤ j → c j ≤ c i) →
(∀ i j : Fin r, c i ≤ c j + 1) →
((∑ i : Fin q, (a i : ℝ)) + (∑ j : Fin r, (c j : ℝ)) = 2 * (1 + η) * (r : ℝ)) →
(∀ i : Fin q, i.val < 2 → 31 * (r : ℝ) / 60 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ (r : ℝ)) →
(∀ i : Fin q, i.val = 2 → 31 * (r : ℝ) / 60 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ 31 * (r : ℝ) / 30) →
∃ aij : Fin q → Fin r → ℕ,
(∀ i : Fin q, ∀ j : Fin r, aij i j = 0 ∨ aij i j = 1 ∨ aij i j = 2) ∧
(∀ i : Fin q, (∑ j : Fin r, aij i j) = a i) ∧
(∀ j : Fin r, j.val + 1 ≤ k → c j + (∑ i : Fin q, aij i j) = 4) ∧
(∀ j : Fin r, k < j.val + 1 → c j + (∑ i : Fin q, aij i j) = 2) ∧
(∀ j : Fin r, 2 - c j ≤ (Finset.univ.filter (fun i : Fin q => aij i j = 1)).card)

end Audit.A3046s9
