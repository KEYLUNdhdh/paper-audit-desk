import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s14

noncomputable def quadFormQ {m n : ℕ} (A : Fin m → Fin n → Fin n → ℚ)
    (b : Fin m → Fin n → ℚ) (c : Fin m → ℚ) (x : Fin n → ℚ) (i : Fin m) : ℚ :=
  (∑ p, ∑ q, x p * A i p q * x q) + (∑ p, b i p * x p) + c i

noncomputable def homogQuadFormQ {m n : ℕ} (A : Fin m → Fin n → Fin n → ℚ)
    (b : Fin m → Fin n → ℚ) (c : Fin m → ℚ) (x : Fin n → ℚ) (z : ℚ) (i : Fin m) : ℚ :=
  (∑ p, ∑ q, x p * A i p q * x q) + (∑ p, b i p * x p) * z + c i * z ^ 2

noncomputable def quadFormR {m n : ℕ} (A : Fin m → Fin n → Fin n → ℝ)
    (b : Fin m → Fin n → ℝ) (c : Fin m → ℝ) (x : Fin n → ℝ) (i : Fin m) : ℝ :=
  (∑ p, ∑ q, x p * A i p q * x q) + (∑ p, b i p * x p) + c i

noncomputable def homogQuadFormR {m n : ℕ} (A : Fin m → Fin n → Fin n → ℝ)
    (b : Fin m → Fin n → ℝ) (c : Fin m → ℝ) (x : Fin n → ℝ) (z : ℝ) (i : Fin m) : ℝ :=
  (∑ p, ∑ q, x p * A i p q * x q) + (∑ p, b i p * x p) * z + c i * z ^ 2

noncomputable def claim_1 : Prop :=
  (∀ m n : ℕ, ∀ A : Fin m → Fin n → Fin n → ℚ, ∀ b : Fin m → Fin n → ℚ, ∀ c : Fin m → ℚ,
    ((∃ x : Fin n → ℚ, ∀ i, quadFormQ A b c x i = 0) ↔
     (∃ x : Fin n → ℚ, ∃ z : ℚ, (x ≠ 0 ∨ z ≠ 0) ∧
       (∀ i, homogQuadFormQ A b c x z i = 0) ∧ ((∑ p, x p ^ 2) - z ^ 2 = 0)))) ∧
  (∀ m n : ℕ, ∀ A : Fin m → Fin n → Fin n → ℝ, ∀ b : Fin m → Fin n → ℝ, ∀ c : Fin m → ℝ,
    ((∃ x : Fin n → ℝ, ∀ i, quadFormR A b c x i = 0) ↔
     (∃ x : Fin n → ℝ, ∃ z : ℝ, (x ≠ 0 ∨ z ≠ 0) ∧
       (∀ i, homogQuadFormR A b c x z i = 0) ∧ ((∑ p, x p ^ 2) - z ^ 2 = 0)))) ∧
  (∀ n : ℕ, ∀ x : Fin n → ℝ, (∑ p, x p ^ 2) = 0 → ∀ p, x p = 0) ∧
  (∀ n : ℕ, ∀ x : Fin n → ℚ, (∑ p, x p ^ 2) = 0 → ∀ p, x p = 0)

end Audit.A3816s14
