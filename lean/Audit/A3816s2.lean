import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s2

open Finset
def graphEqs (a b c d w : ℕ → ℝ) (u : ℝ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ 4 →
    a i * c i - b i * d i - u ^ 2 = 0 ∧
    b i * c i + a i * d i = 0 ∧
    c i * u - a i ^ 2 + b i ^ 2 = 0 ∧
    d i * u - 2 * a i * b i = 0 ∧
    a i * u - c i ^ 2 + d i ^ 2 = 0 ∧
    b i * u - 2 * d i * c i = 0) ∧
  a 1 ^ 2 - b 1 ^ 2 + a 1 * a 3 - b 1 * b 3 + a 3 ^ 2 - b 3 ^ 2 = 0 ∧
  a 1 ^ 2 - b 1 ^ 2 + a 1 * a 4 - b 1 * b 4 + a 4 ^ 2 - b 4 ^ 2 = 0 ∧
  a 1 ^ 2 - b 1 ^ 2 + a 1 * a 2 - b 1 * b 2 + a 2 ^ 2 - b 2 ^ 2 = 0 ∧
  a 2 ^ 2 - b 2 ^ 2 + a 2 * a 3 - b 2 * b 3 + a 3 ^ 2 - b 3 ^ 2 = 0 ∧
  2 * a 1 * b 1 + a 1 * b 2 + a 2 * b 1 + 2 * a 2 * b 2 = 0 ∧
  2 * a 2 * b 2 + a 2 * b 3 + a 3 * b 2 + 2 * a 3 * b 3 = 0 ∧
  2 * a 1 * b 1 + a 1 * b 3 + a 2 * b 1 + 2 * a 3 * b 3 = 0 ∧
  2 * a 1 * b 1 + a 1 * b 4 + a 4 * b 1 + 2 * a 4 * b 4 = 0 ∧
  2 * a 3 * b 3 + a 3 * b 4 + a 4 * b 3 + 2 * a 4 * b 4 = 0 ∧
  (∑ i ∈ Icc 1 18, (w i) ^ 2) = 0
def nonzeroSol (a b c d w : ℕ → ℝ) (u : ℝ) : Prop :=
  ¬ ((∀ i, 1 ≤ i → i ≤ 4 → a i = 0 ∧ b i = 0 ∧ c i = 0 ∧ d i = 0) ∧ u = 0 ∧
    ∀ i, 1 ≤ i → i ≤ 18 → w i = 0)
def edgesG : Fin 4 → Fin 4 → Prop :=
  fun i j => (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 3) ∨
    (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
def colorableG : Prop :=
  ∃ col : Fin 4 → Fin 3, ∀ i j, edgesG i j → col i ≠ col j
def claim_1 : Prop :=
  colorableG ∧
  (∃ a b c d w : ℕ → ℝ, ∃ u : ℝ, graphEqs a b c d w u ∧
    nonzeroSol a b c d w u ∧ u = 1 ∧ (∀ i, 1 ≤ i → i ≤ 18 → w i = 0)) ∧
  (∀ a b c d w : ℕ → ℝ, ∀ u : ℝ, graphEqs a b c d w u ∧ nonzeroSol a b c d w u →
    ∃ col : Fin 4 → Fin 3, (∀ i j, edgesG i j → col i ≠ col j) ∧
      ∀ i, 1 ≤ i → i ≤ 4 →
        (a i + Complex.I * b i) = 1 ∨ (a i + Complex.I * b i) = Complex.exp (2 * Complex.I * Real.pi / 3) ∨
          (a i + Complex.I * b i) = Complex.exp (4 * Complex.I * Real.pi / 3))

end Audit.A3816s2
