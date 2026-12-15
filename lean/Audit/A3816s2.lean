import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s2

def Sys35 (a b c d : Fin 4 → ℝ) (u : ℝ) (w : Fin 18 → ℝ) : Prop :=
  (∀ i : Fin 4,
    a i * c i - b i * d i - u ^ 2 = 0 ∧
    b i * c i + a i * d i = 0 ∧
    c i * u - a i ^ 2 + b i ^ 2 = 0 ∧
    d i * u - 2 * a i * b i = 0 ∧
    a i * u - c i ^ 2 + d i ^ 2 = 0 ∧
    b i * u - 2 * d i * c i = 0) ∧
  a 0 ^ 2 - b 0 ^ 2 + a 0 * a 2 - b 0 * b 2 + a 2 ^ 2 - b 2 ^ 2 = 0 ∧
  a 0 ^ 2 - b 0 ^ 2 + a 0 * a 3 - b 0 * b 3 + a 3 ^ 2 - b 3 ^ 2 = 0 ∧
  a 0 ^ 2 - b 0 ^ 2 + a 0 * a 1 - b 0 * b 1 + a 1 ^ 2 - b 1 ^ 2 = 0 ∧
  a 1 ^ 2 - b 1 ^ 2 + a 1 * a 2 - b 1 * b 2 + a 2 ^ 2 - b 2 ^ 2 = 0 ∧
  a 2 ^ 2 - b 2 ^ 2 + a 2 * a 3 - b 2 * b 3 + a 3 ^ 2 - b 3 ^ 2 = 0 ∧
  2 * a 0 * b 0 + a 0 * b 1 + a 1 * b 0 + 2 * a 1 * b 1 = 0 ∧
  2 * a 1 * b 1 + a 1 * b 2 + a 2 * b 1 + 2 * a 2 * b 2 = 0 ∧
  2 * a 0 * b 0 + a 0 * b 2 + a 1 * b 0 + 2 * a 2 * b 2 = 0 ∧
  2 * a 0 * b 0 + a 0 * b 3 + a 3 * b 0 + 2 * a 3 * b 3 = 0 ∧
  2 * a 2 * b 2 + a 2 * b 3 + a 3 * b 2 + 2 * a 3 * b 3 = 0 ∧
  ∑ j : Fin 18, w j ^ 2 = 0

def ThreeColorableG : Prop :=
  ∃ col : Fin 4 → Fin 3,
    col 0 ≠ col 2 ∧ col 0 ≠ col 3 ∧ col 0 ≠ col 1 ∧
    col 1 ≠ col 2 ∧ col 2 ≠ col 3

def Nonzero35 (a b c d : Fin 4 → ℝ) (u : ℝ) (w : Fin 18 → ℝ) : Prop :=
  (∃ i : Fin 4, a i ≠ 0) ∨ (∃ i : Fin 4, b i ≠ 0) ∨
  (∃ i : Fin 4, c i ≠ 0) ∨ (∃ i : Fin 4, d i ≠ 0) ∨
  u ≠ 0 ∨ (∃ j : Fin 18, w j ≠ 0)

def claim_1 : Prop :=
  (ThreeColorableG ↔
    ∃ (a b c d : Fin 4 → ℝ) (u : ℝ) (w : Fin 18 → ℝ),
      Sys35 a b c d u w ∧ Nonzero35 a b c d u w) ∧
  ∀ (a b c d : Fin 4 → ℝ) (u : ℝ) (w : Fin 18 → ℝ),
    Sys35 a b c d u w → u = 1 → (∀ j : Fin 18, w j = 0) →
    (∀ k : Fin 4,
      (⟨a k, b k⟩ : ℂ) = 1 ∨
      (⟨a k, b k⟩ : ℂ) = ⟨-1 / 2, Real.sqrt 3 / 2⟩ ∨
      (⟨a k, b k⟩ : ℂ) = ⟨-1 / 2, -Real.sqrt 3 / 2⟩) ∧
    (⟨a 0, b 0⟩ : ℂ) ≠ ⟨a 2, b 2⟩ ∧
    (⟨a 0, b 0⟩ : ℂ) ≠ ⟨a 3, b 3⟩ ∧
    (⟨a 0, b 0⟩ : ℂ) ≠ ⟨a 1, b 1⟩ ∧
    (⟨a 1, b 1⟩ : ℂ) ≠ ⟨a 2, b 2⟩ ∧
    (⟨a 2, b 2⟩ : ℂ) ≠ ⟨a 3, b 3⟩

end Audit.A3816s2
