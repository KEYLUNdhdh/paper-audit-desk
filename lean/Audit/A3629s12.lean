import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s12

def SymmM {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Prop := Matrix.transpose M = M
def ConnM {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Prop := ∀ i j : Fin k, Relation.ReflTransGen (fun a b : Fin k => a ≠ b ∧ M a b ≠ 0) i j
def LoopyM {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Prop := SymmM M ∧ ConnM M ∧ (∀ i j : Fin k, i ≠ j → M i j ≤ 0) ∧ ∀ i : Fin k, 0 ≤ ∑ j : Fin k, M i j
def StrictLoopyM {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Prop := LoopyM M ∧ ∃ i : Fin k, 0 < ∑ j : Fin k, M i j
def LoopLessM {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Prop := LoopyM M ∧ ∀ i : Fin k, ∑ j : Fin k, M i j = 0
noncomputable def claim_1 : Prop := ∀ (n : ℕ) (α : Finset (Fin n)) (Q Qred : Matrix (Fin n) (Fin n) ℝ) (Ared R : Matrix (Fin n) (Fin n) ℝ) (Qh Qhred : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Rh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), α ⊂ Finset.univ → 2 ≤ α.card → SymmM Q → ConnM Q → LoopyM Q → ((∃ r : ℝ, 0 < r ∧ ∀ i ∈ α, ∀ j ∈ α, i ≠ j → R i j = r) ↔ (∃ a : ℝ, 0 < a ∧ ∀ i ∈ α, ∀ j ∈ α, i ≠ j → Ared i j = a)) ∧ (((∃ r : ℝ, 0 < r ∧ ∀ i ∈ α, ∀ j ∈ α, i ≠ j → R i j = r) ∧ (∃ a : ℝ, 0 < a ∧ ∀ i ∈ α, ∀ j ∈ α, i ≠ j → Ared i j = a)) → ∀ r a : ℝ, (∀ i ∈ α, ∀ j ∈ α, i ≠ j → R i j = r) → (∀ i ∈ α, ∀ j ∈ α, i ≠ j → Ared i j = a) → r = 2 / ((α.card : ℝ) * a)) ∧ StrictLoopyM Q → (((∃ r : ℝ, 0 < r ∧ ∀ i ∈ α, ∀ j ∈ α, i ≠ j → Rh (Fin.castSucc i) (Fin.castSucc j) = r) ∧ (∃ g : ℝ, 0 < g ∧ ∀ i ∈ α, Rh (Fin.castSucc i) (Fin.last n) = g)) ↔ (∃ a : ℝ, ∃ b : ℝ, 0 < a ∧ 0 ≤ b ∧ (∀ i ∈ α, ∀ j ∈ α, i ≠ j → Ared i j = a) ∧ ∀ i ∈ α, Ared i i = b)) ∧ ((((∃ r : ℝ, 0 < r ∧ ∀ i ∈ α, ∀ j ∈ α, i ≠ j → Rh (Fin.castSucc i) (Fin.castSucc j) = r) ∧ (∃ g : ℝ, 0 < g ∧ ∀ i ∈ α, Rh (Fin.castSucc i) (Fin.last n) = g)) ∧ (∃ a : ℝ, ∃ b : ℝ, 0 < a ∧ 0 ≤ b ∧ (∀ i ∈ α, ∀ j ∈ α, i ≠ j → Ared i j = a) ∧ ∀ i ∈ α, Ared i i = b)) → ∀ r g a b : ℝ, (∀ i ∈ α, ∀ j ∈ α, i ≠ j → Rh (Fin.castSucc i) (Fin.castSucc j) = r) → (∀ i ∈ α, Rh (Fin.castSucc i) (Fin.last n) = g) → (∀ i ∈ α, ∀ j ∈ α, i ≠ j → Ared i j = a) → (∀ i ∈ α, Ared i i = b) → r = 2 / ((α.card : ℝ) * a + b) ∧ g = (a + b) / (b * (a * (α.card : ℝ) + b)))

end Audit.A3629s12
