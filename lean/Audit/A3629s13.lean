import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s13

def Penrose {m : Type} [DecidableEq m] [Fintype m] (M P : Matrix m m ℝ) : Prop :=
  M * P * M = M ∧ P * M * P = P ∧ (M * P).transpose = M * P ∧ (P * M).transpose = P * M
def onesM {m : Type} [Fintype m] [DecidableEq m] : Matrix m m ℝ := Matrix.of fun _ _ => 1
def augBlock {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.of fun x y => match x, y with
    | Sum.inl i, Sum.inl j => M i j
    | Sum.inl _i, Sum.inr _ => -u
    | Sum.inr _, Sum.inl _j => -u
    | Sum.inr _, Sum.inr _ => (n : ℝ) * u
noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (a b : ℝ), 0 < a → 0 ≤ b →
    ∀ Q : Matrix (Fin n) (Fin n) ℝ,
    Q = a • ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - onesM) + b • 1 →
    (b = 0 → ∀ P : Matrix (Fin n) (Fin n) ℝ, Penrose Q P →
      P = (1 / ((n : ℝ) ^ 2 * a ^ 2)) • Q ∧ P = (1 / ((n : ℝ) ^ 2 * a)) • ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - onesM)) ∧
    (0 < b → Q⁻¹ = -(a / (b * (a * n + b))) • ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - onesM) + (1 / b) • 1 ∧ ∀ i j, 0 < Q⁻¹ i j) ∧
    (∀ Phat : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ,
      Penrose (augBlock (a • ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - onesM) + b • 1) b) Phat →
      Phat = augBlock ((-(1 / (b * (n + 1) ^ 2)) * (a - (n + 2) * b) / (a * n + b)) • ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - onesM) + (1 / (b * (n + 1) ^ 2)) • 1) (1 / (b * (n + 1) ^ 2)))

end Audit.A3629s13
