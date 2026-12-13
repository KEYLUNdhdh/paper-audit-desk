import Mathlib

set_option autoImplicit false

namespace Audit.A2883s15

noncomputable def nondetRank {n m : ℕ} (M : Matrix (Fin n) (Fin m) Bool) : ℕ :=
  sInf {r : ℕ | ∃ A : Matrix (Fin n) (Fin m) ℝ, Matrix.rank A = r ∧ ∀ i j, (M i j = false → A i j = 0) ∧ (M i j = true → A i j ≠ 0)}

def claim_1 : Prop :=
  ∀ (n m : ℕ) (M : Matrix (Fin n) (Fin m) Bool),
    nondetRank M = sInf {r : ℕ | ∃ A : Matrix (Fin n) (Fin m) ℝ, Matrix.rank A = r ∧ ∀ i j, (M i j = false → A i j = 0) ∧ (M i j = true → A i j ≠ 0)} ∧
    (nondetRank M ∈ {r : ℕ | ∃ A : Matrix (Fin n) (Fin m) ℝ, Matrix.rank A = r ∧ ∀ i j, (M i j = false → A i j = 0) ∧ (M i j = true → A i j ≠ 0)} ∧
     ∀ r : ℕ, r ∈ {r : ℕ | ∃ A : Matrix (Fin n) (Fin m) ℝ, Matrix.rank A = r ∧ ∀ i j, (M i j = false → A i j = 0) ∧ (M i j = true → A i j ≠ 0)} → nondetRank M ≤ r)

end Audit.A2883s15
