import Mathlib

set_option autoImplicit false

namespace Audit.A2586s6

def Is110Matrix {α β : Type*} (A : Matrix α β ℤ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1

def IsWeighingMatrix {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (A : Matrix α α ℤ) : Prop :=
  Is110Matrix A ∧ A * A.transpose = (k : ℤ) • (1 : Matrix α α ℤ)

def Wprime {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ :=
  fun row col => W row.2 col.1 * W col.2 row.1

def claim_1 : Prop :=
  ∀ (n k t : ℕ), t = n → ∀ (W : Matrix (Fin n) (Fin n) ℤ), IsWeighingMatrix k W → IsWeighingMatrix k (Wprime W)

end Audit.A2586s6
