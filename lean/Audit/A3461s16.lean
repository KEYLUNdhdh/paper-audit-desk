import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s16

def Q_adj (n : ℕ) (x y : Fin n → Bool) : Prop :=
  ∃ i : Fin n, x i ≠ y i ∧ ∀ j : Fin n, j ≠ i → x j = y j

noncomputable def gamma (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ D : Finset (Fin n → Bool), D.card = m ∧
    ∀ v : Fin n → Bool, v ∈ D ∨ ∃ u ∈ D, Q_adj n v u}

noncomputable def gamma_t (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ D : Finset (Fin n → Bool), D.card = m ∧
    ∀ v : Fin n → Bool, ∃ u ∈ D, Q_adj n v u}

def claim_1 : Prop :=
  ∀ k : ℕ, k ≥ 1 →
    gamma_t (2^k + 1) = 2^(2^k - k + 1) ∧ gamma_t (2^k) = 2^(2^k - k)

end Audit.A3461s16
