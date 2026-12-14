import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s49

open Finset
def Sval {n m : ℕ} (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ) (beta : Fin m → ℝ) : ℝ :=
  ∑ i : Fin n, (y i - ∑ j : Fin m, X j i * beta j) ^ 2
def Tval {m : ℕ} (beta : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, |beta j|
def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Fin m → (Fin n → ℝ)) (y betaHat : Fin n → ℝ) (t : ℝ),
    ∀ (betaHatCoeff : Fin m → ℝ) (c : Fin m → ℝ) (s : Fin m → ℝ)
      (A : Finset (Fin m)) (Chat Aval : ℝ) (a : Fin m → ℝ) (gammaHat : ℝ),
      (∀ j, c j = ∑ i : Fin n, X j i * (y i - ∑ l : Fin m, X l i * betaHatCoeff l)) →
      (∀ j, c j ≤ Chat) →
      (∀ j, j ∈ A ↔ c j = Chat) →
      (∀ j, j ∈ A → s j = 1) →
      (Tval betaHatCoeff ≤ t) →
      (∀ j, 0 ≤ betaHatCoeff j) →
      (∀ beta : Fin m → ℝ, Tval beta ≤ t → (∀ j, 0 ≤ beta j) →
        Sval X y betaHatCoeff ≤ Sval X y beta) ∧
      gammaHat ∈ { z : ℝ | ∃ j ∉ A, 0 < (Chat - c j) / (Aval - a j) ∧ z = (Chat - c j) / (Aval - a j) } ∧
      ∀ z ∈ { z : ℝ | ∃ j ∉ A, 0 < (Chat - c j) / (Aval - a j) ∧ z = (Chat - c j) / (Aval - a j) }, gammaHat ≤ z

end Audit.A3358s49
