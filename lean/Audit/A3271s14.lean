import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3271s14

def lassoSol (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (t : ℝ) (b : Fin m → ℝ) : Prop :=
  (∑ j, |b j|) ≤ t ∧
  ∀ c : Fin m → ℝ, (∑ j, |c j|) ≤ t →
    (∑ i, (y i - (X.mulVec b) i) ^ 2) ≤ ∑ i, (y i - (X.mulVec c) i) ^ 2

def sFun (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (b : Fin m → ℝ) (g : ℝ) : ℝ :=
  ∑ i, (y i - (X.mulVec (fun j => b j + g * (0 : Fin m → ℝ) j)) i) ^ 2

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (t₀ : ℝ) (bhat : Fin m → ℝ),
    lassoSol n m X y t₀ bhat →
    let chat : Fin m → ℝ := fun j => ∑ i, X i j * (y i - (X.mulVec bhat) i)
    let Chat : ℝ := ⨆ j, |chat j|
    let A1 : Finset (Fin m) := Finset.univ.filter (fun j => bhat j ≠ 0)
    let A0 : Finset (Fin m) := Finset.univ.filter (fun j => bhat j = 0 ∧ |chat j| = Chat)
    let A10 : Finset (Fin m) := A1 ∪ A0
    let A2 : Finset (Fin m) := Finset.univ \ A10
    ∀ d : Fin m → ℝ,
      let S : ℝ → ℝ := fun g => ∑ i, (y i - (X.mulVec (fun j => bhat j + g * d j)) i) ^ 2
      let T : ℝ → ℝ := fun g => ∑ j, |bhat j + g * d j|
      let dplus : ℝ := ∑ j ∈ A10, d j
      let L : ℝ := ‖X.mulVec (fun j => d j / dplus)‖
      let R : ℝ := -(deriv S 0) / (deriv T 0)
      (R ≤ 2 * Chat) ∧
      (R = 2 * Chat → ∀ j ∈ A2, d j = 0) ∧
      ((∀ j ∈ A2, d j = 0) → ∀ g : ℝ,
        (S g - S 0) = -2 * Chat * (T g - T 0) + L ^ 2 * (T g - T 0) ^ 2)

end Audit.A3271s14
