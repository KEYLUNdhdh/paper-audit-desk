import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3825s8

def IsProbDist {A : Type} [Fintype A] (q : A → ℝ) : Prop :=
  (∀ a, 0 ≤ q a) ∧ ∑ a, q a = 1

def IsDMC {A B : Type} [Fintype A] [Fintype B] (N : A → B → ℝ) : Prop :=
  (∀ x y, 0 ≤ N x y) ∧ ∀ x, ∑ y, N x y = 1

noncomputable def mutInfo {A B : Type} [Fintype A] [Fintype B] (N : A → B → ℝ) (q : A → ℝ) : ℝ :=
  ∑ x, ∑ y, q x * N x y * Real.logb 2 (N x y / (∑ x', q x' * N x' y))

def chanPow {A B : Type} (N : A → B → ℝ) (n : ℕ) (x : Fin n → A) (y : Fin n → B) : ℝ :=
  ∏ i, N (x i) (y i)

def sourcePow {A : Type} (q : A → ℝ) (n : ℕ) (x : Fin n → A) : ℝ :=
  ∏ i, q (x i)

noncomputable def claim_1 : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] (N : A → B → ℝ), IsDMC N →
    ∀ (q : A → ℝ), IsProbDist q →
      ∃ P : ∀ n : ℕ, (Fin n → A) → (Fin n → B) → ℕ → ℝ,
        (∀ n x y m, 0 ≤ P n x y m) ∧
        (∀ n x y, ∑' (m : ℕ), P n x y m = sourcePow q n x * chanPow N n x y) ∧
        ∀ ε : ℝ, 0 < ε →
          Filter.Tendsto
            (fun n : ℕ => ∑ x, ∑ y, ∑' (m : ℕ), if (n : ℝ) * (mutInfo N q + ε) < (m : ℝ) then P n x y m else 0)
            Filter.atTop (nhds 0)

end Audit.A3825s8
