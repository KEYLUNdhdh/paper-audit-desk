import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s24

def BoundedSet {α : Type*} [MetricSpace α] (S : Set α) : Prop :=
  ∃ B : ℝ, ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ B

def RDisjoint {α : Type*} [MetricSpace α] (r : ℝ) (pieces : ℕ → Set α) : Prop :=
  ∀ i j : ℕ, i ≠ j → ∀ x ∈ pieces i, ∀ y ∈ pieces j, r ≤ dist x y

def MemC {α : Type*} [MetricSpace α] : ℕ → Set α → Prop
  | 0, S => BoundedSet S
  | n + 1, S =>
      ∀ r : ℝ, 0 < r →
        ∃ S0 S1 : Set α, S = S0 ∪ S1 ∧
          (∃ pieces : ℕ → Set α, (⋃ i, pieces i) = S0 ∧ RDisjoint r pieces ∧
            ∀ i, MemC n (pieces i)) ∧
          (∃ pieces : ℕ → Set α, (⋃ i, pieces i) = S1 ∧ RDisjoint r pieces ∧
            ∀ i, MemC n (pieces i))

def InCfin {α : Type*} [MetricSpace α] (S : Set α) : Prop :=
  ∃ n : ℕ, MemC n S

def HasFDC {α : Type*} [MetricSpace α] (S : Set α) : Prop :=
  InCfin S

def FiniteAsymDim {α : Type*} [MetricSpace α] (S : Set α) : Prop :=
  ∃ d : ℕ, ∀ r : ℝ, 0 < r →
    ∃ cover : Fin (d + 1) → Set α, S = ⋃ i, cover i ∧
      ∃ pieces : Fin (d + 1) → ℕ → Set α,
        (∀ i, (⋃ j, pieces i j) = cover i) ∧
        (∀ i, RDisjoint r (pieces i)) ∧
        ∃ B : ℝ, ∀ i j, ∀ x ∈ pieces i j, ∀ y ∈ pieces i j, dist x y ≤ B

def claim_1 : Prop :=
  ∀ (X : Type*) [MetricSpace X],
    (FiniteAsymDim (Set.univ : Set X) ↔ InCfin (Set.univ : Set X)) ∧
    (FiniteAsymDim (Set.univ : Set X) → HasFDC (Set.univ : Set X))

end Audit.A3637s24
