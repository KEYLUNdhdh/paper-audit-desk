import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s21

def coneSet {X : Type} [MetricSpace X] (x v : X) : Set X :=
  {y | dist x v + dist v y = dist x y}

def coneFamily {X : Type} [MetricSpace X] (v : X) : Set (Set X) :=
  {s | ∃ x : X, s = coneSet x v}

def edgeSet {X : Type} [MetricSpace X] (f : X → ℝ) : Set (Sym2 X) :=
  {p | ∀ x y : X, s(x, y) = p → f x + f y = dist x y}

def dSet {X : Type} [MetricSpace X] : Set (X → ℝ) :=
  {f | ∀ x y : X, dist x y ≤ f x + f y}

def ePrimeSet {X : Type} [MetricSpace X] : Set (X → ℝ) :=
  {f | f ∈ dSet ∧ ∀ x : X, ∃ y : X, f x + f y = dist x y}

def admissibleSet {X : Type} [MetricSpace X] (A : Set (Sym2 X)) : Prop :=
  ∃ f : X → ℝ, f ∈ ePrimeSet ∧ edgeSet f = A

def rankSub {X : Type} [MetricSpace X] (A : Set (Sym2 X)) : Submodule ℝ (X → ℝ) where
  carrier := {g | ∀ x y : X, s(x, y) ∈ A → g x + g y = 0}
  add_mem' := by
    intro a b ha hb x y hxy
    simp only [Pi.add_apply]
    have ha1 := ha x y hxy
    have hb1 := hb x y hxy
    linarith
  zero_mem' := by
    intro x y hxy
    simp
  smul_mem' := by
    intro c a ha x y hxy
    simp only [Pi.smul_apply, smul_eq_mul]
    have ha1 := ha x y hxy
    have h2 : c * (a x + a y) = c * 0 := by rw [ha1]
    rw [mul_add] at h2
    linarith

def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] (v : X), (coneFamily v).Finite →
    (∀ A : Set (Sym2 X), admissibleSet A → A ⊆ edgeSet (fun x : X => dist x v) →
      FiniteDimensional ℝ (rankSub A) ∧
        (Module.finrank ℝ (rankSub A) : ℝ) ≤ (1 / 2) * (((coneFamily v).ncard : ℝ))) ∧
    ({A | admissibleSet A ∧ A ⊆ edgeSet (fun x : X => dist x v) ∧
        Module.finrank ℝ (rankSub A) = 1}.ncard ≤
      2 ^ ((coneFamily v).ncard - 1) - 1)

end Audit.A2824s21
