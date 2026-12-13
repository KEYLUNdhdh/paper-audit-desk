import Mathlib

set_option autoImplicit false

namespace Audit.A2824s19

def Interval (X : Type) [MetricSpace X] (x y : X) : Set X :=
  {v | dist x v + dist v y = dist x y}

def Cone (X : Type) [MetricSpace X] (x v : X) : Set X :=
  {y | v ∈ Interval X x y}

def DeltaSet (X : Type) [MetricSpace X] : Set (X → ℝ) :=
  {f | ∀ x y : X, dist x y ≤ f x + f y}

def PairsOf (X : Type) [MetricSpace X] (f : X → ℝ) : Set (Set X) :=
  {p | ∃ x y : X, p = {x, y} ∧ f x + f y = dist x y}

def EprimeSet (X : Type) [MetricSpace X] : Set (X → ℝ) :=
  {f | f ∈ DeltaSet X ∧ ⋃₀ PairsOf X f = Set.univ}

def Admissible (X : Type) [MetricSpace X] (A : Set (Set X)) : Prop :=
  ∃ f : X → ℝ, f ∈ EprimeSet X ∧ PairsOf X f = A

def Hdir (X : Type) [MetricSpace X] (A : Set (Set X)) : Submodule ℝ (X → ℝ) where
  carrier := {g | ∀ p ∈ A, ∀ x y : X, p = {x, y} → g x + g y = 0}
  add_mem' := by
    intro a b ha hb p hp x y hxy
    have h1 := ha p hp x y hxy
    have h2 := hb p hp x y hxy
    show (a + b) x + (a + b) y = 0
    simp only [Pi.add_apply]
    linarith
  zero_mem' := by
    intro p hp x y hxy
    simp
  smul_mem' := by
    intro c a ha p hp x y hxy
    have h := ha p hp x y hxy
    show (c • a) x + (c • a) y = 0
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, h, mul_zero]

noncomputable def rkA (X : Type) [MetricSpace X] (A : Set (Set X)) : ℕ :=
  Module.finrank ℝ (Hdir X A)

noncomputable def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [Nonempty X] (k : ℕ),
    (∀ (I : Type) (xi yi : I → X),
      Pairwise (fun i j => Disjoint (Cone X (xi i) (yi i)) (Cone X (xi j) (yi j))) →
      Cardinal.mk I ≤ (k : Cardinal)) →
    ∀ A : Set (Set X), Admissible X A → (rkA X A : ℝ) ≤ (k : ℝ) / 2

end Audit.A2824s19
