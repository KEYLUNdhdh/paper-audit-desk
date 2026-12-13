import Mathlib

set_option autoImplicit false

namespace Audit.A2824s14

def DeltaSet {α : Type*} (d : α → α → ℝ) : Set (α → ℝ) :=
  {f | ∀ x y, d x y ≤ f x + f y}
def Af {α : Type*} (d : α → α → ℝ) (f : α → ℝ) : Set (Sym2 α) :=
  {p | ∀ x y, Sym2.mk x y = p → f x + f y = d x y}
def Epset {α : Type*} (d : α → α → ℝ) : Set (α → ℝ) :=
  {f | f ∈ DeltaSet d ∧ ∀ x, ∃ y, Sym2.mk x y ∈ Af d f}
def HAset {α : Type*} (d : α → α → ℝ) (A : Set (Sym2 α)) : Set (α → ℝ) :=
  {g | ∀ x y, Sym2.mk x y ∈ A → g x + g y = d x y}
def Adm {α : Type*} (d : α → α → ℝ) (A : Set (Sym2 α)) : Prop :=
  ∃ f ∈ Epset d, Af d f = A
def Pset {α : Type*} (d : α → α → ℝ) (A : Set (Sym2 α)) : Set (α → ℝ) :=
  Epset d ∩ HAset d A
def Covers {α : Type*} (A : Set (Sym2 α)) : Prop :=
  ∀ x, ∃ y, Sym2.mk x y ∈ A
def claim_1 : Prop :=
  ∀ (X : Type*) [MetricSpace X] (d : X → X → ℝ),
    (∀ x y, d x y = dist x y) →
    ((∀ f₀ ∈ Epset d, ∀ f₁ ∈ Epset d, ∀ lam : ℝ, lam ∈ Set.Ioo (0 : ℝ) 1 →
        ((1 - lam) • f₀ + lam • f₁) ∈ DeltaSet d ∧
        Af d ((1 - lam) • f₀ + lam • f₁) = Af d f₀ ∩ Af d f₁ ∧
        (((1 - lam) • f₀ + lam • f₁) ∈ Epset d ↔ Covers (Af d f₀ ∩ Af d f₁))) ∧
     (∀ A₀ A₁ : Set (Sym2 X), Adm d A₀ → Adm d A₁ →
        (((∃ A, Adm d A ∧ Pset d A₀ ∪ Pset d A₁ ⊆ Pset d A) ↔ Covers (A₀ ∩ A₁)) ∧
         ((Covers (A₀ ∩ A₁)) ↔ Adm d (A₀ ∩ A₁)) ∧
         (∀ A, Adm d A → Pset d A₀ ∪ Pset d A₁ ⊆ Pset d A →
           Pset d A₀ ∪ Pset d A₁ ⊆ Pset d (A₀ ∩ A₁) ∧ Pset d (A₀ ∩ A₁) ⊆ Pset d A))))

end Audit.A2824s14
