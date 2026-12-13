import Mathlib

set_option autoImplicit false

namespace Audit.A3076s13

open Finset

structure BHyp where
  V : Finset ℕ
  E : Finset (Finset ℕ)
  B : Finset (Finset ℕ × Finset ℕ)

structure GraphN where
  V : Finset ℕ
  E : Finset (Finset ℕ)

def frameGraph (M : BHyp) : GraphN where
  V := M.V
  E := M.E.filter (fun K => K.card = 2)

def indFun (S : Finset ℕ) : Finset ℕ → ℝ :=
  fun T => if T = S then 1 else 0

def tFun (A B : Finset ℕ) : Finset ℕ → ℝ :=
  indFun (A ∪ B) - indFun A - indFun B + indFun (A ∩ B)

def degIn (edges : Finset (Finset ℕ)) (X : Finset ℕ) (v : ℕ) : ℕ :=
  (edges.filter (fun e => e ⊆ X ∧ v ∈ e)).card

def hFun (edges : Finset (Finset ℕ)) (X : Finset ℕ) : Finset ℕ → ℝ :=
  - indFun X + ∑ e ∈ edges.filter (fun e => e ⊆ X), indFun e
    - ∑ v ∈ X, ((degIn edges X v : ℝ) - 1) • indFun {v}

def WBset (M : BHyp) : Set (Finset ℕ → ℝ) :=
  {x | ∃ p ∈ M.B, tFun p.1 p.2 = x}

def Qgens (V : Finset ℕ) : Set (Finset ℕ → ℝ) :=
  {x | (∃ A ⊆ V, ∃ B ⊆ V, tFun A B = x) ∨ (∃ A ⊆ V, indFun A = x)}

def InCone (V : Finset ℕ) (y : Finset ℕ → ℝ) : Prop :=
  ∃ s : Finset (Finset ℕ → ℝ), ∃ w : (Finset ℕ → ℝ) → ℝ,
    (∀ g ∈ s, g ∈ Qgens V) ∧ (∀ g ∈ s, 0 ≤ w g) ∧
    (∑ g ∈ s, w g • g) = y

def InQ (V : Finset ℕ) (y : Finset ℕ → ℝ) : Prop :=
  ∃ c : ℝ, ∃ z : Finset ℕ → ℝ, InCone V z ∧ y = c • indFun ∅ + z

def ThickBHyp (M : BHyp) : Prop :=
  ∃ w : Finset ℕ → ℝ, ∃ q : Finset ℕ → ℝ,
    w ∈ Submodule.span ℝ (WBset M) ∧ InQ M.V q ∧
    w + q = hFun (frameGraph M).E M.V

def IsThickGraph (G : GraphN) : Prop :=
  ∃ M : BHyp, frameGraph M = G ∧ ThickBHyp M

def spansForest (M : BHyp) (X : Finset ℕ) : Prop :=
  ∀ S : Finset ℕ, S ⊆ X → S.Nonempty →
    ((frameGraph M).E.filter (fun e => e ⊆ S)).card < S.card

def subBHyp (M : BHyp) (L : Finset ℕ) : BHyp where
  V := L
  E := M.E.filter (fun K => K ⊆ L)
  B := M.B.filter (fun p => p.1 ⊆ L ∧ p.2 ⊆ L)

def trivialBHyp : BHyp where
  V := {1, 2}
  E := {{1, 2}}
  B := ∅

def IsGluingStar (M₁ M₂ M' : BHyp) (F : Finset ℕ)
    (φ₁ φ₂ τ₁ τ₂ : ℕ → ℕ) : Prop :=
  Set.InjOn φ₁ ↑F ∧ Set.InjOn φ₂ ↑F ∧
  Set.InjOn τ₁ ↑M₁.V ∧ Set.InjOn τ₂ ↑M₂.V ∧
  (∀ v₁ ∈ M₁.V, ∀ v₂ ∈ M₂.V,
    τ₁ v₁ = τ₂ v₂ ↔ ∃ f ∈ F, φ₁ f = v₁ ∧ φ₂ f = v₂) ∧
  M'.V = M₁.V.image τ₁ ∪ M₂.V.image τ₂ ∧
  M'.E = (M₁.E.image (fun K => K.image τ₁) ∪
      M₂.E.image (fun K => K.image τ₂)) ∪
    ((M₁.E ×ˢ M₂.E).filter
      (fun p => F.image φ₁ ⊆ p.1 ∧ F.image φ₂ ⊆ p.2)).image
      (fun p => p.1.image τ₁ ∪ p.2.image τ₂) ∧
  M'.B = (M₁.B.image (fun p => (p.1.image τ₁, p.2.image τ₂)) ∪
      M₂.B.image (fun p => (p.1.image τ₁, p.2.image τ₂))) ∪
    ((M₁.E ×ˢ M₂.E).filter
      (fun p => F.image φ₁ ⊆ p.1 ∧ F.image φ₂ ⊆ p.2)).image
      (fun p => (p.1.image τ₁, p.2.image τ₂))

def IsR (M M' : BHyp) (L X : Finset ℕ) : Prop :=
  ∃ τ₁ τ₂ : ℕ → ℕ,
    IsGluingStar M (subBHyp M L) M' X id id τ₁ τ₂

inductive InC : BHyp → Prop where
  | base : InC trivialBHyp
  | step : ∀ {M M' : BHyp}, InC M →
      (∃ L X : Finset ℕ, L ∈ M.E ∧ X ⊆ L ∧ spansForest M X ∧
        IsR M M' L X) → InC M'

def InR (G : GraphN) : Prop :=
  ∃ M : BHyp, InC M ∧ frameGraph M = G

def claim_1 : Prop :=
  ∀ G : GraphN, InR G → IsThickGraph G

end Audit.A3076s13
