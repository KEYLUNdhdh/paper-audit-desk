import Mathlib

set_option autoImplicit false

namespace Audit.A3076s8

def ind1 (S : Finset ℕ) : Finset ℕ → ℝ :=
  fun T => if T = S then 1 else 0

def tset (A B : Finset ℕ) : Finset ℕ → ℝ :=
  fun T => ind1 (A ∪ B) T - ind1 A T - ind1 B T + ind1 (A ∩ B) T

structure BHyp where
  V : Finset ℕ
  E : Finset (Finset ℕ)
  B : Finset (Finset ℕ × Finset ℕ)

def frameEdges (M : BHyp) : Finset (Finset ℕ) :=
  M.E.filter (fun K => K.card = 2)

def frameDeg (M : BHyp) (v : ℕ) : ℕ :=
  ((frameEdges M).filter (fun e => v ∈ e)).card

def hfun (M : BHyp) : Finset ℕ → ℝ :=
  fun T => -ind1 M.V T
    + ∑ e ∈ frameEdges M, ind1 e T
    - ∑ v ∈ M.V, ((frameDeg M v : ℝ) - 1) * ind1 {v} T

def subEdges (M : BHyp) (L : Finset ℕ) : Finset (Finset ℕ) :=
  M.E.filter (fun K => K ⊆ L)

def subRel (M : BHyp) (L : Finset ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  M.B.filter (fun p => p.1 ⊆ L ∧ p.2 ⊆ L)

def gluedMap (M : BHyp) (X : Finset ℕ) (y : ℕ) : ℕ :=
  if y ∈ X then y else y + ∑ v ∈ M.V, (v + 1)

def rOp (M : BHyp) (L X : Finset ℕ) : BHyp where
  V := M.V ∪ L.image (gluedMap M X)
  E := M.E ∪ (subEdges M L).image (fun K => K.image (gluedMap M X))
    ∪ ((M.E ×ˢ subEdges M L).filter (fun p => X ⊆ p.1 ∧ X ⊆ p.2)).image
      (fun p => p.1 ∪ p.2.image (gluedMap M X))
  B := M.B ∪ (subRel M L).image (fun p => (p.1.image (gluedMap M X), p.2.image (gluedMap M X)))
    ∪ ((M.E ×ˢ subEdges M L).filter (fun p => X ⊆ p.1 ∧ X ⊆ p.2)).image
      (fun p => (p.1, p.2.image (gluedMap M X)))

def trivialBHyp : BHyp where
  V := {1, 2}
  E := {{1, 2}}
  B := ∅

inductive ReflComp : BHyp → Prop
  | trivial : ReflComp trivialBHyp
  | step (M : BHyp) (hM : ReflComp M) (L : Finset ℕ) (hL : L ∈ M.E)
      (X : Finset ℕ) (hX : X ⊆ L) : ReflComp (rOp M L X)

def IsQ (V : Finset ℕ) (f : Finset ℕ → ℝ) : Prop :=
  ∃ c0 : ℝ, ∃ pc : Finset ℕ → Finset ℕ → ℝ, ∃ qc : Finset ℕ → ℝ,
    (∀ A ∈ V.powerset, ∀ B ∈ V.powerset, 0 ≤ pc A B)
    ∧ (∀ A ∈ V.powerset, 0 ≤ qc A)
    ∧ ∀ T, f T = c0 * ind1 ∅ T
      + (∑ A ∈ V.powerset, ∑ B ∈ V.powerset, pc A B * tset A B T)
      + ∑ A ∈ V.powerset, qc A * ind1 A T

def ThickBHyp (M : BHyp) : Prop :=
  ∃ w q : Finset ℕ → ℝ,
    w ∈ Submodule.span ℝ {f | ∃ A B, (A, B) ∈ M.B ∧ f = tset A B}
    ∧ IsQ M.V q
    ∧ hfun M = w + q

def ThickGraph {α : Type} [Fintype α] [DecidableEq α] (H : SimpleGraph α) : Prop :=
  ∃ M : BHyp, ∃ e : {x // x ∈ M.V} ≃ α,
    ReflComp M ∧ ThickBHyp M
    ∧ ∀ a b : α, H.Adj a b ↔ ({(e.symm a).1, (e.symm b).1} : Finset ℕ) ∈ M.E

noncomputable def homDensity {α β : Type} [Fintype α] [Fintype β]
    (H : SimpleGraph α) (G : SimpleGraph β) : ℝ :=
  (Nat.card {f : α → β // ∀ a b, H.Adj a b → G.Adj (f a) (f b)} : ℝ)
    / (Nat.card (α → β) : ℝ)

def SatisfiesSidorenko {α : Type} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) : Prop :=
  ∀ {β : Type} [Fintype β] [DecidableEq β] (G : SimpleGraph β),
    (∃ a b : β, G.Adj a b) →
    homDensity (⊤ : SimpleGraph (Fin 2)) G ^ Nat.card H.edgeSet ≤ homDensity H G

def claim_1 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (H : SimpleGraph α),
    ThickGraph H → SatisfiesSidorenko H

end Audit.A3076s8
