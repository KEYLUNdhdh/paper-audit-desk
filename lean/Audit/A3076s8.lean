import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s8

def indSet (S : Finset ℕ) : Finset ℕ → ℝ :=
  fun T => if T = S then 1 else 0

def tSet (A B : Finset ℕ) : Finset ℕ → ℝ :=
  fun T => indSet (A ∪ B) T - indSet A T - indSet B T + indSet (A ∩ B) T

structure BHyp where
  V : Finset ℕ
  E : Finset (Finset ℕ)
  B : Finset (Finset ℕ × Finset ℕ)

def trivialHyp : BHyp where
  V := {1, 2}
  E := {{1, 2}}
  B := ∅

def subEdges (M : BHyp) (L : Finset ℕ) : Finset (Finset ℕ) :=
  M.E.filter (fun K => K ⊆ L)

def subB (M : BHyp) (L : Finset ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  M.B.filter (fun p => p.1 ⊆ L ∧ p.2 ⊆ L)

def imgEdges (τ : ℕ → ℕ) (S : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  S.image (fun K => K.image τ)

def imgB (τ : ℕ → ℕ) (S : Finset (Finset ℕ × Finset ℕ)) : Finset (Finset ℕ × Finset ℕ) :=
  S.image (fun p => (p.1.image τ, p.2.image τ))

def secondEdges (M : BHyp) (L X : Finset ℕ) (τ₁ τ₂ : ℕ → ℕ) : Finset (Finset ℕ) :=
  ((M.E ×ˢ subEdges M L).filter (fun p => X ⊆ p.1 ∧ X ⊆ p.2)).image
    (fun p => p.1.image τ₁ ∪ p.2.image τ₂)

def secondB (M : BHyp) (L X : Finset ℕ) (τ₁ τ₂ : ℕ → ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  ((M.E ×ˢ subEdges M L).filter (fun p => X ⊆ p.1 ∧ X ⊆ p.2)).image
    (fun p => (p.1.image τ₁, p.2.image τ₂))

def RStep (M' M : BHyp) : Prop :=
  ∃ (L X : Finset ℕ) (τ₁ τ₂ : ℕ → ℕ),
    L ∈ M.E ∧ X ⊆ L ∧
    (∀ a ∈ M.V, ∀ b ∈ M.V, τ₁ a = τ₁ b → a = b) ∧
    (∀ a ∈ L, ∀ b ∈ L, τ₂ a = τ₂ b → a = b) ∧
    (∀ a ∈ M.V, ∀ b ∈ L, τ₁ a = τ₂ b ↔ a = b ∧ a ∈ X) ∧
    M'.V = M.V.image τ₁ ∪ L.image τ₂ ∧
    M'.E = imgEdges τ₁ M.E ∪ imgEdges τ₂ (subEdges M L) ∪ secondEdges M L X τ₁ τ₂ ∧
    M'.B = imgB τ₁ M.B ∪ imgB τ₂ (subB M L) ∪ secondB M L X τ₁ τ₂

inductive IsRefl : BHyp → Prop
  | trivial : IsRefl trivialHyp
  | step {M M' : BHyp} : IsRefl M → RStep M' M → IsRefl M'

def frameEdges (M : BHyp) : Finset (Finset ℕ) :=
  M.E.filter (fun K => K.card = 2)

def degreeInFrame (M : BHyp) (v : ℕ) : ℕ :=
  ((frameEdges M).filter (fun K => v ∈ K)).card

def hOfM (M : BHyp) : Finset ℕ → ℝ :=
  -indSet M.V + (∑ e ∈ frameEdges M, indSet e) -
    ∑ v ∈ M.V, (((degreeInFrame M v : ℝ) - 1) • indSet ({v} : Finset ℕ))

def inCone (z : Finset ℕ → ℝ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℝ) (v : Fin n → (Finset ℕ → ℝ)),
    (∀ i, 0 ≤ c i) ∧
    (∀ i, (∃ A B : Finset ℕ, v i = tSet A B) ∨ (∃ A : Finset ℕ, v i = indSet A)) ∧
    z = ∑ i, c i • v i

def inQ (x : Finset ℕ → ℝ) : Prop :=
  ∃ y ∈ Submodule.span ℝ ({indSet ∅} : Set (Finset ℕ → ℝ)),
    ∃ z, inCone z ∧ x = y + z

def thickHyp (M : BHyp) : Prop :=
  ∃ w ∈ Submodule.span ℝ ({x | ∃ A B : Finset ℕ, (A, B) ∈ M.B ∧ x = tSet A B} : Set (Finset ℕ → ℝ)),
    ∃ q, inQ q ∧ hOfM M = w + q

def thickGraph {V : Finset ℕ} (H : SimpleGraph ↥V) : Prop :=
  ∃ M : BHyp, IsRefl M ∧ thickHyp M ∧ M.V = V ∧
    ∀ u v : ↥V, H.Adj u v ↔ u.1 ≠ v.1 ∧ ({u.1, v.1} : Finset ℕ) ∈ M.E

noncomputable def homDensity {α β : Type} [Fintype α] [Fintype β]
    (H : SimpleGraph α) (G : SimpleGraph β) : ℝ :=
  (Nat.card {f : α → β // ∀ u v, H.Adj u v → G.Adj (f u) (f v)} : ℝ) /
    (Nat.card β : ℝ) ^ (Nat.card α)

def satisfiesSidorenko {α : Type} [Fintype α] (H : SimpleGraph α) : Prop :=
  ∀ (β : Type) [Fintype β] (G : SimpleGraph β),
    (∃ u v, G.Adj u v) →
    homDensity (⊤ : SimpleGraph (Fin 2)) G ^ H.edgeSet.ncard ≤ homDensity H G

def claim_1 : Prop :=
  ∀ {V : Finset ℕ} (H : SimpleGraph ↥V), thickGraph H → satisfiesSidorenko H

end Audit.A3076s8
