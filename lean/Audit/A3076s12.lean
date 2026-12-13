import Mathlib

set_option autoImplicit false

namespace Audit.A3076s12

def indSet (S : Finset Nat) : Finset Nat → Real :=
  fun T => if T = S then 1 else 0

def tset (A B : Finset Nat) : Finset Nat → Real :=
  indSet (A ∪ B) - indSet A - indSet B + indSet (A ∩ B)

def InSpanW (B : Finset (Finset Nat × Finset Nat)) (f : Finset Nat → Real) : Prop :=
  f ∈ Submodule.span Real {g | ∃ A B', (A, B') ∈ B ∧ g = tset A B'}

def InCone (S : Set (Finset Nat → Real)) (f : Finset Nat → Real) : Prop :=
  ∃ (n : Nat) (c : Fin n → Real) (v : Fin n → (Finset Nat → Real)),
    (∀ i, 0 ≤ c i) ∧ (∀ i, v i ∈ S) ∧
    f = Finset.sum Finset.univ (fun i => c i • v i)

def InQ (V : Finset Nat) (f : Finset Nat → Real) : Prop :=
  ∃ (r : Real) (g : Finset Nat → Real),
    InCone {g | (∃ A B, A ⊆ V ∧ B ⊆ V ∧ g = tset A B) ∨
      (∃ A, A ⊆ V ∧ g = indSet A)} g ∧
    f = r • indSet ∅ + g

def frameEdges (E : Finset (Finset Nat)) (V : Finset Nat) : Finset (Finset Nat) :=
  E.filter (fun e => e.card = 2 ∧ e ⊆ V)

def degIn (E : Finset (Finset Nat)) (V : Finset Nat) (v : Nat) : Nat :=
  ((frameEdges E V).filter (fun e => v ∈ e)).card

def hFunc (E : Finset (Finset Nat)) (V : Finset Nat) : Finset Nat → Real :=
  - indSet V +
    Finset.sum (frameEdges E V) (fun e => indSet e) -
    Finset.sum V (fun v => ((degIn E V v : Real) - 1) • indSet {v})

def Thick (V : Finset Nat) (E : Finset (Finset Nat))
    (B : Finset (Finset Nat × Finset Nat)) : Prop :=
  ∃ w q : Finset Nat → Real, InSpanW B w ∧ InQ V q ∧ hFunc E V = w + q

def SpansForest (E : Finset (Finset Nat)) (X : Finset Nat) : Prop :=
  ∀ S : Finset Nat, S ⊆ X → S.Nonempty → (frameEdges E S).card + 1 ≤ S.card

def StepRel (V : Finset Nat) (E : Finset (Finset Nat))
    (B : Finset (Finset Nat × Finset Nat)) (V' : Finset Nat)
    (E' : Finset (Finset Nat)) (B' : Finset (Finset Nat × Finset Nat)) : Prop :=
  ∃ L ∈ E, ∃ X ⊆ L, SpansForest E X ∧
    ∃ τ1 τ2 : Nat → Nat,
      (∀ a ∈ V, ∀ a' ∈ V, τ1 a = τ1 a' → a = a') ∧
      (∀ b ∈ L, ∀ b' ∈ L, τ2 b = τ2 b' → b = b') ∧
      (∀ x ∈ X, τ1 x = τ2 x) ∧
      (∀ a ∈ V, ∀ b ∈ L, τ1 a = τ2 b → a = b ∧ a ∈ X) ∧
      V' = V.image τ1 ∪ L.image τ2 ∧
      E' = E.image (fun e => e.image τ1) ∪
        (E.filter (fun e => e ⊆ L)).image (fun e => e.image τ2) ∪
        ((Finset.product E E).filter (fun p => X ⊆ p.1 ∧ X ⊆ p.2)).image
          (fun p => p.1.image τ1 ∪ p.2.image τ2) ∧
      B' = B.image (fun p => (p.1.image τ1, p.2.image τ1)) ∪
        (B.filter (fun p => p.1 ⊆ L ∧ p.2 ⊆ L)).image
          (fun p => (p.1.image τ2, p.2.image τ2)) ∪
        ((Finset.product E E).filter (fun p => X ⊆ p.1 ∧ X ⊆ p.2)).image
          (fun p => (p.1.image τ1, p.2.image τ2))

inductive InC : Finset Nat → Finset (Finset Nat) →
    Finset (Finset Nat × Finset Nat) → Prop where
  | base : InC {1, 2} {{1, 2}} ∅
  | step {V E B V' E' B'} (h : InC V E B)
      (hs : StepRel V E B V' E' B') : InC V' E' B'

def claim_1 : Prop :=
  ∀ (V : Finset Nat) (E : Finset (Finset Nat))
    (B : Finset (Finset Nat × Finset Nat)),
    InC V E B →
    (∀ L ∈ E, Thick L (E.filter (fun e => e ⊆ L))
      (B.filter (fun p => p.1 ⊆ L ∧ p.2 ⊆ L))) ∧ Thick V E B

end Audit.A3076s12
