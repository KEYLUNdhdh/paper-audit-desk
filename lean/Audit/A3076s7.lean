import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s7

structure BHyp where
  V : Finset ℕ
  E : Finset (Finset ℕ)
  B : Finset (Finset ℕ × Finset ℕ)

def trivialBH : BHyp where
  V := {1, 2}
  E := {{1, 2}}
  B := ∅

def subBH (M : BHyp) (L : Finset ℕ) : BHyp where
  V := L
  E := M.E.filter (fun K => K ⊆ L)
  B := M.B.filter (fun p => p.1 ⊆ L ∧ p.2 ⊆ L)

def shiftK (M : BHyp) : ℕ := (M.V.sum (fun v => v + 1)) + 1

def tau2Fun (M : BHyp) (X : Finset ℕ) (v : ℕ) : ℕ :=
  if v ∈ X then v else v + shiftK M

def tau1Fun (v : ℕ) : ℕ := v

def rOp (M : BHyp) (L X : Finset ℕ) : BHyp where
  V := M.V ∪ L.image (tau2Fun M X)
  E := (M.E ∪ (subBH M L).E.image (fun K => K.image (tau2Fun M X))) ∪
    ((M.E ×ˢ (subBH M L).E).filter (fun p => X ⊆ p.1 ∧ X ⊆ p.2)).image
      (fun p => p.1 ∪ p.2.image (tau2Fun M X))
  B := (M.B ∪ (subBH M L).B.image
      (fun p => (p.1.image (tau2Fun M X), p.2.image (tau2Fun M X)))) ∪
    ((M.E ×ˢ (subBH M L).E).filter (fun p => X ⊆ p.1 ∧ X ⊆ p.2)).image
      (fun p => (p.1, p.2.image (tau2Fun M X)))

inductive RefComp : BHyp → Prop
  | trivial : RefComp trivialBH
  | step {M : BHyp} (hM : RefComp M) {L X : Finset ℕ}
      (hL : L ∈ M.E) (hX : X ⊆ L) : RefComp (rOp M L X)

def Frame (M : BHyp) : Finset (Finset ℕ) :=
  M.E.filter (fun K => K.card = 2)

def claim_1 : Prop :=
  ∀ (M : BHyp) (L X : Finset ℕ), RefComp M → L ∈ M.E → X ⊆ L →
    Frame (rOp M L X) =
      (Frame M).image (fun K => K.image tau1Fun) ∪
        (Frame (subBH M L)).image (fun K => K.image (tau2Fun M X))

end Audit.A3076s7
