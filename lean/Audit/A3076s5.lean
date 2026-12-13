import Mathlib

set_option autoImplicit false

namespace Audit.A3076s5

structure CouplingData (V : Type) where
  ci : Set (Finset V × Finset V)
  isSet : Set (Finset V × Finset V)

noncomputable def indFun {V : Type} [DecidableEq V] (S : Finset V) : Finset V → ℝ :=
  fun T => if T = S then 1 else 0

noncomputable def tFun {V : Type} [DecidableEq V] (A B : Finset V) : Finset V → ℝ :=
  indFun (A ∪ B) - indFun A - indFun B + indFun (A ∩ B)

noncomputable def wSpace {V : Type} [DecidableEq V]
    (R : Set (Finset V × Finset V)) : Submodule ℝ (Finset V → ℝ) :=
  Submodule.span ℝ {x | ∃ A B, (A, B) ∈ R ∧ x = tFun A B}

noncomputable def iSpace {V : Type} [DecidableEq V]
    (R : Set (Finset V × Finset V)) : Submodule ℝ (Finset V → ℝ) :=
  Submodule.span ℝ {x | ∃ A B, (A, B) ∈ R ∧ x = indFun A - indFun B}

noncomputable def coneQ {V : Type} [DecidableEq V] : Set (Finset V → ℝ) :=
  {q | ∃ (s : Finset (Finset V → ℝ)) (c : (Finset V → ℝ) → ℝ),
    (∀ x ∈ s, (∃ A B, x = tFun A B) ∨ (∃ A, x = indFun A)) ∧
    (∀ x ∈ s, 0 ≤ c x) ∧ q = ∑ x ∈ s, c x • x}

noncomputable def qSpace {V : Type} [DecidableEq V] : Set (Finset V → ℝ) :=
  {q | ∃ (a : ℝ) (qc : Finset V → ℝ), qc ∈ coneQ ∧ q = a • indFun ∅ + qc}

noncomputable def sHFun {V : Type} [DecidableEq V] (EV : Finset (Finset V))
    (A : Finset V) : Finset V → ℝ :=
  -indFun A + ∑ e ∈ EV.filter (fun e => e ⊆ A), indFun e

noncomputable def homDensity {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (Eα : Finset (Finset α)) (Eβ : Finset (Finset β)) : ℝ :=
  ((Finset.univ.filter (fun φ : α → β => ∀ e ∈ Eα, Finset.image φ e ∈ Eβ)).card : ℝ) /
    (Fintype.card (α → β) : ℝ)

noncomputable def singleEdge : Finset (Finset (Fin 2)) :=
  {{0, 1}}

noncomputable def inducedEdges {V : Type} [DecidableEq V]
    (EV : Finset (Finset V)) (A : Finset V) : Finset (Finset {x // x ∈ A}) :=
  Finset.univ.filter (fun e => Finset.image Subtype.val e ∈ EV)

def sidorenkoSub {V : Type} [Fintype V] [DecidableEq V]
    (EV : Finset (Finset V)) (A : Finset V) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (EW : Finset (Finset W)),
    EW.Nonempty →
    (∀ e ∈ EW, e.card = 2) →
    (homDensity singleEdge EW) ^ ((EV.filter (fun e => e ⊆ A)).card) ≤
      homDensity (inducedEdges EV A) EW

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (EV : Finset (Finset V)) (f : CouplingData V) (A : Finset V),
    (∀ e ∈ EV, e.card = 2) →
    (∃ c ∈ wSpace f.ci, ∃ i ∈ iSpace f.isSet, ∃ q ∈ qSpace (V := V),
      c + i + q = sHFun EV A) →
    sidorenkoSub EV A

end Audit.A3076s5
