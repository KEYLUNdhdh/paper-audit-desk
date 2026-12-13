import Mathlib

set_option autoImplicit false

namespace Audit.A3054s1

def IsCliqueFinset {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y

def IsStableFinset {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ G.Adj x y

noncomputable def myOmega {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (IsCliqueFinset G)).sup Finset.card

noncomputable def myAlpha {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (IsStableFinset G)).sup Finset.card

noncomputable def myChrom {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | Nonempty (G.Coloring (Fin n))}

def IsPerfectPaper {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ s : Finset V, myChrom (G.induce (s : Set V)) = myOmega (G.induce (s : Set V))

def claim_1 : Prop :=
  ∀ (V : Type*) [DecidableEq V] [Fintype V] (G : SimpleGraph V),
    IsPerfectPaper G →
    (myOmega G : ℝ) ≥ Real.sqrt (Fintype.card V : ℝ) ∨
    (myAlpha G : ℝ) ≥ Real.sqrt (Fintype.card V : ℝ)

end Audit.A3054s1
