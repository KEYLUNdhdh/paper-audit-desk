import Mathlib

set_option autoImplicit false

namespace Audit.A3046s3

def incidents {V : Type*} (v : V) (e : Sym2 V) : Prop :=
  ∃ a b, e = Sym2.mk a b ∧ (v = a ∨ v = b)

def sharesVertex {V : Type*} (e f : Sym2 V) : Prop :=
  ∃ v, incidents v e ∧ incidents v f

def isMatchingFinset {V : Type*} (s : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ s, ∀ f ∈ s, e ≠ f → ¬ sharesVertex e f

def edgeChromaticLe {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ c : {e : Sym2 V // e ∈ G.edgeSet} → Fin m,
    ∀ e f, sharesVertex e.1 f.1 → e.1 ≠ f.1 → c e ≠ c f

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (m : ℕ),
    edgeChromaticLe G m →
    ∃ M : Fin m → Finset (Sym2 V),
      (∀ i, ∀ e ∈ M i, e ∈ G.edgeSet) ∧
      (∀ i, isMatchingFinset (M i)) ∧
      (∀ e, e ∈ G.edgeSet → ∃ i, e ∈ M i) ∧
      (∀ i j e, e ∈ M i → e ∈ M j → i = j) ∧
      ∀ i j, |((M i).card : ℤ) - ((M j).card : ℤ)| ≤ 1

end Audit.A3046s3
