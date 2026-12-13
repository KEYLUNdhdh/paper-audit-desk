import Mathlib

set_option autoImplicit false

namespace Audit.A2866s2

def claim_1 : Prop :=
  ∀ (V : Type*) [LinearOrder V] (G : SimpleGraph V) (R : Set V),
    R.Nonempty → R.Pairwise G.Adj →
    ∃ P X : Set V,
      ∃ m ∈ R,
        (∀ r ∈ R, r ≤ m) ∧
        P = {v : V | (∀ r ∈ R, G.Adj r v) ∧ m < v} ∧
        X = {v : V | (∀ r ∈ R, G.Adj r v) ∧ ¬ m < v} ∧
        P ∪ X = {v : V | ∀ r ∈ R, G.Adj r v} ∧
        Disjoint P X

end Audit.A2866s2
