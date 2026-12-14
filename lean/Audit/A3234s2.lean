import Mathlib

set_option autoImplicit false

namespace Audit.A3234s2

open Classical
noncomputable def Ppoly {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∑ I ∈ Finset.univ.filter (fun I : Finset V => ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b), lam ^ I.card
noncomputable def alphaInd {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * (lam * deriv (fun x : ℝ => Ppoly G x) lam / Ppoly G lam)
def VertTrans {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : SimpleGraph.Iso G G, φ.toEquiv u = v
def IsBip {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v
def claim_1 : Prop :=
  ∀ (d n : ℕ) (G : SimpleGraph (Fin n)), 0 < d → 0 < n →
    (∀ v : Fin n, G.degree v = d) → VertTrans G → IsBip G →
    ∀ lam : ℝ, 0 < lam → ∃ a : ℝ,
      a / (lam * (1 - a)) = ((1 - 2 * a) / (1 - a)) ^ d ∧
      alphaInd G lam > a

end Audit.A3234s2
