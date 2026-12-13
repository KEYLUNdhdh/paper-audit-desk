import Mathlib

set_option autoImplicit false

namespace Audit.A3221s2

noncomputable def alphaOf {Aux D O : Type} [Fintype O] (adj : D → D → Prop) (P : Aux → D → O → ℝ) (lam : ℝ) : ℝ :=
  ⨆ aux, ⨆ d, ⨆ d', ⨆ _ : adj d d', Real.log (∑ o, P aux d o * Real.exp (lam * Real.log (P aux d o / P aux d' o)))
noncomputable def IsMech {Aux D O : Type} [Fintype O] (P : Aux → D → O → ℝ) : Prop :=
  ∀ aux d, (∀ o, 0 ≤ P aux d o) ∧ ∑ o, P aux d o = 1
noncomputable def IsDP {Aux D O : Type} [Fintype O] (adj : D → D → Prop) (P : Aux → D → O → ℝ) (eps delta : ℝ) : Prop :=
  ∀ aux d d', adj d d' → ∀ S : Finset O, (∑ o ∈ S, P aux d o) ≤ Real.exp eps * (∑ o ∈ S, P aux d' o) + delta
noncomputable def claim_1 : Prop :=
  ∀ (Aux D O : Type) [Fintype O] (adj : D → D → Prop) (P : Aux → D → O → ℝ),
    IsMech P →
    ((∀ (k : ℕ) (Mseq : ∀ i : Fin k, (Fin k → O) → D → O → ℝ) (Mcomp : Unit → D → (Fin k → O) → ℝ),
        (∀ i, IsMech (Mseq i)) →
        (∀ d o, Mcomp () d o = ∏ i, Mseq i o d (o i)) →
        ∀ lam : ℝ, alphaOf adj Mcomp lam ≤ ∑ i, alphaOf adj (Mseq i) lam) ∧
     (∀ eps : ℝ, 0 < eps → IsDP adj P eps (⨅ lam : ℝ, Real.exp (alphaOf adj P lam - lam * eps))))

end Audit.A3221s2
