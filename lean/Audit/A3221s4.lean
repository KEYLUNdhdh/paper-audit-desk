import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3221s4

noncomputable def IsDPPure {Domain Range : Type} (Adj : Domain → Domain → Prop)
    (Pr : Domain → Set Range → ℝ) (eps : ℝ) : Prop :=
  ∀ d d' : Domain, Adj d d' → ∀ S : Set Range,
    Pr d S ≤ Real.exp eps * Pr d' S

noncomputable def AlphaIsMax2 {Aux Domain : Type}
    (mom : Aux → Domain → Domain → ℝ → ℝ) (alpha : ℝ → ℝ) : Prop :=
  ∀ lam : ℝ, IsLeast {y : ℝ | ∀ aux : Aux, ∀ d d' : Domain, mom aux d d' lam ≤ y}
    (alpha lam)

noncomputable def claim_1 : Prop :=
  ∀ {Domain Aux Range : Type} {Adj : Domain → Domain → Prop}
    {Pr : Domain → Set Range → ℝ}
    {mom : Aux → Domain → Domain → ℝ → ℝ}
    {alpha : ℝ → ℝ} {eps : ℝ},
    AlphaIsMax2 mom alpha →
    IsDPPure Adj Pr eps →
    ∀ lam : ℝ, 0 < lam →
      alpha lam ≤ lam * eps * (Real.exp eps - 1) + lam ^ 2 * eps ^ 2 * Real.exp (2 * eps) / 2

end Audit.A3221s4
