import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3221s2

noncomputable def IsDP {Domain Range : Type} (Adj : Domain → Domain → Prop)
    (Pr : Domain → Set Range → ℝ) (eps delta : ℝ) : Prop :=
  ∀ d d' : Domain, Adj d d' → ∀ S : Set Range,
    Pr d S ≤ Real.exp eps * Pr d' S + delta

noncomputable def AlphaIsMax {Aux Domain : Type}
    (mom : Aux → Domain → Domain → ℝ → ℝ) (alpha : ℝ → ℝ) : Prop :=
  ∀ lam : ℝ, IsLeast {y : ℝ | ∀ aux : Aux, ∀ d d' : Domain, mom aux d d' lam ≤ y}
    (alpha lam)

noncomputable def claim_1 : Prop :=
  ∀ {Domain Aux : Type} {Adj : Domain → Domain → Prop}
    {RangeSeq : ℕ → Type}
    {ProdRange : Type}
    {MechSeq : ∀ i : ℕ, (((j : ℕ) → j < i → RangeSeq j) × Domain) → RangeSeq i}
    {PrComposite : Domain → Set ProdRange → ℝ}
    {PrSeq : ∀ i : ℕ, (((j : ℕ) → j < i → RangeSeq j) × Domain) → Set (RangeSeq i) → ℝ}
    {momComposite : Aux → Domain → Domain → ℝ → ℝ}
    {momSeq : ∀ i : ℕ, (((j : ℕ) → j < i → RangeSeq j)) → Domain → Domain → ℝ → ℝ}
    {alphaM : ℝ → ℝ} {alphaSeq : ℕ → ℝ → ℝ} {k : ℕ},
    AlphaIsMax momComposite alphaM →
    (∀ i : ℕ, AlphaIsMax (momSeq i) (alphaSeq i)) →
    ((∀ lam : ℝ, ∀ eps : ℝ, 0 < eps →
      IsDP Adj PrComposite eps (⨅ lam' : ℝ, Real.exp (alphaM lam' - lam' * eps))) →
    (∀ lam : ℝ, alphaM lam ≤ ∑ i ∈ Finset.range k, alphaSeq i lam) ∧
    (∀ eps : ℝ, 0 < eps →
      IsDP Adj PrComposite eps (⨅ lam : ℝ, Real.exp (alphaM lam - lam * eps))))

end Audit.A3221s2
