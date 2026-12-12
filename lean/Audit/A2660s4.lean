import Mathlib

set_option autoImplicit false

namespace Audit.A2660s4

noncomputable def qval (l : ℕ) (x : ℝ) (t : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc (t + 1) l, (1 - x / (1 - (t : ℝ) * x))

noncomputable def pval (l : ℕ) (x : ℝ) : ℝ :=
  sInf {p : ℝ | ∃ mus : MeasureTheory.Measure (Fin l → ℝ),
    MeasureTheory.IsProbabilityMeasure mus ∧
    ProbabilityTheory.iIndepFun (fun (i : Fin l) (y : Fin l → ℝ) => y i) mus ∧
    (∀ i, ∫ y, y i ∂mus = x) ∧
    (∀ i, ∀ᵐ y ∂mus, 0 ≤ y i) ∧
    p = (mus {y : Fin l → ℝ | ∑ i, y i < 1}).toReal}

noncomputable def samuelsConjectureAt (l : ℕ) (x : ℝ) : Prop :=
  (∀ t : ℕ, t < l → pval l x ≤ qval l x t) ∧
  ∃ t : ℕ, t < l ∧ pval l x = qval l x t

noncomputable def nuStar (m : ℕ) (edges : Finset (Finset (Fin m))) : ℝ :=
  sSup {y : ℝ | ∃ w : Finset (Fin m) → ℝ,
    (∀ e ∈ edges, 0 ≤ w e ∧ w e ≤ 1) ∧
    (∀ v : Fin m, ∑ e ∈ edges.filter (fun e => v ∈ e), w e ≤ 1) ∧
    y = ∑ e ∈ edges, w e}

noncomputable def fzero (l m : ℕ) (s : ℝ) : ℕ :=
  ((Finset.univ.filter (fun edges : Finset (Finset (Fin m)) =>
    (∀ e ∈ edges, e.card = l) ∧ nuStar m edges < s)).sup
    (fun edges => edges.card)) + 1

noncomputable def claim_1 : Prop :=
  ∀ l : ℕ, ∀ x : ℝ, 3 ≤ l → 0 < x → x ≤ 1 / ((l : ℝ) + 1) →
    samuelsConjectureAt l x →
    Asymptotics.IsEquivalent Filter.atTop
      (fun m : ℕ => (fzero l m (x * (m : ℝ)) : ℝ))
      (fun m : ℕ => (1 - (1 - x) ^ l) * ((Nat.choose m l : ℕ) : ℝ))

end Audit.A2660s4
