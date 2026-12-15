import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2532s10

noncomputable def descLam (x lam : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (x - (i : ℝ) * lam)

noncomputable def S1lam : ℕ → ℕ → ℝ → ℝ
  | 0, 0, _ => 1
  | 0, _ + 1, _ => 0
  | n + 1, 0, lam => (-(n : ℝ)) * S1lam n 0 lam
  | n + 1, k + 1, lam =>
      S1lam n k lam + (((k : ℝ) + 1) * lam - (n : ℝ)) * S1lam n (k + 1) lam

noncomputable def logOverTSeries (lam : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => S1lam (n + 1) 1 lam / ((n + 1).factorial : ℝ)

noncomputable def onePlusTPowSeries (x : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => descLam x 1 n / (n.factorial : ℝ)

noncomputable def degDaehee (n : ℕ) (lam : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  (n.factorial : ℝ) *
    PowerSeries.coeff (R := ℝ) n (((logOverTSeries lam) ^ r) * onePlusTPowSeries x)

noncomputable def expLamSeries (x lam : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => descLam x lam n / (n.factorial : ℝ)

noncomputable def ratioBaseSeries (lam : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => descLam 1 lam (n + 1) / ((n + 1).factorial : ℝ)

noncomputable def degBernoulli (n : ℕ) (lam : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  (n.factorial : ℝ) *
    PowerSeries.coeff (R := ℝ) n ((((ratioBaseSeries lam)⁻¹) ^ r) * expLamSeries x lam)

def claim_1 : Prop :=
  ∀ (n : ℕ) (lam : ℝ) (r : ℕ) (x : ℝ),
    degDaehee n lam r x =
      ∑ k ∈ Finset.range (n + 1), degBernoulli k lam r x * S1lam n k lam

end Audit.A2532s10
