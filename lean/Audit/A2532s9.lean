import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2532s9

noncomputable def fallingDeg (x step : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => fallingDeg x step n * (x - (n : ℝ) * step)

noncomputable def mulCoeff (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), f i * g (n - i)

noncomputable def powCoeff (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun n => if n = 0 then 1 else 0
  | r + 1 => fun n => mulCoeff (powCoeff f r) f n

noncomputable def degStirlingSecond (lam : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k => if k = 0 then 1 else 0
  | n + 1 => fun k =>
      (if k = 0 then 0 else degStirlingSecond lam n (k - 1))
        + ((k : ℝ) - (n : ℝ) * lam) * degStirlingSecond lam n k

noncomputable def logCoeff (lam : ℝ) (n : ℕ) : ℝ :=
  fallingDeg lam 1 (n + 1) / (lam * (((n + 1).factorial : ℕ) : ℝ))

noncomputable def onePlusCoeff (x : ℝ) (n : ℕ) : ℝ :=
  fallingDeg x 1 n / ((n.factorial : ℕ) : ℝ)

noncomputable def eDegCoeff (x lam : ℝ) (n : ℕ) : ℝ :=
  fallingDeg x lam n / ((n.factorial : ℕ) : ℝ)

noncomputable def eMinusOneOverTCoeff (lam : ℝ) (n : ℕ) : ℝ :=
  fallingDeg 1 lam (n + 1) / (((n + 1).factorial : ℕ) : ℝ)

noncomputable def oneSubECoeff (lam : ℝ) (n : ℕ) : ℝ :=
  (if n = 0 then (1 : ℝ) else 0) - eMinusOneOverTCoeff lam n

noncomputable def invECoeff (lam : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), powCoeff (oneSubECoeff lam) i n

noncomputable def degDaeheePoly (n : ℕ) (lam : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  mulCoeff (powCoeff (logCoeff lam) r) (onePlusCoeff x) n
    * ((n.factorial : ℕ) : ℝ)

noncomputable def degBernoulliPoly (n : ℕ) (lam : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  mulCoeff (powCoeff (invECoeff lam) r) (eDegCoeff x lam) n
    * ((n.factorial : ℕ) : ℝ)

def claim_1 : Prop :=
  ∀ (n r : ℕ) (lam x : ℝ), lam ≠ 0 →
    degBernoulliPoly n lam r x =
      ∑ k ∈ Finset.range (n + 1),
        degDaeheePoly k lam r x * degStirlingSecond lam n k

end Audit.A2532s9
