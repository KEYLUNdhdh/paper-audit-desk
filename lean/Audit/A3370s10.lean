import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3370s10

open MeasureTheory ProbabilityTheory Real Matrix BigOperators

-- Golden ratio
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

-- gamma^2 = 2 * phi^2 / (1 - tau)
noncomputable def gamma_sq (tau : ℝ) : ℝ := (2 * phi ^ 2) / (1 - tau)

noncomputable def c_tau (tau : ℝ) : ℝ := Real.exp 1 * Real.log ((1 - tau) / tau)

noncomputable def a_n (n : ℕ) (tau : ℝ) (N : ℕ) (T_card : ℕ) : ℝ :=
  (2 * (n : ℝ) - 1) ^ (2 * n) * (c_tau tau) ^ (-(2 * (n : ℝ) - 1)) * (N : ℝ) * (T_card : ℝ) ^ (2 * n)

def eq_n_small (n : ℕ) (tau : ℝ) (N : ℕ) (T_card : ℕ) : Prop :=
  a_n n tau N T_card ≤
    2 ^ (n + 1) * Real.exp (-(n : ℝ)) * (n : ℝ) ^ n *
      (tau / (1 - tau)) ^ n * (N : ℝ) ^ n * (T_card : ℝ) ^ n

def eq_goodE (T_card : ℕ) (alpha_M alpha tau : ℝ) (N n : ℕ) : Prop :=
  alpha_M ≤ alpha ∧
  (T_card : ℝ) ≤ (alpha_M ^ 2 / gamma_sq tau) * (|tau * (N : ℝ)| / (n : ℝ)) ∧
  (alpha_M ^ 2 / gamma_sq tau) * (|tau * (N : ℝ)| / (n : ℝ)) < (T_card : ℝ) + 1

-- Matrix H_0 for a given Omega subset of Z/N
noncomputable def H_0_mat (N : ℕ) (T : Finset (ZMod N)) (Omega : Finset (ZMod N)) : Matrix T T ℂ :=
  fun t t' =>
    if t = t' then 0
    else ∑ omega ∈ Omega, Complex.exp (Complex.I * (omega.val : ℂ) * ((t.val.val : ℂ) - (t'.val.val : ℂ)) * (2 * Real.pi / N))

-- Frobenius norm of a matrix
noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, Complex.normSq (A i j))

def claim_1 : Prop :=
  ∀ (N : ℕ) [NeZero N] (T : Finset (ZMod N)) (tau : ℝ)
    (h_tau_pos : 0 < tau) (h_tau_le : tau ≤ 0.44)
    (alpha : ℝ) (alpha_M : ℝ) (n : ℕ) (hn : n ≥ 4),
    eq_goodE T.card alpha_M alpha tau N n →
    (eq_n_small n tau N T.card ∧
      ∀ (Ω_prob : Type*) [MeasureSpace Ω_prob] [IsProbabilityMeasure (volume : Measure Ω_prob)]
        (I : ZMod N → Ω_prob → ℝ)
        (h_indep : iIndepFun I volume)
        (h_distr : ∀ k, Measure.map (I k) volume =
          ENNReal.ofReal (1 - tau) • Measure.dirac (0 : ℝ) + ENNReal.ofReal tau • Measure.dirac (1 : ℝ)),
        let Omega : Ω_prob → Finset (ZMod N) := fun ω => Finset.filter (fun k => I k ω = 1) Finset.univ
        let H_0 : Ω_prob → Matrix T T ℂ := fun ω => H_0_mat N T (Omega ω)
        (volume { ω | frobNorm ((H_0 ω) ^ n) ≥ alpha ^ n * |tau * (N : ℝ)| ^ n }).toReal ≤
          2 * (alpha ^ 2 / gamma_sq tau) * Real.exp (-(n : ℝ)) * |tau * (N : ℝ)|)

end Audit.A3370s10
