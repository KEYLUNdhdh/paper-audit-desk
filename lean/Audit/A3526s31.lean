import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s31

noncomputable def c_val : ℝ := 1666 / 1000

noncomputable def delta_val : ℝ := 1 / 1000000

noncomputable def phi (k i : ℕ) (c : ℝ) : ℝ :=
  let ki := (Nat.choose k (i + 1) : ℝ)
  let ii := ((i : ℝ) + 1)
  let base := c * ((k : ℝ) - 1) - ii
  let exp := (k - i - 1 : ℕ)
  let denom := (c * ((k : ℝ) - 1)) ^ k
  ki * ((i : ℝ) ^ (i + 1)) * (base ^ exp) / denom

noncomputable def rho (k i : ℕ) : ℝ :=
  if i = 1 ∨ i = 2 then 0
  else if i = 3 then 6 / 10
  else 1

noncomputable def sum_phi (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (k - 1), rho k i * phi k i c_val

noncomputable def sum_phi_weighted (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (k - 1), ((i + 1 : ℝ) / (i : ℝ)) * rho k i * phi k i c_val

noncomputable def consistency_lhs (k : ℕ) : ℝ :=
  (c_val - 1) / (c_val * (1 - Real.exp (-((k : ℝ) - 1) / (c_val * ((k : ℝ) - 1) - 1))))

noncomputable def consistency_rhs (k : ℕ) : ℝ :=
  sum_phi k / sum_phi_weighted k

noncomputable def robustness_rhs (k : ℕ) : ℝ :=
  ((c_val - 1) * (k : ℝ)) / (c_val ^ 2 * ((k : ℝ) - 1)) - delta_val

def claim_1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 10 →
    consistency_lhs k - consistency_rhs k ≥ 7 / 1000 ∧
    robustness_rhs k - sum_phi k ≥ 8 / 100

end Audit.A3526s31
