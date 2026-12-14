import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3608s6

noncomputable def p_val (n s q : ℝ) : ℝ := (s - q / n) / (q - q / n)

noncomputable def R_c_expr (n s q : ℝ) : ℝ :=
  let p := p_val n s q
  q / (n * p) ^ 2 * ((1 - p) ^ (n + 1) + (n - 1) * p * (1 - p) - (1 - p) ^ 2)

noncomputable def R_u_expr (s q : ℝ) : ℝ := q * (1 - s / q)

noncomputable def claim_1 : Prop :=
  ∀ (c : ℝ), c > 0 → c < 1 →
  ∀ (n s q : ℕ → ℝ),
    (∀ᶠ k in Filter.atTop, n k > 1) →
    (∀ᶠ k in Filter.atTop, q k > 1) →
    (∀ᶠ k in Filter.atTop, s k < q k) →
    (∀ᶠ k in Filter.atTop, q k / n k < s k) →
    Filter.Tendsto (fun k => s k / q k) Filter.atTop (nhds c) →
    Filter.Tendsto (fun k => n k / q k) Filter.atTop (nhds 0) →
    Filter.Tendsto (fun k => n k) Filter.atTop Filter.atTop →
    Filter.Tendsto (fun k => q k) Filter.atTop Filter.atTop →
    Filter.Tendsto (fun k => R_c_expr (n k) (s k) (q k) * n k * s k / (q k * R_u_expr (s k) (q k)))
      Filter.atTop (nhds 1)

end Audit.A3608s6
