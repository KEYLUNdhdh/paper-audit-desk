import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4011s3

open Filter Finset MeasureTheory
open scoped Topology

noncomputable def nikL (i : ℕ) (w : ℂ) : ℂ :=
  ∑' k : ℕ, w^k / ((k:ℂ)+1)^i

noncomputable def padeSeries (a b n k : ℕ) : ℂ :=
  (∏ h ∈ range (a*n+b-1), ((k:ℂ)-h)) /
    ((∏ h ∈ Icc 1 n, ((k:ℂ)+h)^a) * ((k:ℂ)+n+1)^b)

noncomputable def padeForm (a : ℕ) (Q : ℕ → Polynomial ℂ) (z : ℂ) : ℂ :=
  (Q 0).eval z + ∑ i ∈ Icc 1 a, (Q i).eval z * nikL i z⁻¹

def claim_1 : Prop :=
  ∀ a b n : ℕ, 1 ≤ b → b ≤ a →
    ∃ Q : ℕ → Polynomial ℂ,
      (∀ i ≤ a, if 1 ≤ i ∧ i ≤ b then (Q i).degree ≤ n else (Q i).degree < n) ∧
      (∀ z : ℂ, 1 < ‖z‖ →
        HasSum (fun k => padeSeries a b n k * (z⁻¹)^k) (padeForm a Q z)) ∧
      ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
        ∀ᶠ w in 𝓝[≠] (0 : ℂ), padeForm a Q w⁻¹ = w^(a*n+b-1) * H w

end Audit.A4011s3
