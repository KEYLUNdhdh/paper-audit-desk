import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s17

noncomputable def wReal (n : ℕ) : ℝ :=
  (1 / 10) * Real.log (Real.log (Real.log (n : ℝ)))

noncomputable def WReal (n : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (Nat.ceil (wReal n))).filter Nat.Prime, (p : ℝ)

def claim_1 : Prop :=
  ∀ M : ℝ, 0 < M →
    ∀ primes : ℕ → Finset ℕ,
      (∀ n, ∀ p ∈ primes n, Nat.Prime p) →
      (∀ n, ∏ p ∈ primes n, (p : ℝ) ≤ M * (WReal n) ^ M) →
      Filter.Tendsto
        (fun n =>
          ∑ p ∈ (primes n).filter (fun p => Nat.ceil (wReal n) ≤ p), (1 : ℝ) / (p : ℝ))
        Filter.atTop (nhds 0)

end Audit.A3138s17
