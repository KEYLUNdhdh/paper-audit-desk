import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s3

def claim_1 : Prop :=
  ∀ (Hminus H PH : ℕ → ℕ) (eps : ℝ)
      (condProb entropyY entropyYcond : ℕ → ℝ)
      (Ex : ∀ n : ℕ, Finset (ZMod (PH n))),
    Filter.Tendsto Hminus Filter.atTop Filter.atTop →
    (∀ n : ℕ, Hminus n ≤ H n) →
    (∀ n : ℕ, 1 < H n) →
    (∀ n : ℕ, 0 < PH n) →
    0 < eps →
    Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ => entropyY n - entropyYcond n)
      (fun n : ℕ => (H n : ℝ) / Real.log (H n : ℝ)) →
    Filter.Tendsto (fun n : ℕ => entropyY n - Real.log (PH n : ℝ))
      Filter.atTop (nhds 0) →
    (∀ n : ℕ,
      ((Ex n).card : ℝ) ≤
        Real.exp (-(eps ^ 7) * (H n : ℝ) / Real.log (H n : ℝ)) * (PH n : ℝ)) →
    Asymptotics.IsLittleO Filter.atTop condProb (fun _ : ℕ => (1 : ℝ))

end Audit.A3478s3
