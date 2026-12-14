import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3804s7

def claim_1 : Prop :=
  ∀ (N l : ℕ) (q : ℕ) (C : Finset (Finset (Fin N))),
    1 < q → 0 < l → l ≤ N / 2 →
    let lam := (l : ℝ) / (N : ℝ);
    let sizeC := (C.card : ℝ);
    let R := Real.log sizeC / (Real.log (q : ℝ) * (l : ℝ) * (N : ℝ));
    let D := 2 * (l : ℝ) * (1 - lam);
    let delta := D / (2 * (l : ℝ));
    (∀ (eps : ℝ), eps > 0 → ∃ (N0 : ℕ), N ≥ N0 →
      R ≤ (1 - delta / 2) * (1 - lam * (1 + delta / 2)) + eps) ∧
    (∀ (eps : ℝ), eps > 0 → ∃ (Cprime : Finset (Finset (Fin N))) (delta2 : ℝ),
      delta2 = delta ∧
      (let Rprime := Real.log (Cprime.card : ℝ) / (Real.log (q : ℝ) * (l : ℝ) * (N : ℝ));
       Rprime ≥ (1 - delta) * (1 - lam * (delta + 1)) - eps))

end Audit.A3804s7
