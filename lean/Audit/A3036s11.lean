import Mathlib

set_option autoImplicit false

namespace Audit.A3036s11

def claim_1 : Prop :=
  ∀ (n : ℕ), n > 0 →
  ∀ (ι : Type) (Nprime : Finset ι) (di : ℝ) (d : ι → ℝ) (psiPrime : ι → ℝ) (lam psi_i : ℝ),
    lam ≠ 3 / 2 →
    (1 - lam) ^ 2 * psi_i = psi_i / 4 + (3 - 2 * lam) / 4 *
      (∑ j' ∈ Nprime, (1 / Real.sqrt (di * d j')) * psiPrime j') →
    (1 - 2 * lam) * psi_i =
      ∑ j' ∈ Nprime, (1 / Real.sqrt (di * d j')) * psiPrime j'

end Audit.A3036s11
