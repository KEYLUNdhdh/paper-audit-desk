import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s66

noncomputable def lehmerGen (r α n : ℕ) (ζ : ℂ) : ℂ :=
  ((deriv)^[n] (fun t : ℂ => ((r : ℂ) / ∑ j ∈ Finset.range r, Complex.exp ((ζ ^ j) * t)) ^ α)) 0

def claim_1 : Prop :=
  ∀ (r α n : ℕ) (ζ : ℂ), 0 < r → 0 < α → IsPrimitiveRoot ζ r →
    lehmerGen r α n ζ =
      ∑ k ∈ Finset.range (n + 1),
        (-(1 : ℂ) / (r : ℂ)) ^ k *
          (Nat.choose (α + k - 1) k : ℂ) *
          (Nat.choose (α + n) (n - k) : ℂ) *
          ∑ i ∈ (Fintype.piFinset (fun _ : Fin r => Finset.range (k + 1))).filter
              (fun i => ∑ j : Fin r, i j = k),
            (Nat.factorial k : ℂ) /
              ∏ j : Fin r, (Nat.factorial (i j) : ℂ) *
              (∑ j : Fin r, (ζ ^ (j : ℕ)) * (i j : ℂ)) ^ n

end Audit.A3306s66
