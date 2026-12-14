import Mathlib

set_option autoImplicit false

namespace Audit.A3306s71

noncomputable def innerSum (r k n : ℕ) (ζ : ℂ) : ℂ :=
  ∑ i : Fin r → Fin (k + 1), if ∑ j, (i j).1 = k then ((Nat.factorial k : ℂ) / ∏ j, (Nat.factorial (i j).1 : ℂ)) * (∑ j, ζ ^ j.1 * ((i j).1 : ℂ)) ^ n else 0
noncomputable def claim_1 : Prop :=
  ∀ (r α n : ℕ) (ζ : ℂ) (W : ℕ → ℕ → ℕ → ℂ), 0 < r → 0 < α → IsPrimitiveRoot ζ r →
    W r α n = ∑ k ∈ Finset.range (n + 1), (-1 / (r : ℂ)) ^ k * (Nat.choose (α + k - 1) k : ℂ) * innerSum r k n ζ * ∑ l ∈ Finset.range (n - k + 1), (Nat.choose (α + k + l - 1) l : ℂ)

end Audit.A3306s71
