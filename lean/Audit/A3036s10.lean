import Mathlib

set_option autoImplicit false

namespace Audit.A3036s10

def Nseq (N₀ E₀ : ℚ) (i : ℕ) : ℚ :=
  N₀ + ((3 : ℚ) ^ i - 1) / 2 * E₀

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ N₀ E₀ : ℕ,
    (∀ i : ℕ, Nseq (N₀ : ℚ) (E₀ : ℚ) i =
      (N₀ : ℚ) + ((3 : ℚ) ^ i - 1) / 2 * (E₀ : ℚ)) ∧
    ∃ κ : ℚ,
      κ = ∑ i ∈ Finset.range n, Nseq (N₀ : ℚ) (E₀ : ℚ) i ∧
      κ = ((3 : ℚ) ^ n - 1) / 4 * (E₀ : ℚ) +
        (n : ℚ) * ((N₀ : ℚ) - (E₀ : ℚ) / 2)

end Audit.A3036s10
