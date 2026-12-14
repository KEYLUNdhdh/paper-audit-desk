import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s24

def hammingWeight {F : Type} [Zero F] [DecidableEq F] {n : ℕ} (v : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

def claim_1 : Prop :=
  ∀ (p s m q r N n N₁ m₀ : ℕ),
    Nat.Prime p → 0 < s → 0 < m → q = p ^ s → r = q ^ m →
    0 < N → N ∣ r - 1 → n = (r - 1) / N →
    N₁ = Nat.gcd ((r - 1) / (q - 1)) N →
    m₀ = orderOf (q : ZMod n) →
    ∀ (F K : Type) [Field F] [Field K] [Fintype F] [Fintype K] [DecidableEq F]
      [Algebra F K] [Module.Finite F K] [Module.Free F K],
      Fintype.card F = q → Fintype.card K = r →
      ∃ (α θ : K), α ^ N = θ ∧ orderOf α = r - 1 ∧
        (q ^ m - 1) / N = n ∧
        (∀ β : K, β ≠ 0 →
          (q - 1) * ⌈((r : ℝ) - (⌊(((N₁ - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ))⌋₊ : ℝ)) / ((q : ℝ) * (N : ℝ))⌉₊ ≤
            hammingWeight (fun i : Fin n => Algebra.trace F K (β * θ ^ i.val)) ∧
          hammingWeight (fun i : Fin n => Algebra.trace F K (β * θ ^ i.val)) ≤
            (q - 1) * ⌊((r : ℝ) + (⌊(((N₁ - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ))⌋₊ : ℝ)) / ((q : ℝ) * (N : ℝ))⌋₊) ∧
        (N₁ * (N₁ - 1) < r → m₀ = m)

end Audit.A3443s24
