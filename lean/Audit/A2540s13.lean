import Mathlib

set_option autoImplicit false

namespace Audit.A2540s13

noncomputable def epsilonK (k : ℕ) : ℝ :=
  1 / ((2 : ℝ) ^ k * (Nat.factorial (k + 4) : ℝ))

noncomputable def Rof (k N : ℕ) : ℝ :=
  (N : ℝ) ^ (((k : ℝ) * (2 : ℝ) ^ (k + 4))⁻¹)

noncomputable def Wof (wN : ℝ) : ℕ :=
  ∏ p ∈ Finset.filter (fun p => Nat.Prime p ∧ (p : ℝ) ≤ wN) (Finset.Icc 2 (Nat.floor wN)), p

noncomputable def LambdaR (R : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 (Nat.floor R), if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (R / (d : ℝ)) else 0

noncomputable def nuVal (k N : ℕ) (wN : ℝ) (n : ℕ) : ℝ :=
  if epsilonK k * (N : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * epsilonK k * (N : ℝ) then
    (Nat.totient (Wof wN) : ℝ) / (Wof wN : ℝ) * (LambdaR (Rof k N) (Wof wN * n + 1)) ^ 2 / Real.log (Rof k N)
  else 1

noncomputable def expectNu (k N : ℕ) (wN : ℝ) : ℝ :=
  (∑ n ∈ Finset.range N, nuVal k N wN n) / (N : ℝ)

def claim_1 : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
  ∀ (w : ℕ → ℝ),
    (∀ M : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → M ≤ w N) →
    (∀ δ : ℝ, 0 < δ → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      |w N / Real.log (Real.log (N : ℝ))| < δ) →
    ∀ ε : ℝ, 0 < ε →
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Nat.Prime N →
        |expectNu k N (w N) - 1| < ε

end Audit.A2540s13
