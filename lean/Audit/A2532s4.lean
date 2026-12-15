import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2532s4

noncomputable def fallDeg (lam x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => fallDeg lam x n * (x - (n : ℝ) * lam)

noncomputable def fallOrd (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => fallOrd x n * (x - (n : ℝ))

noncomputable def DaeheeDeg (lam x : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (Nat.choose n k : ℝ) * (fallOrd (lam - 1) k / ((k : ℝ) + 1)) * fallOrd x (n - k)

noncomputable def betaStep (lam x : ℝ) (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  fallDeg lam x m - (∑ j ∈ Finset.range m,
    (Nat.choose (m + 1) j : ℝ) * fallDeg lam 1 (m + 1 - j) * f j) / ((m : ℝ) + 1)

noncomputable def betaIter (lam x : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | t + 1 => betaStep lam x (betaIter lam x t)

noncomputable def betaDeg (lam x : ℝ) (m : ℕ) : ℝ :=
  betaIter lam x (m + 1) m

noncomputable def S1lam (lam : ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => (if k = 0 then 0 else S1lam lam n (k - 1)) + ((k : ℝ) * lam - (n : ℝ)) * S1lam lam n k

noncomputable def claim_1 : Prop :=
  ∀ (lam x : ℝ) (n : ℕ),
    DaeheeDeg lam x n = ∑ m ∈ Finset.range (n + 1), betaDeg lam x m * S1lam lam n m

end Audit.A2532s4
