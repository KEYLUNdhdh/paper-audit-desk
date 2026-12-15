import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2532s3

noncomputable def fallingFact (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => fallingFact x n * (x - (n : ℝ))

noncomputable def fallingLamFact (lam x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => fallingLamFact lam x n * (x - (n : ℝ) * lam)

noncomputable def stirling2Lam (lam : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun m => if m = 0 then 1 else 0
  | n + 1 => fun m => (if m = 0 then 0 else stirling2Lam lam n (m - 1)) + ((m : ℝ) - (n : ℝ) * lam) * stirling2Lam lam n m

noncomputable def logLamCoeff (lam : ℝ) (n : ℕ) : ℝ :=
  (∏ i ∈ Finset.range n, (lam - ((i : ℝ) + 1))) / (Nat.factorial (n + 1) : ℝ)

noncomputable def daeheePolyLam (lam x : ℝ) (n : ℕ) : ℝ :=
  (Nat.factorial n : ℝ) * ∑ m ∈ Finset.range (n + 1), logLamCoeff lam m * (fallingFact x (n - m) / (Nat.factorial (n - m) : ℝ))

noncomputable def expLamCoeff (lam x : ℝ) (n : ℕ) : ℝ :=
  fallingLamFact lam x n / (Nat.factorial n : ℝ)

noncomputable def invDenCoeff (lam : ℝ) (n : ℕ) : ℝ :=
  fallingLamFact lam 1 (n + 1) / (Nat.factorial (n + 1) : ℝ)

noncomputable def betaIter (lam x : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun m => if m = k then expLamCoeff lam x k - ∑ j ∈ Finset.range k, betaIter lam x k j * invDenCoeff lam (k - j) else betaIter lam x k m

noncomputable def betaCoeff (lam x : ℝ) (n : ℕ) : ℝ :=
  betaIter lam x (n + 1) n

noncomputable def bernoulliLamPoly (lam x : ℝ) (n : ℕ) : ℝ :=
  (Nat.factorial n : ℝ) * betaCoeff lam x n

def claim_1 : Prop :=
  ∀ (lam x : ℝ) (n : ℕ), bernoulliLamPoly lam x n = ∑ m ∈ Finset.range (n + 1), daeheePolyLam lam x m * stirling2Lam lam n m

end Audit.A2532s3
