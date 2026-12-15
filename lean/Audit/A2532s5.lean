import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2532s5

noncomputable def fallDeg (lam x : ℝ) (m : ℕ) : ℝ :=
  ∏ i ∈ Finset.range m, (x - (i : ℝ) * lam)

noncomputable def fallOrd (x : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (x - (i : ℝ))

noncomputable def stirling1Deg (lam : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun l => if l = 0 then 1 else 0
  | n + 1 =>
      fun l =>
        (if l = 0 then 0 else stirling1Deg lam n (l - 1)) +
          ((l : ℝ) * lam - (n : ℝ)) * stirling1Deg lam n l

noncomputable def daeheeDeg (n : ℕ) (lam x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (Nat.choose n k : ℝ) * (stirling1Deg lam (k + 1) 1 / ((k : ℝ) + 1)) * fallOrd x (n - k)

def claim_1 : Prop :=
  ∀ (n : ℕ) (lam x : ℝ),
    daeheeDeg n lam x =
      (1 / ((n : ℝ) + 1)) *
        ∑ m ∈ Finset.range (n + 1),
          ((m : ℝ) + 1) * fallDeg lam x m * stirling1Deg lam (n + 1) (m + 1)

end Audit.A2532s5
