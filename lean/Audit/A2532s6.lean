import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2532s6

def stirlingFirstSigned : ℕ → ℕ → ℤ
  | 0, l => if l = 0 then 1 else 0
  | n + 1, l =>
      if l = 0 then
        -(n : ℤ) * stirlingFirstSigned n 0
      else
        stirlingFirstSigned n (l - 1) - (n : ℤ) * stirlingFirstSigned n l

noncomputable def fallingReal (A : ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, (A - (i : ℝ))

noncomputable def daeheeCoeff (n : ℕ) (A : ℝ) : ℝ :=
  (n.factorial : ℝ) *
    ∑ j ∈ Finset.range (n + 1),
      (((-1 : ℝ) ^ (n - j)) / (((n - j : ℕ) : ℝ) + 1)) *
        (fallingReal A j / (j.factorial : ℝ))

noncomputable def multipleDegenerateDaehee (n : ℕ) (lam : ℝ) (k : ℕ) : ℝ :=
  ∫ x in Set.pi Set.univ (fun _ : Fin k => Set.Icc (0 : ℝ) 1),
    daeheeCoeff n (lam * ∏ i, x i)

def claim_1 : Prop :=
  ∀ (n k : ℕ) (lam : ℝ), 1 ≤ k →
    multipleDegenerateDaehee n lam k =
      (1 / ((n : ℝ) + 1)) *
        ∑ m ∈ Finset.Icc 1 (n + 1),
          (lam ^ (m - 1) / (m : ℝ) ^ ((k : ℤ) - 1)) *
            (stirlingFirstSigned (n + 1) m : ℝ)

end Audit.A2532s6
