import Mathlib

set_option autoImplicit false

namespace Audit.A2675s6

noncomputable def phase (N n : ℕ) (x1 x2 x3 x4 : ℝ) : ℝ :=
  (n : ℝ) * x1 + (n : ℝ) ^ 2 * x2 + Real.sqrt (N : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * x3 + Real.sqrt (N : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) * x4

noncomputable def esum (N : ℕ) (I : Finset ℕ) (x1 x2 x3 x4 : ℝ) : ℂ :=
  ∑ n ∈ I, Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I * (phase N n x1 x2 x3 x4 : ℂ))

def ivMain (Ns M0 : ℕ) : Finset ℕ :=
  Finset.Ico Ns (Ns + M0)

def ivSub (Ns M1 s1 : ℕ) : Finset ℕ :=
  Finset.Ico (Ns + (s1 - 1) * M1) (Ns + s1 * M1)

noncomputable def int12 (N : ℕ) (I : Finset ℕ) : ℝ :=
  ∫ x1 in Set.Icc (0 : ℝ) 1, ∫ x2 in Set.Icc (0 : ℝ) 1, ∫ x3 in Set.Icc (-1 : ℝ) 1, ∫ x4 in Set.Icc (-1 : ℝ) 1, ‖esum N I x1 x2 x3 x4‖ ^ 12

noncomputable def int66 (N : ℕ) (I J : Finset ℕ) : ℝ :=
  ∫ x1 in Set.Icc (0 : ℝ) 1, ∫ x2 in Set.Icc (0 : ℝ) 1, ∫ x3 in Set.Icc (-1 : ℝ) 1, ∫ x4 in Set.Icc (-1 : ℝ) 1, ‖esum N I x1 x2 x3 x4‖ ^ 6 * ‖esum N J x1 x2 x3 x4‖ ^ 6

def claim_1 : Prop :=
  ∀ (N K Ns M0 M1 : ℕ),
    0 < K →
    0 < M1 →
    100 * M0 < Ns →
    Ns + M0 ≤ N →
    M0 = K * M1 →
    (M1 : ℝ) = (M0 : ℝ) / (K : ℝ) →
    int12 N (ivMain Ns M0) ≤
      (4 : ℝ) ^ 12 * (∑ s1 ∈ Finset.Icc 1 K, int12 N (ivSub Ns M1 s1)) +
      (K : ℝ) ^ 18 * (∑ s1 ∈ Finset.Icc 1 K, ∑ s2 ∈ Finset.Icc 1 K, if (2 : ℤ) ≤ |(s1 : ℤ) - (s2 : ℤ)| then int66 N (ivSub Ns M1 s1) (ivSub Ns M1 s2) else 0)

end Audit.A2675s6
