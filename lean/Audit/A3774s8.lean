import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s8

noncomputable def cDel {K : Type} [Field K] [Fintype K] [DecidableEq K] (c : K) (d : ℕ) (a b : K) : ℕ :=
  Fintype.card {x : K // (x + a) ^ d - c * x ^ d = b}

noncomputable def cOmega {K : Type} [Field K] [Fintype K] [DecidableEq K] (c : K) (d i : ℕ) : ℕ :=
  Fintype.card {b : K // cDel c d 1 b = i}

def isAPcN {K : Type} [Field K] [Fintype K] [DecidableEq K] (c : K) (d : ℕ) : Prop :=
  (∀ a b : K, cDel c d a b ≤ 2) ∧ ∃ a b : K, cDel c d a b = 2

noncomputable def specSum (a b : ℤ) (n : ℕ) : ℝ :=
  (((a : ℂ) + (b : ℂ) * Complex.I) ^ n + ((a : ℂ) - (b : ℂ) * Complex.I) ^ n).re

def claim_1 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Nat.Prime p →
    Odd p →
    1 ≤ n →
    Fintype.card K = p ^ n →
    (p ≡ 1 [MOD 4] ∨ (p ≡ 3 [MOD 4] ∧ Even n)) →
    ∀ a b : ℤ,
      (p : ℤ) = a ^ 2 + b ^ 2 →
      Even b →
      a + b ≡ 1 [ZMOD 4] →
      ∀ c : K,
        c ^ 2 = -1 →
        p ≡ 1 [MOD 4] →
        ((p ≡ 1 [MOD 8] ∨ p ≡ 5 [MOD 8]) ∧ Even n) →
        ((cOmega c ((p ^ n + 1) / 2) 0 : ℝ) =
          (1 / 8 : ℝ) * ((p : ℝ) ^ n + specSum a b n + 5) ∧
        (cOmega c ((p ^ n + 1) / 2) 1 : ℝ) =
          (1 / 4 : ℝ) * (3 * (p : ℝ) ^ n - specSum a b n - 5) ∧
        (cOmega c ((p ^ n + 1) / 2) 2 : ℝ) =
          (1 / 8 : ℝ) * ((p : ℝ) ^ n + specSum a b n + 5) ∧
        isAPcN c ((p ^ n + 1) / 2))

end Audit.A3774s8
