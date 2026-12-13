import Mathlib

set_option autoImplicit false

namespace Audit.A3070s7

structure WeightDistribution where
  zeroFrequency : ℚ
  n2Frequency : ℚ
  singleWeight : Nat → ℂ
  singleFrequency : Nat → ℚ
  jointWeight : Nat → Nat → ℂ
  jointFrequency : Nat → Nat → ℚ

noncomputable def claim_1 : Prop :=
  ∀ (q m r n2 N0 N2 d2 p s : Nat)
    (eta : Nat → Nat → Nat → ℂ),
    Nat.Prime p ∧ 1 ≤ s ∧ q = p ^ s ∧
    1 ≤ m ∧ r = q ^ m ∧
    1 ≤ n2 ∧ 1 ≤ N2 ∧
    r - 1 = n2 * N2 ∧
    N0 = (r - 1) / (q - 1) ∧
    d2 = Nat.gcd N0 N2 ∧
    1 ≤ d2 ∧
    Nat.gcd 1 n2 = 1 →
    ∀ (A B : Type)
      (trace : A → Nat)
      (codeword : A → B → Nat),
      (∀ (a1 a2 : A) (b : B),
        trace a1 = trace a2 → codeword a1 b = codeword a2 b) →
      ∃ D : WeightDistribution,
        D.zeroFrequency = 1 ∧
        D.n2Frequency = (q - 1 : ℚ) ∧
        (∀ j : Nat, j < d2 →
          D.singleWeight j =
            ((q : ℂ) - 1) * n2 / q -
              ((q : ℂ) - 1) * d2 / (q * N2) * eta d2 r j ∧
          D.singleFrequency j = (r - 1 : ℚ) / d2) ∧
        (∀ (j l : Nat),
          j < N2 ∧ l < N2 / d2 →
          D.jointWeight j l =
            ((q : ℂ) - 1) * n2 / q -
              (1 / q) *
                Finset.sum (Finset.range (N2 / d2))
                  (fun i =>
                    eta N2 r (N0 * i + j) * eta (N2 / d2) q (i + l)) ∧
          D.jointFrequency j l =
            (d2 : ℚ) * (q - 1) * (r - 1) / (N2 ^ 2))

end Audit.A3070s7
