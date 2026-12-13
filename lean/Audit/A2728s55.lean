import Mathlib

set_option autoImplicit false

namespace Audit.A2728s55

noncomputable def muR (x : ℝ) : ℝ :=
  Real.exp Real.eulerMascheroniConstant * Real.log x *
    ∏ p ∈ (Finset.range ⌊x⌋₊).filter Nat.Prime, (1 - (p : ℝ)⁻¹)
noncomputable def Msup (x : ℝ) : ℝ :=
  ⨆ y : ℝ, ⨆ _ : x ≤ y, muR y
noncomputable def minf (q : ℕ) : ℝ :=
  ⨅ p : ℕ, ⨅ _ : Nat.Prime p ∧ q ≤ p, muR (p : ℝ)
noncomputable def dLp (p : ℕ) : ℝ :=
  (p : ℝ)⁻¹ * ∏ q ∈ (Finset.range p).filter Nat.Prime, (1 - (q : ℝ)⁻¹)
noncomputable def fPrime (p : ℕ) : ℝ :=
  ((p : ℝ) * Real.log (p : ℝ))⁻¹
noncomputable def bPrime (p : ℕ) : ℝ :=
  Real.pi / 4 * Msup (p : ℝ) * muR (p : ℝ) / (minf p) ^ 2
noncomputable def Mconst : ℝ := Msup (2 * 10 ^ 9)
noncomputable def C2val : ℝ :=
  ∑' p : {p : ℕ // Nat.Prime p ∧ 23 < p}, bPrime p.1 * fPrime p.1
noncomputable def C1val : ℝ :=
  ∑ p ∈ (Finset.range 24).filter (fun p => Nat.Prime p ∧ 2 < p ∧ p ≤ 23),
    bPrime p * fPrime p
def claim_1 : Prop :=
  Mconst = 1.001 ∧
  C2val = Real.pi / 4 * Real.exp Real.eulerMascheroniConstant *
      ∑' p : {p : ℕ // Nat.Prime p ∧ 23 < p},
        Msup (p.1 : ℝ) / (minf p.1) ^ 2 * dLp p.1 ∧
  C2val ≤ Real.pi / 4 * (Mconst * Real.exp Real.eulerMascheroniConstant) /
      (muR 23) ^ 2 *
    ∏ p ∈ (Finset.range 24).filter (fun p => Nat.Prime p ∧ p ≤ 23),
      (1 - (p : ℝ)⁻¹) ∧
  (Real.pi / 4 * (Mconst * Real.exp Real.eulerMascheroniConstant) /
      (muR 23) ^ 2 *
    ∏ p ∈ (Finset.range 24).filter (fun p => Nat.Prime p ∧ p ≤ 23),
      (1 - (p : ℝ)⁻¹)) = 0.251135 ∧
  C1val = ∑ p ∈ (Finset.range 24).filter (fun p => Nat.Prime p ∧ 2 < p ∧ p ≤ 23),
      Real.pi / 4 * Mconst / (minf p) ^ 2 *
        Real.exp Real.eulerMascheroniConstant * dLp p ∧
  C1val = Real.pi / 4 * Mconst * Real.exp Real.eulerMascheroniConstant *
      0.39012 ∧
  C1val = 0.5463 ∧
  (∑ p ∈ (Finset.range 24).filter (fun p => Nat.Prime p ∧ 2 < p ∧ p ≤ 23),
      (minf p)⁻¹ ^ 2 * dLp p) =
    (muR 7)⁻¹ ^ 2 *
      ∑ p ∈ (Finset.range 24).filter (fun p => Nat.Prime p ∧ 2 < p ∧ p ≤ 7), dLp p +
    (muR 19)⁻¹ ^ 2 *
      ∑ p ∈ (Finset.range 24).filter (fun p => Nat.Prime p ∧ 7 < p ∧ p ≤ 19), dLp p +
    (muR 23)⁻¹ ^ 2 * dLp 23 ∧
  (∑ p ∈ (Finset.range 24).filter (fun p => Nat.Prime p ∧ 2 < p ∧ p ≤ 23),
      (minf p)⁻¹ ^ 2 * dLp p) = 0.390126 ∧
  C1val + C2val < 0.80

end Audit.A2728s55
