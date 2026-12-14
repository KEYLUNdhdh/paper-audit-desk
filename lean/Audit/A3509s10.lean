import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3509s10

open Polynomial Finset

noncomputable def bitCoeff (K : Type) [Field K] (i l : ℕ) : K :=
  if i.testBit l then 1 else 0

noncomputable def normW (K : Type) [Field K] (W : ℕ → Polynomial K) (ω : ℕ → K) (j : ℕ) : Polynomial K :=
  C ((W j).eval (ω (2 ^ j)))⁻¹ * W j

noncomputable def Xpoly (K : Type) [Field K] (r : ℕ) (W : ℕ → Polynomial K) (ω : ℕ → K) (i : ℕ) : Polynomial K :=
  ∏ j ∈ Finset.range r, (normW K W ω j) ^ (if i.testBit j then 1 else 0)

noncomputable def Iset (r i : ℕ) : Finset ℕ :=
  (Finset.range r).filter (fun j => i.testBit j)

noncomputable def WprimeScalar (K : Type) [Field K] (W : ℕ → Polynomial K) (ω : ℕ → K) (l : ℕ) : K :=
  (∏ j ∈ Finset.Ico 1 (2 ^ l), ω j) / (W l).eval (ω (2 ^ l))

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] (r : ℕ) (hr : 1 ≤ r) (ω : ℕ → K)
    (W : ℕ → Polynomial K) (i : ℕ) (hi : i < 2 ^ r),
    (∀ l, derivative (W l) = C (∏ j ∈ Finset.Ico 1 (2 ^ l), ω j)) →
    Xpoly K r W ω i =
      (∑ l ∈ Finset.range r,
        C (bitCoeff K i l) *
          (C ((W l).eval (ω (2 ^ l)))⁻¹ * derivative (W l) *
            ∏ j ∈ (Finset.range r).erase l,
              (normW K W ω j) ^ (if i.testBit j then 1 else 0))) ∧
    (∑ l ∈ Finset.range r,
        C (bitCoeff K i l) *
          (C ((W l).eval (ω (2 ^ l)))⁻¹ * derivative (W l) *
            ∏ j ∈ (Finset.range r).erase l,
              (normW K W ω j) ^ (if i.testBit j then 1 else 0))) =
      ∑ l ∈ Iset r i, C (WprimeScalar K W ω l) * Xpoly K r W ω (i - 2 ^ l)

end Audit.A3509s10
