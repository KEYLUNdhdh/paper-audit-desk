import Mathlib

set_option autoImplicit false

namespace Audit.A2728s60

noncomputable def dLp (p : ℕ) : ℝ :=
  (p : ℝ)⁻¹ * ∏ q ∈ (Finset.range p).filter Nat.Prime, (1 - (q : ℝ)⁻¹)
noncomputable def fPrime (p : ℕ) : ℝ :=
  ((p : ℝ) * Real.log (p : ℝ))⁻¹
noncomputable def Pbig (n : ℕ) : ℕ :=
  (Nat.primeFactors n).max.getD 0
noncomputable def Lset (a : ℕ) : Set ℕ :=
  {n : ℕ | ∃ b : ℕ, n = b * a ∧
    ∀ p : ℕ, Nat.Prime p → p ∣ b → Pbig a ≤ p}
def Lprimitive (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → a' ∉ Lset a
noncomputable def AqSet (A : Set ℕ) (q : ℕ) : Set ℕ :=
  {a : ℕ | a ∈ A ∧ Nat.minFac a = q}
noncomputable def fSet (S : Set ℕ) : ℝ :=
  ∑' a : S, (((a : ℕ) : ℝ) * Real.log (((a : ℕ) : ℝ)))⁻¹
def claim_1 : Prop :=
  ∀ A : Set ℕ, (∀ a ∈ A, 1 < a) → Lprimitive A →
    ∀ q : ℕ, Nat.Prime q →
      fSet (AqSet A q) <
        max (fPrime q)
          (Real.exp Real.eulerMascheroniConstant * dLp q)

end Audit.A2728s60
