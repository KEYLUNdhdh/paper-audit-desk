import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2504s7

abbrev Qmod (n : ℕ) : Type :=
  Polynomial (ZMod 4) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 4)) ^ n - 1}

abbrev Rrs (r s : ℕ) : Type :=
  Qmod r × Qmod s

def claim_1 : Prop :=
  ∀ (r s t1 t2 : ℕ) (f1 g1 h1 : Polynomial (ZMod 4)) (C : Submodule (ZMod 4) (Rrs r s)),
    Odd r → Odd s → 0 < r → 0 < s →
    g1 ∣ f1 → f1 ∣ (Polynomial.X : Polynomial (ZMod 4)) ^ r - 1 →
    Polynomial.natDegree f1 = t1 → Polynomial.natDegree g1 = t2 →
    f1 * h1 = (Polynomial.X : Polynomial (ZMod 4)) ^ r - 1 →
    (∀ y : Rrs r s, y ∈ C →
      (Ideal.Quotient.mk _ (Polynomial.X : Polynomial (ZMod 4)) * y.1,
       Ideal.Quotient.mk _ (Polynomial.X : Polynomial (ZMod 4)) * y.2) ∈ C) →
    C = Submodule.span (ZMod 4)
      {y : Rrs r s | ∃ i : ℕ,
        y = (Ideal.Quotient.mk _ ((Polynomial.X : Polynomial (ZMod 4)) ^ i * (f1 + 2 * g1)),
             Ideal.Quotient.mk _ (0 : Polynomial (ZMod 4)))} →
    (∀ T : Set (Rrs r s),
      T ⊆ {y : Rrs r s | ∃ i : ℕ, i < r - t1 ∧
        y = (Ideal.Quotient.mk _ ((Polynomial.X : Polynomial (ZMod 4)) ^ i * (f1 + 2 * g1)),
             Ideal.Quotient.mk _ (0 : Polynomial (ZMod 4)))} ∪
          {y : Rrs r s | ∃ i : ℕ, i < t1 - t2 ∧
        y = (Ideal.Quotient.mk _ ((Polynomial.X : Polynomial (ZMod 4)) ^ i * (2 * h1 * g1)),
             Ideal.Quotient.mk _ (0 : Polynomial (ZMod 4)))} →
      Submodule.span (ZMod 4) T = C →
      T = {y : Rrs r s | ∃ i : ℕ, i < r - t1 ∧
        y = (Ideal.Quotient.mk _ ((Polynomial.X : Polynomial (ZMod 4)) ^ i * (f1 + 2 * g1)),
             Ideal.Quotient.mk _ (0 : Polynomial (ZMod 4)))} ∪
          {y : Rrs r s | ∃ i : ℕ, i < t1 - t2 ∧
        y = (Ideal.Quotient.mk _ ((Polynomial.X : Polynomial (ZMod 4)) ^ i * (2 * h1 * g1)),
             Ideal.Quotient.mk _ (0 : Polynomial (ZMod 4)))}) ∧
    (Submodule.span (ZMod 4)
      ({y : Rrs r s | ∃ i : ℕ, i < r - t1 ∧
        y = (Ideal.Quotient.mk _ ((Polynomial.X : Polynomial (ZMod 4)) ^ i * (f1 + 2 * g1)),
             Ideal.Quotient.mk _ (0 : Polynomial (ZMod 4)))} ∪
       {y : Rrs r s | ∃ i : ℕ, i < t1 - t2 ∧
        y = (Ideal.Quotient.mk _ ((Polynomial.X : Polynomial (ZMod 4)) ^ i * (2 * h1 * g1)),
             Ideal.Quotient.mk _ (0 : Polynomial (ZMod 4)))}) = C ∧
     Nonempty (C ≃ₗ[ZMod 4] Submodule.span (ZMod 4)
      {y : Qmod r | ∃ i : ℕ, i < r - t1 ∧
        y = Ideal.Quotient.mk _ ((Polynomial.X : Polynomial (ZMod 4)) ^ i * (f1 + 2 * g1))})) ∧
    Nat.card C = 4 ^ (r - t1) * 2 ^ (t1 - t2)

end Audit.A2504s7
