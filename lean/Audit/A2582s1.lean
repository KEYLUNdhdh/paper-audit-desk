import Mathlib

set_option autoImplicit false

namespace Audit.A2582s1

noncomputable def xiQ (q : Nat) : Complex :=
  Complex.exp (2 * (Real.pi : Complex) * Complex.I / (q : Complex))

noncomputable def Rcorr (q L : Nat) (a b : Nat → Int) (tau : Int) : Complex :=
  if 0 ≤ tau ∧ tau ≤ (L : Int) - 1 then
    ∑ i ∈ Finset.range (L - tau.toNat), xiQ q ^ (a i - b (i + tau.toNat))
  else if 1 - (L : Int) ≤ tau ∧ tau ≤ -1 then
    ∑ i ∈ Finset.range (L - (-tau).toNat), xiQ q ^ (a (i + (-tau).toNat) - b i)
  else
    0

def claim_1 : Prop :=
  ∀ (q L : Nat) (a b : Nat → Int) (tau : Int),
    (∀ i : Nat, i < L → 0 ≤ a i ∧ a i < (q : Int)) →
    (∀ i : Nat, i < L → 0 ≤ b i ∧ b i < (q : Int)) →
    Rcorr q L b a (-tau) = star (Rcorr q L a b tau)

end Audit.A2582s1
