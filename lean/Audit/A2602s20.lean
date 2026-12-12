import Mathlib

set_option autoImplicit false

namespace Audit.A2602s20

noncomputable def xi3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

def seqZ (p n i : ℕ) : ZMod 3 :=
  let a : ZMod 3 := Nat.cast i
  let b : ZMod 3 := Nat.cast (i / 3)
  let c : ZMod 3 := Nat.cast (i / 9)
  let p1 : ZMod 3 := Nat.cast p
  let p2 : ZMod 3 := Nat.cast (p / 3)
  let nn : ZMod 3 := Nat.cast n
  2 * a * b + (a + 2 * b + c) + (b ^ 2 + 2 * c ^ 2) + nn * a + (p1 * b + p2 * c) + 0

noncomputable def accf (a b : ℕ → ZMod 3) (τ : ℤ) : ℂ :=
  if 0 ≤ τ ∧ τ ≤ 26 then
    ∑ i ∈ Finset.range (27 - τ.toNat), xi3 ^ (((a i).val : ℤ) - ((b (i + τ.toNat)).val : ℤ))
  else if -26 ≤ τ ∧ τ ≤ -1 then
    ∑ i ∈ Finset.range (27 - Int.natAbs τ), xi3 ^ (((a (i + Int.natAbs τ)).val : ℤ) - ((b i).val : ℤ))
  else
    0

noncomputable def famCorr (r t : ℕ) (τ : ℤ) : ℂ :=
  ∑ n ∈ Finset.range 3, accf (seqZ r n) (seqZ t n) τ

def claim_1 : Prop :=
  ∀ r t : ℕ, r < 9 → t < 9 →
    ∀ τ : ℤ,
      (r = t ∧ τ = 0 → famCorr r t τ = 81) ∧
      (r = t ∧ 1 ≤ |τ| ∧ |τ| ≤ 8 → famCorr r t τ = 0) ∧
      (r ≠ t ∧ |τ| ≤ 8 → famCorr r t τ = 0)

end Audit.A2602s20
