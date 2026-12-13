import Mathlib

set_option autoImplicit false

namespace Audit.A2582s20

noncomputable def xi3 : ℂ := Complex.exp (Complex.I * 2 * Real.pi / 3)

def sseq (p n i : ℕ) : ZMod 3 :=
  let a1 : ZMod 3 := ((i % 3 : ℕ) : ZMod 3)
  let a2 : ZMod 3 := (((i / 3) % 3 : ℕ) : ZMod 3)
  let a3 : ZMod 3 := (((i / 9) % 3 : ℕ) : ZMod 3)
  let b1 : ZMod 3 := ((p % 3 : ℕ) : ZMod 3)
  let b2 : ZMod 3 := (((p / 3) % 3 : ℕ) : ZMod 3)
  let nn : ZMod 3 := (n : ZMod 3)
  2 * a1 * a2 + 1 * a1 + 2 * a2 + 1 * a3 + 0 * a1 ^ 2 + 1 * a2 ^ 2
    + 2 * a3 ^ 2 + nn * a1 + 1 * (b1 * a2 + b2 * a3)

noncomputable def Rseq (a b : ℕ → ZMod 3) (τ : ℤ) : ℂ :=
  if 0 ≤ τ ∧ τ ≤ 26 then
    (∑ i ∈ Finset.range (27 - τ.toNat),
      xi3 ^ (((a i).val : ℤ) - ((b (i + τ.toNat)).val : ℤ)))
  else if -26 ≤ τ ∧ τ ≤ -1 then
    (∑ i ∈ Finset.range (27 - (-τ).toNat),
      xi3 ^ (((a (i + (-τ).toNat)).val : ℤ) - ((b i).val : ℤ)))
  else
    0

noncomputable def Rset (u w : ℕ) (τ : ℤ) : ℂ :=
  ∑ n ∈ Finset.range 3, Rseq (sseq u n) (sseq w n) τ

def claim_1 : Prop :=
  ∀ u w : Fin 9, ∀ τ : ℤ,
    ((u = w ∧ τ = 0) → Rset u.val w.val τ = 81) ∧
    ((u = w ∧ 1 ≤ |τ| ∧ |τ| ≤ 8) → Rset u.val w.val τ = 0) ∧
    ((u ≠ w ∧ 0 ≤ |τ| ∧ |τ| ≤ 8) → Rset u.val w.val τ = 0)

end Audit.A2582s20
