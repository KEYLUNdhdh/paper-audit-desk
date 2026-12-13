import Mathlib

set_option autoImplicit false

namespace Audit.A2582s8

noncomputable def xi : ℂ := Complex.exp (↑(2 * Real.pi) * Complex.I / 5)
def f1 : List (ZMod 5) := [0, 4, 3, 3, 0, 1, 1, 1, 2, 0, 3, 4, 0, 2, 1, 4, 1, 3, 1, 1, 2, 0, 3, 2, 3]
def f2 : List (ZMod 5) := [0, 4, 3, 3, 0, 2, 2, 2, 3, 1, 0, 1, 2, 4, 3, 2, 4, 1, 4, 4, 1, 4, 2, 1, 2]
def f3 : List (ZMod 5) := [0, 4, 3, 3, 0, 3, 3, 3, 4, 2, 2, 3, 4, 1, 0, 0, 2, 4, 2, 2, 0, 3, 1, 0, 1]
def f4 : List (ZMod 5) := [0, 4, 3, 3, 0, 4, 4, 4, 0, 3, 4, 0, 1, 3, 2, 3, 0, 2, 0, 0, 4, 2, 0, 4, 0]
def f5 : List (ZMod 5) := [0, 4, 3, 3, 0, 0, 0, 0, 1, 4, 1, 2, 3, 0, 4, 1, 3, 0, 3, 3, 3, 1, 4, 3, 4]
noncomputable def corrPair (a b : List (ZMod 5)) (τ : ℤ) : ℂ :=
  ∑ i ∈ Finset.range 25,
    if 0 ≤ (i : ℤ) + τ ∧ (i : ℤ) + τ < 25 then
      xi ^ (((a[i]?).getD 0 - (b[Int.toNat ((i : ℤ) + τ)]?).getD 0).val)
    else 0
noncomputable def aacfSet (A : List (List (ZMod 5))) (τ : ℤ) : ℂ :=
  (A.map (fun a => corrPair a a τ)).sum
noncomputable def claim_1 : Prop :=
  [f1, f2, f3, f4, f5].length = 5 ∧
  f1.length = 25 ∧ f2.length = 25 ∧ f3.length = 25 ∧ f4.length = 25 ∧ f5.length = 25 ∧
  ∀ τ : ℤ, τ ≠ 0 → aacfSet [f1, f2, f3, f4, f5] τ = 0

end Audit.A2582s8
