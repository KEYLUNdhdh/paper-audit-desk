import Mathlib

set_option autoImplicit false

namespace Audit.A2602s8

noncomputable def xi : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / 5)

def seq1 : Fin 25 → ZMod 5 := ![0, 4, 3, 3, 0, 1, 1, 1, 2, 0, 3, 4, 0, 2, 1, 4, 1, 3, 1, 1, 2, 0, 3, 2, 3]

def seq2 : Fin 25 → ZMod 5 := ![0, 4, 3, 3, 0, 2, 2, 2, 3, 1, 0, 1, 2, 4, 3, 2, 4, 1, 4, 4, 1, 4, 2, 1, 2]

def seq3 : Fin 25 → ZMod 5 := ![0, 4, 3, 3, 0, 3, 3, 3, 4, 2, 2, 3, 4, 1, 0, 0, 2, 4, 2, 2, 0, 3, 1, 0, 1]

def seq4 : Fin 25 → ZMod 5 := ![0, 4, 3, 3, 0, 4, 4, 4, 0, 3, 4, 0, 1, 3, 2, 3, 0, 2, 0, 0, 4, 2, 0, 4, 0]

def seq5 : Fin 25 → ZMod 5 := ![0, 4, 3, 3, 0, 0, 0, 0, 1, 4, 1, 2, 3, 0, 4, 1, 3, 0, 3, 3, 3, 1, 4, 3, 4]

def Fseq : Fin 5 → (Fin 25 → ZMod 5) := ![seq1, seq2, seq3, seq4, seq5]

noncomputable def Rpair (a b : Fin 25 → ZMod 5) (τ : ℤ) : ℂ :=
  if 0 ≤ τ ∧ τ ≤ 24 then
    ∑ i : Fin 25, if h : i.val + τ.toNat < 25 then xi ^ (ZMod.val (a i - b ⟨i.val + τ.toNat, h⟩) : ℤ) else 0
  else if -24 ≤ τ ∧ τ ≤ -1 then
    ∑ i : Fin 25, if h : i.val + (-τ).toNat < 25 then xi ^ (ZMod.val (a ⟨i.val + (-τ).toNat, h⟩ - b i) : ℤ) else 0
  else 0

noncomputable def RF (τ : ℤ) : ℂ := ∑ n : Fin 5, Rpair (Fseq n) (Fseq n) τ

def claim_1 : Prop := ∀ τ : ℤ, τ ≠ 0 → RF τ = 0

end Audit.A2602s8
