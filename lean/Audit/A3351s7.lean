import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3351s7

noncomputable def xi5 : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5)

def extSeq (a : Fin 25 → ZMod 5) (i : ℕ) : ZMod 5 :=
  if h : i < 25 then a ⟨i, h⟩ else 0

noncomputable def corrFun (a b : Fin 25 → ZMod 5) (τ : ℤ) : ℂ :=
  if 0 ≤ τ ∧ τ ≤ 24 then
    Finset.sum (Finset.range (25 - τ.toNat)) (fun i => xi5 ^ (((extSeq a i).val : ℤ) - ((extSeq b (i + τ.toNat)).val : ℤ)))
  else if -24 ≤ τ ∧ τ ≤ -1 then
    Finset.sum (Finset.range (25 - (-τ).toNat)) (fun i => xi5 ^ (((extSeq a (i + (-τ).toNat)).val : ℤ) - ((extSeq b i).val : ℤ)))
  else 0

def digit1 (i : ℕ) : ZMod 5 := ((i % 5 : ℕ) : ZMod 5)

def digit2 (i : ℕ) : ZMod 5 := (((i / 5) % 5 : ℕ) : ZMod 5)

def baseGen (i : ℕ) : ZMod 5 :=
  digit2 i * digit1 i + (digit1 i + 2 * digit1 i ^ 2 + digit1 i ^ 3 + 0 * digit1 i ^ 4) + (3 * digit2 i + 4 * digit2 i ^ 2 + digit2 i ^ 3 + 3 * digit2 i ^ 4) + 0

def genSeq (n : ℕ) (i : Fin 25) : ZMod 5 :=
  baseGen i.val + (n : ZMod 5) * digit2 i.val

def seq1 : Fin 25 → ZMod 5 := ![0, 4, 3, 3, 0, 1, 1, 1, 2, 0, 3, 4, 0, 2, 1, 4, 1, 3, 1, 1, 2, 0, 3, 2, 3]

def seq2 : Fin 25 → ZMod 5 := ![0, 4, 3, 3, 0, 2, 2, 2, 3, 1, 0, 1, 2, 4, 3, 2, 4, 1, 4, 4, 1, 4, 2, 1, 2]

def seq3 : Fin 25 → ZMod 5 := ![0, 4, 3, 3, 0, 3, 3, 3, 4, 2, 2, 3, 4, 1, 0, 0, 2, 4, 2, 2, 0, 3, 1, 0, 1]

def seq4 : Fin 25 → ZMod 5 := ![0, 4, 3, 3, 0, 4, 4, 4, 0, 3, 4, 0, 1, 3, 2, 3, 0, 2, 0, 0, 4, 2, 0, 4, 0]

def seq5 : Fin 25 → ZMod 5 := ![0, 4, 3, 3, 0, 0, 0, 0, 1, 4, 1, 2, 3, 0, 4, 1, 3, 0, 3, 3, 3, 1, 4, 3, 4]

def fam5 : Fin 5 → Fin 25 → ZMod 5 := ![seq1, seq2, seq3, seq4, seq5]

def claim_1 : Prop :=
  seq1 = genSeq 1 ∧ seq2 = genSeq 2 ∧ seq3 = genSeq 3 ∧ seq4 = genSeq 4 ∧ seq5 = genSeq 5 ∧ ∀ τ : ℤ, τ ≠ 0 → Finset.sum Finset.univ (fun n : Fin 5 => corrFun (fam5 n) (fam5 n) τ) = 0

end Audit.A3351s7
