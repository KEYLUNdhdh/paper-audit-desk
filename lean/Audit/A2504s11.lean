import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2504s11

noncomputable def fpoly : Polynomial (ZMod 4) :=
  Polynomial.X ^ 11 + 3 * Polynomial.X ^ 10 + 2 * Polynomial.X ^ 7 +
    Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
    Polynomial.X ^ 2 + 2 * Polynomial.X + 3

noncomputable def codeGen : (Fin 1 → ZMod 4) × (Fin 23 → ZMod 4) :=
  (fun _ => 1, fun j => (fpoly + 2 * fpoly).coeff j.val)

noncomputable def printedGen : (Fin 1 → ZMod 4) × (Fin 23 → ZMod 4) :=
  (fun _ => 1, fun j => fpoly.coeff j.val)

def shiftAmb : (Fin 1 → ZMod 4) × (Fin 23 → ZMod 4) →
    (Fin 1 → ZMod 4) × (Fin 23 → ZMod 4) :=
  fun p => (fun i => p.1 ((finRotate 1).symm i), fun j => p.2 ((finRotate 23).symm j))

def S3set : Set ((Fin 1 → ZMod 4) × (Fin 23 → ZMod 4)) :=
  {y | ∃ i ≤ 11, y = shiftAmb^[i] printedGen}

noncomputable def Csub : Submodule (ZMod 4) ((Fin 1 → ZMod 4) × (Fin 23 → ZMod 4)) :=
  Submodule.span (ZMod 4) {y | ∃ i, y = shiftAmb^[i] codeGen}

def leeZP : ZMod 4 → ℕ :=
  fun a => if a = 0 then 0 else if a = 1 then 1 else if a = 2 then 2 else 1

def leeAmb : (Fin 1 → ZMod 4) × (Fin 23 → ZMod 4) → ℕ :=
  fun p => (∑ i, leeZP (p.1 i)) + ∑ j, leeZP (p.2 j)

def grayPair : ZMod 4 → (Fin 2 → ZMod 2) :=
  fun a => ![if a = 2 ∨ a = 3 then 1 else 0, if a = 1 ∨ a = 2 then 1 else 0]

def grayAmb : (Fin 1 → ZMod 4) × (Fin 23 → ZMod 4) →
    (Fin 1 → Fin 2 → ZMod 2) × (Fin 23 → Fin 2 → ZMod 2) :=
  fun p => (fun i => grayPair (p.1 i), fun j => grayPair (p.2 j))

def grayDist : (Fin 1 → ZMod 4) × (Fin 23 → ZMod 4) →
    (Fin 1 → ZMod 4) × (Fin 23 → ZMod 4) → ℕ :=
  fun p q => ((∑ i, ∑ t, if grayPair (p.1 i) t ≠ grayPair (q.1 i) t then 1 else 0) +
    ∑ j, ∑ t, if grayPair (p.2 j) t ≠ grayPair (q.2 j) t then 1 else 0)

def leeCount : ℕ → ℕ :=
  fun k =>
    if k = 0 then 1
    else if k = 12 then 12144
    else if k = 14 then 61824
    else if k = 16 then 195063
    else if k = 18 then 1133440
    else if k = 20 then 1445136
    else if k = 22 then 4080384
    else if k = 24 then 2921232
    else if k = 26 then 4080384
    else if k = 28 then 1445136
    else if k = 30 then 1133440
    else if k = 32 then 195063
    else if k = 34 then 61824
    else if k = 36 then 12144
    else if k = 48 then 1
    else 0

def claim_1 : Prop :=
  Odd 1 ∧ Odd 23 ∧ 0 < 1 ∧ 0 < 23 ∧ 1 + 23 = 24 ∧
  fpoly = Polynomial.X ^ 11 + 3 * Polynomial.X ^ 10 + 2 * Polynomial.X ^ 7 +
    Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
    Polynomial.X ^ 2 + 2 * Polynomial.X + 3 ∧
  codeGen = (fun _ => (1 : ZMod 4), fun j => (fpoly + 2 * fpoly).coeff j.val) ∧
  printedGen = (fun _ => (1 : ZMod 4), fun j => fpoly.coeff j.val) ∧
  Submodule.span (ZMod 4) S3set = Csub ∧
  Nat.card ↥Csub = 4 ^ 12 ∧
  (∀ c ∈ Csub, c ≠ 0 → 12 ≤ leeAmb c) ∧
  (∃ c ∈ Csub, leeAmb c = 12) ∧
  Nat.card (grayAmb '' (Csub : Set ((Fin 1 → ZMod 4) × (Fin 23 → ZMod 4)))) = 2 ^ 24 ∧
  (∀ p ∈ Csub, ∀ q ∈ Csub, p ≠ q → 12 ≤ grayDist p q) ∧
  (∃ p ∈ Csub, ∃ q ∈ Csub, p ≠ q ∧ grayDist p q = 12) ∧
  (∀ k : ℕ, Nat.card {c // c ∈ Csub ∧ leeAmb c = k} = leeCount k)

end Audit.A2504s11
