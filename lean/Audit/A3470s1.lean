import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3470s1

def leeWeight (x : ZMod 4) : ℕ :=
  if x = 0 then 0
  else if x = 1 then 1
  else if x = 2 then 2
  else 1

def betaMap (x : ZMod 4) : ZMod 2 :=
  if x = 2 ∨ x = 3 then 1 else 0

def gammaMap (x : ZMod 4) : ZMod 2 :=
  if x = 1 ∨ x = 2 then 1 else 0

def grayMap {n : ℕ} (c : Fin n → ZMod 4) : Fin (2 * n) → ZMod 2 :=
  fun i =>
    if h : i.val < n then
      betaMap (c ⟨i.val, h⟩)
    else
      gammaMap (c ⟨i.val - n, by
        have h2 := i.isLt
        have h3 : n ≤ i.val := Nat.le_of_not_lt h
        omega⟩)

def leeDist {n : ℕ} (a b : Fin n → ZMod 4) : ℕ :=
  ∑ i, leeWeight (a i - b i)

def hamDist {m : ℕ} (x y : Fin m → ZMod 2) : ℕ :=
  ∑ i, if x i ≠ y i then 1 else 0

def claim_1 : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ZMod 4),
    hamDist (grayMap a) (grayMap b) = leeDist a b

end Audit.A3470s1
