import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3470s1

def betaFn (c : ZMod 4) : ZMod 2 :=
  (c.val / 2 : ZMod 2)

def gammaFn (c : ZMod 4) : ZMod 2 :=
  (c.val % 2 + c.val / 2 : ZMod 2)

def leeW (c : ZMod 4) : ℕ :=
  if c.val = 0 then 0
  else if c.val = 1 then 1
  else if c.val = 2 then 2
  else 1

def grayFn (n : ℕ) (a : Fin n → ZMod 4) : (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (fun i => betaFn (a i), fun i => gammaFn (a i))

def hamDist (n : ℕ) (a b : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : ℕ :=
  (Finset.univ.filter (fun i => a.1 i ≠ b.1 i)).card +
  (Finset.univ.filter (fun i => a.2 i ≠ b.2 i)).card

def leeDist (n : ℕ) (a b : Fin n → ZMod 4) : ℕ :=
  ∑ i : Fin n, leeW (a i - b i)

def claim_1 : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ZMod 4),
    hamDist n (grayFn n a) (grayFn n b) = leeDist n a b

end Audit.A3470s1
