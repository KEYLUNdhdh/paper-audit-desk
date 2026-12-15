import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3787s9

def bz (q : ℕ) (b : ZMod 2) : ZMod q :=
  (b.val : ZMod q)

def halfq (q : ℕ) : ZMod q :=
  ((q / 2 : ℕ) : ZMod q)

def yPiLast (q m : ℕ) (π : Equiv.Perm (Fin m)) (y : Fin m → ZMod 2) : ZMod q :=
  if h : 0 < m then bz q (y (π ⟨m - 1, by omega⟩)) else 0

def yPiFirst (q m : ℕ) (π : Equiv.Perm (Fin m)) (y : Fin m → ZMod 2) : ZMod q :=
  if h : 0 < m then bz q (y (π ⟨0, h⟩)) else 0

def fval (q m : ℕ) (π : Equiv.Perm (Fin m)) (v : Fin (m + 1) → ZMod q)
    (x : Fin 4 → ZMod 2) (y : Fin m → ZMod 2) : ZMod q :=
  halfq q * (∑ l : Fin m, if h : l.val + 1 < m then
      bz q (y (π l)) * bz q (y (π ⟨l.val + 1, h⟩)) else 0)
    + (∑ l : Fin m, v (Fin.succ l) * bz q (y l))
    + v ⟨0, by omega⟩
    + halfq q * (bz q (x ⟨0, by omega⟩) + bz q (x ⟨1, by omega⟩)
        + bz q (x ⟨0, by omega⟩) * bz q (x ⟨1, by omega⟩)
        + bz q (x ⟨0, by omega⟩) * bz q (x ⟨2, by omega⟩)
        + bz q (x ⟨1, by omega⟩) * bz q (x ⟨3, by omega⟩)
        + bz q (x ⟨0, by omega⟩) * bz q (x ⟨1, by omega⟩) * bz q (x ⟨3, by omega⟩))
    + (halfq q * (m : ZMod q) + halfq q * yPiLast q m π y
        - 2 * (∑ l : Fin m, v (Fin.succ l) * bz q (y l))
        - (∑ l : Fin m, v (Fin.succ l))
        - 2 * v ⟨0, by omega⟩)
      * (bz q (x ⟨0, by omega⟩) + bz q (x ⟨3, by omega⟩)
        + bz q (x ⟨0, by omega⟩) * bz q (x ⟨1, by omega⟩)
        + bz q (x ⟨1, by omega⟩) * bz q (x ⟨2, by omega⟩)
        + bz q (x ⟨1, by omega⟩) * bz q (x ⟨3, by omega⟩)
        + bz q (x ⟨2, by omega⟩) * bz q (x ⟨3, by omega⟩)
        + bz q (x ⟨0, by omega⟩) * bz q (x ⟨3, by omega⟩)
        + bz q (x ⟨0, by omega⟩) * bz q (x ⟨1, by omega⟩) * bz q (x ⟨2, by omega⟩)
        + bz q (x ⟨0, by omega⟩) * bz q (x ⟨2, by omega⟩) * bz q (x ⟨3, by omega⟩))

def xbit (i : ℕ) (s : Fin 4) : ZMod 2 :=
  if i.testBit (3 - s.val) then 1 else 0

def ybit (m g : ℕ) (l : Fin m) : ZMod 2 :=
  if g.testBit (m - 1 - l.val) then 1 else 0

def xbitSeq (m i : ℕ) (s : Fin 4) : ZMod 2 :=
  if i.testBit (m + (3 - s.val)) then 1 else 0

def ybitSeq (m i : ℕ) (l : Fin m) : ZMod 2 :=
  if i.testBit (m - 1 - l.val) then 1 else 0

noncomputable def xi (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

noncomputable def sArr (q m : ℕ) (π : Equiv.Perm (Fin m)) (v : Fin (m + 1) → ZMod q) (i g : ℕ) : ℂ :=
  (xi q) ^ (fval q m π v (xbit i) (ybit m g)).val

noncomputable def tArr (q m : ℕ) (π : Equiv.Perm (Fin m)) (v : Fin (m + 1) → ZMod q) (i g : ℕ) : ℂ :=
  (xi q) ^ (fval q m π v (xbit i) (ybit m g) + halfq q * yPiFirst q m π (ybit m g)).val

noncomputable def sSeq (q m : ℕ) (π : Equiv.Perm (Fin m)) (v : Fin (m + 1) → ZMod q) (i : ℕ) : ℂ :=
  (xi q) ^ (fval q m π v (xbitSeq m i) (ybitSeq m i)).val

noncomputable def tSeq (q m : ℕ) (π : Equiv.Perm (Fin m)) (v : Fin (m + 1) → ZMod q) (i : ℕ) : ℂ :=
  (xi q) ^ (fval q m π v (xbitSeq m i) (ybitSeq m i) + halfq q * yPiFirst q m π (ybitSeq m i)).val

noncomputable def rho2auto (X : ℕ → ℕ → ℂ) (L1 L2 : ℕ) (u1 u2 : ℤ) : ℂ :=
  ∑ i ∈ Finset.range L1, ∑ g ∈ Finset.range L2,
    if 0 ≤ (i : ℤ) + u1 ∧ (i : ℤ) + u1 < (L1 : ℤ) ∧ 0 ≤ (g : ℤ) + u2 ∧ (g : ℤ) + u2 < (L2 : ℤ)
    then X (((i : ℤ) + u1).toNat) (((g : ℤ) + u2).toNat) * star (X i g) else 0

noncomputable def rho1auto (X : ℕ → ℂ) (L : ℕ) (u : ℤ) : ℂ :=
  ∑ i ∈ Finset.range L,
    if 0 ≤ (i : ℤ) + u ∧ (i : ℤ) + u < (L : ℤ)
    then X (((i : ℤ) + u).toNat) * star (X i) else 0

def IsZCAP2 (C D : ℕ → ℕ → ℂ) (L1 L2 Z1 Z2 : ℕ) : Prop :=
  (∀ u1 u2 : ℤ, u1 = 0 → u2 = 0 →
    rho2auto C L1 L2 u1 u2 + rho2auto D L1 L2 u1 u2 = 2 * (L1 : ℂ) * (L2 : ℂ)) ∧
  (∀ u1 u2 : ℤ, |u1| < (Z1 : ℤ) → |u2| < (Z2 : ℤ) → ¬ (u1 = 0 ∧ u2 = 0) →
    rho2auto C L1 L2 u1 u2 + rho2auto D L1 L2 u1 u2 = 0)

def IsZCP1 (A B : ℕ → ℂ) (L Z : ℕ) : Prop :=
  Z ≤ L ∧
  (∀ u : ℤ, u = 0 → rho1auto A L u + rho1auto B L u = 2 * (L : ℂ)) ∧
  (∀ u : ℤ, |u| < (Z : ℤ) → u ≠ 0 → rho1auto A L u + rho1auto B L u = 0)

def claim_1 : Prop :=
  ∀ (q m n : ℕ), 0 < q → 0 ≤ n → n ≤ m →
  ∀ (π : Equiv.Perm (Fin m)) (v : Fin (m + 1) → ZMod q),
  ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
  (IsZCAP2 (sArr q m π v) (tArr q m π v) (14 * 2 ^ n) (2 ^ (m - n)) (12 * 2 ^ n) (2 ^ (m - n)) ∧
    (14 * 2 ^ n) * (2 ^ (m - n)) = 14 * 2 ^ m ∧
    (12 * 2 ^ n) * (2 ^ (m - n)) = 12 * 2 ^ m ∧
    (((12 * 2 ^ n) * (2 ^ (m - n)) : ℕ) : ℚ) / (((14 * 2 ^ n) * (2 ^ (m - n)) : ℕ) : ℚ) = 6 / 7 ∧
    2 ^ (m - n) = 2 ^ (m - n)) ∧
  (n = m → IsZCP1 (sSeq q m π v) (tSeq q m π v) (14 * 2 ^ m) (12 * 2 ^ m))

end Audit.A3787s9
