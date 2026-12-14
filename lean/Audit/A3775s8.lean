import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3775s8

open Finset

noncomputable def xiC (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

noncomputable def halfQ (q : ℕ) : ZMod q :=
  ((q / 2 : ℕ) : ZMod q)

def bitm (m idx : ℕ) (l : Fin m) : ℕ :=
  (idx / 2 ^ (m - 1 - l.val)) % 2

def bit4 (i k : ℕ) : ℕ :=
  (i / 2 ^ (3 - k)) % 2

def aNat (i : ℕ) : ℕ :=
  bit4 i 0 + bit4 i 1 + bit4 i 0 * bit4 i 1 + bit4 i 0 * bit4 i 2 +
    bit4 i 1 * bit4 i 3 + bit4 i 0 * bit4 i 1 * bit4 i 3

def bNat (i : ℕ) : ℕ :=
  bit4 i 1 + bit4 i 3 + bit4 i 0 * bit4 i 2 + bit4 i 1 * bit4 i 2 +
    bit4 i 2 * bit4 i 3 + bit4 i 0 * bit4 i 3 + bit4 i 0 * bit4 i 1 * bit4 i 2 +
    bit4 i 0 * bit4 i 1 * bit4 i 3 + bit4 i 0 * bit4 i 2 * bit4 i 3

def xorNat (i : ℕ) : ℕ :=
  bit4 i 0 + bit4 i 3 + bit4 i 0 * bit4 i 1 + bit4 i 1 * bit4 i 2 +
    bit4 i 1 * bit4 i 3 + bit4 i 2 * bit4 i 3 + bit4 i 0 * bit4 i 3 +
    bit4 i 0 * bit4 i 1 * bit4 i 2 + bit4 i 0 * bit4 i 2 * bit4 i 3

noncomputable def consec (q m : ℕ) (π : Equiv.Perm (Fin m)) (g : ℕ) : ZMod q :=
  ∑ l : Fin m, if h : l.val + 1 < m then
    halfQ q * (bitm m g (π l) : ZMod q) *
      (bitm m g (π ⟨l.val + 1, h⟩) : ZMod q)
  else 0

noncomputable def linSum (q m : ℕ) (v : Fin m → ZMod q) (g : ℕ) : ZMod q :=
  ∑ l : Fin m, v l * (bitm m g l : ZMod q)

noncomputable def cForm (q m : ℕ) (π : Equiv.Perm (Fin m)) (v0 : ZMod q)
    (v : Fin m → ZMod q) (g : ℕ) : ZMod q :=
  consec q m π g + linSum q m v g + v0

noncomputable def sForm (q m : ℕ) (hm : 0 < m) (π : Equiv.Perm (Fin m)) (v0 : ZMod q)
    (v : Fin m → ZMod q) (i g : ℕ) : ZMod q :=
  consec q m π g + linSum q m v g + v0 +
    halfQ q * (aNat i : ZMod q) +
    ((halfQ q * (bitm m g (π ⟨m - 1, by omega⟩) : ZMod q) +
      halfQ q * (m : ZMod q) - 2 * linSum q m v g - (∑ l : Fin m, v l) -
      2 * v0) * (xorNat i : ZMod q))

noncomputable def liftSeq (q L : ℕ) (s : Fin L → ZMod q) : ℕ → ℂ :=
  fun i => if h : i < L then xiC q ^ (s ⟨i, h⟩).val else 0

noncomputable def liftArr (q L1 L2 : ℕ) (s : Fin L1 → Fin L2 → ZMod q) : ℕ → ℕ → ℂ :=
  fun i g => if h : i < L1 ∧ g < L2 then xiC q ^ (s ⟨i, h.1⟩ ⟨g, h.2⟩).val else 0

noncomputable def accf1 (F : ℕ → ℂ) (L : ℕ) (u : ℤ) : ℂ :=
  if 0 ≤ u ∧ u < (L : ℤ) then
    ∑ i ∈ Finset.range (L - u.toNat), F (i + u.toNat) * starRingEnd ℂ (F i)
  else if -(L : ℤ) < u ∧ u < 0 then
    ∑ i ∈ Finset.range (L - u.natAbs), F i * starRingEnd ℂ (F (i + u.natAbs))
  else 0

noncomputable def accf2 (F : ℕ → ℕ → ℂ) (L1 L2 : ℕ) (u1 u2 : ℤ) : ℂ :=
  if 0 ≤ u1 ∧ u1 < (L1 : ℤ) ∧ 0 ≤ u2 ∧ u2 < (L2 : ℤ) then
    ∑ i ∈ Finset.range (L1 - u1.toNat), ∑ g ∈ Finset.range (L2 - u2.toNat),
      F (i + u1.toNat) (g + u2.toNat) * starRingEnd ℂ (F i g)
  else if 0 ≤ u1 ∧ u1 < (L1 : ℤ) ∧ -(L2 : ℤ) < u2 ∧ u2 < 0 then
    ∑ i ∈ Finset.range (L1 - u1.toNat), ∑ g ∈ Finset.range (L2 - u2.natAbs),
      F (i + u1.toNat) g * starRingEnd ℂ (F i (g + u2.natAbs))
  else if -(L1 : ℤ) < u1 ∧ u1 < 0 ∧ 0 ≤ u2 ∧ u2 < (L2 : ℤ) then
    ∑ i ∈ Finset.range (L1 - u1.natAbs), ∑ g ∈ Finset.range (L2 - u2.toNat),
      F i (g + u2.toNat) * starRingEnd ℂ (F (i + u1.natAbs) g)
  else if -(L1 : ℤ) < u1 ∧ u1 < 0 ∧ -(L2 : ℤ) < u2 ∧ u2 < 0 then
    ∑ i ∈ Finset.range (L1 - u1.natAbs), ∑ g ∈ Finset.range (L2 - u2.natAbs),
      F i g * starRingEnd ℂ (F (i + u1.natAbs) (g + u2.natAbs))
  else 0

noncomputable def IsZCP1 (q L Z : ℕ) (A B : Fin L → ZMod q) : Prop :=
  Z ≤ L ∧
  accf1 (liftSeq q L A) L 0 + accf1 (liftSeq q L B) L 0 = 2 * (L : ℂ) ∧
  ∀ u : ℤ, -(Z : ℤ) < u ∧ u < (Z : ℤ) → u ≠ 0 →
    accf1 (liftSeq q L A) L u + accf1 (liftSeq q L B) L u = 0

noncomputable def IsGDJ (q m : ℕ) (c d : Fin (2 ^ m) → ZMod q) : Prop :=
  IsZCP1 q (2 ^ m) (2 ^ m) c d

noncomputable def IsZCAP2 (q L1 L2 Z1 Z2 : ℕ) (S T : Fin L1 → Fin L2 → ZMod q) : Prop :=
  accf2 (liftArr q L1 L2 S) L1 L2 0 0 +
      accf2 (liftArr q L1 L2 T) L1 L2 0 0 = 2 * (L1 : ℂ) * (L2 : ℂ) ∧
  ∀ u1 u2 : ℤ, u1.natAbs < Z1 → u2.natAbs < Z2 → (u1, u2) ≠ (0, 0) →
    accf2 (liftArr q L1 L2 S) L1 L2 u1 u2 +
      accf2 (liftArr q L1 L2 T) L1 L2 u1 u2 = 0

noncomputable def claim_1 : Prop :=
  ∀ (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (π : Equiv.Perm (Fin m))
    (v0 : ZMod q) (v : Fin m → ZMod q) (a b : Fin 14 → ZMod 2)
    (c d : Fin (2 ^ m) → ZMod q),
    (∀ i : Fin 14, a i = (aNat i.val : ZMod 2)) →
    (∀ i : Fin 14, b i = (bNat i.val : ZMod 2)) →
    (∀ g : Fin (2 ^ m), c g = cForm q m π v0 v g.val) →
    (∀ g : Fin (2 ^ m), d g = cForm q m π v0 v g.val +
      halfQ q * (bitm m g.val (π ⟨0, by omega⟩) : ZMod q)) →
    IsZCP1 2 14 12 a b →
    IsGDJ q m c d →
    let S : Fin 14 → Fin (2 ^ m) → ZMod q :=
      fun i g => sForm q m hm π v0 v i.val g.val;
    let T : Fin 14 → Fin (2 ^ m) → ZMod q :=
      fun i g => S i g + halfQ q * (bitm m g.val (π ⟨0, by omega⟩) : ZMod q);
    (∀ i : Fin 14, ∀ g : Fin (2 ^ m), S i g = sForm q m hm π v0 v i.val g.val) ∧
    (∀ i : Fin 14, ∀ g : Fin (2 ^ m), T i g = S i g +
      halfQ q * (bitm m g.val (π ⟨0, by omega⟩) : ZMod q)) ∧
    IsZCAP2 q 14 (2 ^ m) 12 (2 ^ m) S T

end Audit.A3775s8
