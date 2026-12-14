import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3775s6

noncomputable def xiN (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

noncomputable def cxSeq (q : ℕ) (a : ℕ → ℕ) : ℕ → ℂ :=
  fun i => xiN q ^ (a i)

def rho1 (A B : ℕ → ℂ) (L : ℕ) (u : ℤ) : ℂ :=
  if 0 ≤ u ∧ u < (L : ℤ) then
    ∑ i ∈ Finset.range (L - u.toNat), A (i + u.toNat) * star (B i)
  else if (-(L : ℤ) < u) ∧ u < 0 then
    ∑ i ∈ Finset.range ((L : ℤ) + u).toNat, A i * star (B (i + (-u).toNat))
  else
    0

def rho2 (C D : ℕ → ℕ → ℂ) (L1 L2 : ℕ) (u1 u2 : ℤ) : ℂ :=
  if (0 ≤ u1 ∧ u1 < (L1 : ℤ)) ∧ (0 ≤ u2 ∧ u2 < (L2 : ℤ)) then
    ∑ i ∈ Finset.range (L1 - u1.toNat), ∑ g ∈ Finset.range (L2 - u2.toNat),
      D (i + u1.toNat) (g + u2.toNat) * star (D i g)
  else if (0 ≤ u1 ∧ u1 < (L1 : ℤ)) ∧ (-(L2 : ℤ) < u2 ∧ u2 < 0) then
    ∑ i ∈ Finset.range (L1 - u1.toNat), ∑ g ∈ Finset.range ((L2 : ℤ) + u2).toNat,
      D (i + u1.toNat) g * star (D i (g + (-u2).toNat))
  else if (-(L1 : ℤ) < u1 ∧ u1 < 0) ∧ (0 ≤ u2 ∧ u2 < (L2 : ℤ)) then
    ∑ i ∈ Finset.range ((L1 : ℤ) + u1).toNat, ∑ g ∈ Finset.range (L2 - u2.toNat),
      D i (g + u2.toNat) * star (D (i + (-u1).toNat) g)
  else if (-(L1 : ℤ) < u1 ∧ u1 < 0) ∧ (-(L2 : ℤ) < u2 ∧ u2 < 0) then
    ∑ i ∈ Finset.range ((L1 : ℤ) + u1).toNat, ∑ g ∈ Finset.range ((L2 : ℤ) + u2).toNat,
      D i g * star (D (i + (-u1).toNat) (g + (-u2).toNat))
  else
    0

def IsZCP (q L Z : ℕ) (a b : ℕ → ℕ) : Prop :=
  (∀ i, i < L → a i < q) ∧ (∀ i, i < L → b i < q) ∧ Z ≤ L ∧
    ∀ u : ℤ, -(Z : ℤ) < u → u < (Z : ℤ) →
      rho1 (cxSeq q a) (cxSeq q a) L u + rho1 (cxSeq q b) (cxSeq q b) L u =
        if u = 0 then ((2 * L : ℕ) : ℂ) else 0

noncomputable def cxArr (q : ℕ) (s : ℕ → ℕ → ℕ) : ℕ → ℕ → ℂ :=
  fun i g => xiN q ^ (s i g)

def IsZCAPq (q L1 L2 Z1 Z2 : ℕ) (s t : ℕ → ℕ → ℕ) : Prop :=
  (∀ i, i < L1 → ∀ g, g < L2 → s i g < q) ∧
  (∀ i, i < L1 → ∀ g, g < L2 → t i g < q) ∧
  rho2 (cxArr q s) (cxArr q s) L1 L2 0 0 + rho2 (cxArr q t) (cxArr q t) L1 L2 0 0 =
    ((2 * L1 * L2 : ℕ) : ℂ) ∧
  ∀ u1 u2 : ℤ, 0 ≤ |u1| → |u1| < (Z1 : ℤ) → 0 ≤ |u2| → |u2| < (Z2 : ℤ) →
    ¬ (u1 = 0 ∧ u2 = 0) →
    rho2 (cxArr q s) (cxArr q s) L1 L2 u1 u2 + rho2 (cxArr q t) (cxArr q t) L1 L2 u1 u2 = 0

def sOf (q L2 : ℕ) (a b c d : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  fun i g =>
    ((c g : ZMod q) - ((d (L2 - 1 - g) + c g : ℕ) : ZMod q) * (((a i + b i) % 2 : ℕ) : ZMod q) +
      ((q / 2 : ℕ) : ZMod q) * (a i : ZMod q)).val

def tOf (q L2 : ℕ) (a b c d : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  fun i g =>
    ((d g : ZMod q) - ((d (L2 - 1 - g) + c g : ℕ) : ZMod q) * (((a i + b i) % 2 : ℕ) : ZMod q) +
      ((q / 2 : ℕ) : ZMod q) * (a i : ZMod q)).val

def claim_1 : Prop :=
  ∀ (q L1 L2 Z1 Z2 N : ℕ) (a b c d : ℕ → ℕ),
    0 < q → N = L1 * L2 →
    IsZCP 2 L1 Z1 a b → IsZCP q L2 Z2 c d →
    IsZCAPq q L1 L2 Z1 Z2 (sOf q L2 a b c d) (tOf q L2 a b c d) ∧
    (L1 = Z1 → L2 = Z2 → IsZCAPq q L1 L2 L1 L2 (sOf q L2 a b c d) (tOf q L2 a b c d))

end Audit.A3775s6
