import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3775s8

def bitN (n k x : ℕ) : ℕ := (x / 2 ^ (n - k)) % 2

noncomputable def xiC (q : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))

noncomputable def rho1 (L : ℕ) (A B : ℕ -> ℂ) (u : ℤ) : ℂ :=
  ∑ i ∈ Finset.range L, if (0 ≤ (i : ℤ) + u ∧ (i : ℤ) + u < (L : ℤ)) then A ((i : ℤ) + u).toNat * star (B i) else 0

noncomputable def rho2 (L1 L2 : ℕ) (C D : ℕ -> ℕ -> ℂ) (u1 u2 : ℤ) : ℂ :=
  ∑ i ∈ Finset.range L1, ∑ g ∈ Finset.range L2, if (0 ≤ (i : ℤ) + u1 ∧ (i : ℤ) + u1 < (L1 : ℤ) ∧ 0 ≤ (g : ℤ) + u2 ∧ (g : ℤ) + u2 < (L2 : ℤ)) then C ((i : ℤ) + u1).toNat ((g : ℤ) + u2).toNat * star (D i g) else 0

noncomputable def IsZCP (L Z : ℕ) (A B : ℕ -> ℂ) : Prop :=
  Z ≤ L ∧ rho1 L A A 0 + rho1 L B B 0 = ((2 * L : ℕ) : ℂ) ∧ ∀ u : ℤ, -(Z : ℤ) < u ∧ u < (Z : ℤ) ∧ u ≠ 0 -> rho1 L A A u + rho1 L B B u = 0

noncomputable def IsGDJ (L : ℕ) (A B : ℕ -> ℂ) : Prop := IsZCP L L A B

noncomputable def IsZCAP (L1 L2 Z1 Z2 : ℕ) (C D : ℕ -> ℕ -> ℂ) : Prop :=
  Z1 ≤ L1 ∧ Z2 ≤ L2 ∧ rho2 L1 L2 C C 0 0 + rho2 L1 L2 D D 0 0 = ((2 * L1 * L2 : ℕ) : ℂ) ∧ ∀ u1 u2 : ℤ, |u1| < (Z1 : ℤ) ∧ |u2| < (Z2 : ℤ) ∧ ¬ (u1 = 0 ∧ u2 = 0) -> rho2 L1 L2 C C u1 u2 + rho2 L1 L2 D D u1 u2 = 0

noncomputable def seqC (q : ℕ) [NeZero q] (f : ℕ -> ZMod q) : ℕ -> ℂ := fun i => xiC q ^ (f i).val

noncomputable def arrC (q : ℕ) [NeZero q] (f : ℕ -> ℕ -> ZMod q) : ℕ -> ℕ -> ℂ := fun i g => xiC q ^ (f i g).val

def iBit (q k i : ℕ) : ZMod q := (bitN 4 k i : ZMod q)

def gBit (q m k g : ℕ) : ZMod q := (bitN m k g : ZMod q)

def polyP (q i : ℕ) : ZMod q :=
  iBit q 1 i + iBit q 2 i + iBit q 1 i * iBit q 2 i + iBit q 1 i * iBit q 3 i + iBit q 2 i * iBit q 4 i + iBit q 1 i * iBit q 2 i * iBit q 4 i

def polyQ (q i : ℕ) : ZMod q :=
  iBit q 1 i + iBit q 4 i + iBit q 1 i * iBit q 2 i + iBit q 2 i * iBit q 3 i + iBit q 2 i * iBit q 4 i + iBit q 3 i * iBit q 4 i + iBit q 1 i * iBit q 4 i + iBit q 1 i * iBit q 2 i * iBit q 3 i + iBit q 1 i * iBit q 3 i * iBit q 4 i

def polyBq (q i : ℕ) : ZMod q :=
  iBit q 2 i + iBit q 4 i + iBit q 1 i * iBit q 3 i + iBit q 2 i * iBit q 3 i + iBit q 3 i * iBit q 4 i + iBit q 1 i * iBit q 4 i + iBit q 1 i * iBit q 2 i * iBit q 3 i + iBit q 1 i * iBit q 2 i * iBit q 4 i + iBit q 1 i * iBit q 3 i * iBit q 4 i

def cForm (q m : ℕ) (π : ℕ -> ℕ) (v : ℕ -> ZMod q) (g : ℕ) : ZMod q :=
  (((q / 2 : ℕ) : ZMod q)) * (∑ l ∈ Finset.range (m - 1), gBit q m (π (l + 1)) g * gBit q m (π (l + 2)) g) + (∑ l ∈ Finset.range m, v (l + 1) * gBit q m (l + 1) g) + v 0

def sForm (q m : ℕ) (π : ℕ -> ℕ) (v : ℕ -> ZMod q) (i g : ℕ) : ZMod q :=
  cForm q m π v g + (((q / 2 : ℕ) : ZMod q)) * polyP q i + ((((q / 2 : ℕ) : ZMod q)) * gBit q m (π m) g + (((q / 2 : ℕ) : ZMod q)) * (m : ZMod q) - 2 * (∑ l ∈ Finset.range m, v (l + 1) * gBit q m (l + 1) g) - (∑ l ∈ Finset.range m, v (l + 1)) - 2 * v 0) * polyQ q i

noncomputable def claim_1 : Prop :=
  ∀ (q m : ℕ) [NeZero q] (π : ℕ -> ℕ) (v : ℕ -> ZMod q),
    (∀ k : ℕ, 1 ≤ k ∧ k ≤ m -> 1 ≤ π k ∧ π k ≤ m) ∧
    (∀ a b : ℕ, 1 ≤ a ∧ a ≤ m -> 1 ≤ b ∧ b ≤ m -> π a = π b -> a = b) ∧
    (∀ k : ℕ, 1 ≤ k ∧ k ≤ m -> ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ π j = k) ->
    ∀ (a b : ℕ -> ZMod 2) (c d : ℕ -> ZMod q),
      (∀ i : ℕ, a i = polyP 2 i) ->
      (∀ i : ℕ, b i = polyBq 2 i) ->
      (∀ g : ℕ, c g = cForm q m π v g) ->
      (∀ g : ℕ, d g = cForm q m π v g + (((q / 2 : ℕ) : ZMod q)) * gBit q m (π 1) g) ->
      IsGDJ (2 ^ m) (seqC q c) (seqC q d) ->
      IsZCP 14 12 (seqC 2 a) (seqC 2 b) ->
      ∃ s t : ℕ -> ℕ -> ZMod q,
        (∀ i g : ℕ, s i g = sForm q m π v i g ∧ t i g = sForm q m π v i g + (((q / 2 : ℕ) : ZMod q)) * gBit q m (π 1) g) ∧
        IsZCAP 14 (2 ^ m) 12 (2 ^ m) (arrC q s) (arrC q t)

end Audit.A3775s8
