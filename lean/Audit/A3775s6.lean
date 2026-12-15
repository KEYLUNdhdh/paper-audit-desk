import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3775s6

noncomputable def xi (q : Nat) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))

def ext1 {L : Nat} (A : Fin L → ℂ) (i : Int) : ℂ :=
  if h : i.toNat < L ∧ 0 ≤ i then A ⟨i.toNat, h.1⟩ else 0

def rho1 {L : Nat} (A B : Fin L → ℂ) (u : Int) : ℂ :=
  if 0 ≤ u then
    ∑ i ∈ Finset.range L, ext1 A ((i : Int) + u) * starRingEnd ℂ (ext1 B (i : Int))
  else if -(L : Int) < u then
    ∑ i ∈ Finset.range L, ext1 A (i : Int) * starRingEnd ℂ (ext1 B ((i : Int) - u))
  else 0

def IsZCP {L Z : Nat} (A B : Fin L → ℂ) : Prop :=
  Z ≤ L ∧ ∀ u : Int, -(Z : Int) < u → u < (Z : Int) →
    rho1 A A u + rho1 B B u = if u = 0 then 2 * (L : ℂ) else 0

def ext2 {L1 L2 : Nat} (C : Fin L1 → Fin L2 → ℂ) (i g : Int) : ℂ :=
  if h : i.toNat < L1 ∧ g.toNat < L2 ∧ 0 ≤ i ∧ 0 ≤ g then
    C ⟨i.toNat, h.1⟩ ⟨g.toNat, h.2.1⟩
  else 0

def rho2 {L1 L2 : Nat} (C D : Fin L1 → Fin L2 → ℂ) (u1 u2 : Int) : ℂ :=
  if 0 ≤ u1 ∧ 0 ≤ u2 then
    ∑ i ∈ Finset.range L1, ∑ g ∈ Finset.range L2,
      ext2 D ((i : Int) + u1) ((g : Int) + u2) * starRingEnd ℂ (ext2 D (i : Int) (g : Int))
  else if 0 ≤ u1 ∧ -(L2 : Int) < u2 ∧ u2 < 0 then
    ∑ i ∈ Finset.range L1, ∑ g ∈ Finset.range L2,
      ext2 D ((i : Int) + u1) (g : Int) * starRingEnd ℂ (ext2 D (i : Int) ((g : Int) - u2))
  else if -(L1 : Int) < u1 ∧ u1 < 0 ∧ 0 ≤ u2 then
    ∑ i ∈ Finset.range L1, ∑ g ∈ Finset.range L2,
      ext2 D (i : Int) ((g : Int) + u2) * starRingEnd ℂ (ext2 D ((i : Int) - u1) (g : Int))
  else if -(L1 : Int) < u1 ∧ u1 < 0 ∧ -(L2 : Int) < u2 ∧ u2 < 0 then
    ∑ i ∈ Finset.range L1, ∑ g ∈ Finset.range L2,
      ext2 D (i : Int) (g : Int) * starRingEnd ℂ (ext2 D ((i : Int) - u1) ((g : Int) - u2))
  else 0

def IsZCAP {L1 L2 Z1 Z2 : Nat} (C D : Fin L1 → Fin L2 → ℂ) : Prop :=
  ∀ u1 u2 : Int, u1.natAbs < Z1 → u2.natAbs < Z2 →
    rho2 C C u1 u2 + rho2 D D u1 u2 =
      if u1 = 0 ∧ u2 = 0 then 2 * (L1 : ℂ) * (L2 : ℂ) else 0

def IsGCAP {L1 L2 : Nat} (C D : Fin L1 → Fin L2 → ℂ) : Prop :=
  ∀ u1 u2 : Int, u1.natAbs < L1 → u2.natAbs < L2 →
    rho2 C C u1 u2 + rho2 D D u1 u2 =
      if u1 = 0 ∧ u2 = 0 then 2 * (L1 : ℂ) * (L2 : ℂ) else 0

def revNat {L : Nat} (x : Fin L → Nat) (g : Fin L) : Nat :=
  x ⟨L - 1 - g.val, by have h := g.isLt; omega⟩

def xor2 (x y : Nat) : Nat := (x + y) % 2

def sVal (q : Nat) {L1 L2 : Nat} (a b : Fin L1 → Nat) (c d : Fin L2 → Nat)
    (i : Fin L1) (g : Fin L2) : Int :=
  (c g : Int) - ((revNat d g : Int) + (c g : Int)) * (xor2 (a i) (b i) : Int) +
    ((q : Int) / 2) * (a i : Int)

def tVal (q : Nat) {L1 L2 : Nat} (a b : Fin L1 → Nat) (c d : Fin L2 → Nat)
    (i : Fin L1) (g : Fin L2) : Int :=
  (d g : Int) - ((revNat d g : Int) + (c g : Int)) * (xor2 (a i) (b i) : Int) +
    ((q : Int) / 2) * (a i : Int)

noncomputable def Sarr (q : Nat) {L1 L2 : Nat} (a b : Fin L1 → Nat) (c d : Fin L2 → Nat) :
    Fin L1 → Fin L2 → ℂ :=
  fun i g => xi q ^ sVal q a b c d i g

noncomputable def Tarr (q : Nat) {L1 L2 : Nat} (a b : Fin L1 → Nat) (c d : Fin L2 → Nat) :
    Fin L1 → Fin L2 → ℂ :=
  fun i g => xi q ^ tVal q a b c d i g

def claim_1 : Prop :=
  ∀ (q L1 L2 Z1 Z2 N : Nat), 0 < q → N = L1 * L2 →
    ∀ (a b : Fin L1 → Fin 2) (c d : Fin L2 → Fin q),
      IsZCP (L := L1) (Z := Z1)
        (fun i => xi 2 ^ (a i).val) (fun i => xi 2 ^ (b i).val) →
      IsZCP (L := L2) (Z := Z2)
        (fun g => xi q ^ (c g).val) (fun g => xi q ^ (d g).val) →
      IsZCAP (L1 := L1) (L2 := L2) (Z1 := Z1) (Z2 := Z2)
        (Sarr q (fun i => (a i).val) (fun i => (b i).val)
          (fun g => (c g).val) (fun g => (d g).val))
        (Tarr q (fun i => (a i).val) (fun i => (b i).val)
          (fun g => (c g).val) (fun g => (d g).val)) ∧
      (L1 = Z1 → L2 = Z2 →
        IsGCAP
          (Sarr q (fun i => (a i).val) (fun i => (b i).val)
            (fun g => (c g).val) (fun g => (d g).val))
          (Tarr q (fun i => (a i).val) (fun i => (b i).val)
            (fun g => (c g).val) (fun g => (d g).val)))

end Audit.A3775s6
