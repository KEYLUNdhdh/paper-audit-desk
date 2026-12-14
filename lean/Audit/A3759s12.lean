import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s12

def suppVec {k q : Nat} (v : Fin k → ZMod q) : Finset (Fin k) :=
  Finset.univ.filter fun i => v i ≠ 0
def wtVec {k q : Nat} (v : Fin k → ZMod q) : Nat :=
  (suppVec v).card
def stdBasis {k q : Nat} (i : Fin k) : Fin k → ZMod q :=
  Pi.single i 1
def stdSet (k q : Nat) : Finset (Fin k → ZMod q) :=
  Finset.univ.image fun i : Fin k => stdBasis (q := q) i
def hasRep {k q : Nat} (C : Finset (Fin k → ZMod q))
    (v : Fin k → ZMod q) (s : Nat) : Prop :=
  ∃ R ⊆ C, R.card = s ∧ v ∉ R ∧
    ∃ coeff : (Fin k → ZMod q) → ZMod q, ∑ u ∈ R, coeff u • u = v
def locExact {k q : Nat} (C : Finset (Fin k → ZMod q))
    (v : Fin k → ZMod q) (r : Nat) : Prop :=
  hasRep C v r ∧ ∀ s < r, ¬ hasRep C v s
def rowSet {k q : Nat} (cp : Fin k → ZMod q)
    (Cd : Finset (Fin k → ZMod q)) : Finset (Fin k → ZMod q) :=
  {cp} ∪ (suppVec cp).image (fun i => stdBasis (q := q) i) ∪ Cd
def claim_1 : Prop :=
  ∀ (k r d q : Nat) (C Cp Cd : Finset (Fin k → ZMod q))
    (cp c2 : Fin k → ZMod q) (L : Finset (Fin k → ZMod q)) (ℓ : Nat),
    IsPrimePow q → r ∣ k → r < k →
    C = stdSet k q ∪ Cp ∪ Cd ∧
    Disjoint (stdSet k q) Cp ∧ Disjoint (stdSet k q ∪ Cp) Cd ∧
    Cp.card = k / r ∧ (∀ v ∈ Cp, wtVec v = r) ∧
    Cd.card = d - 2 ∧ (∀ v ∈ Cd, wtVec v = k) ∧
    cp ∈ Cp → c2 ∈ Cd → L ⊆ C →
    locExact C c2 ℓ ∧ L.card = ℓ ∧ c2 = ∑ u ∈ L, u →
    r ≤ ((rowSet cp Cd) ∩ L).card

end Audit.A3759s12
