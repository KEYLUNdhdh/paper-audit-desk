import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s7

instance factPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

noncomputable abbrev GF4 := GaloisField 2 2

noncomputable def wtGF {n : Nat} (u : Fin n → GF4) : Nat := by
  classical
  exact (Finset.univ.filter fun j => u j ≠ 0).card

def wtBin {n : Nat} (u : Fin n → ZMod 2) : Nat :=
  (Finset.univ.filter fun j => u j ≠ 0).card

noncomputable def traceStar {n : Nat} (u v : Fin n → GF4) : GF4 :=
  ∑ j, (u j * (v j) ^ 2 + (u j) ^ 2 * v j)

def dotBin {n : Nat} (u v : Fin n → ZMod 2) : ZMod 2 :=
  ∑ j, u j * v j

noncomputable def supportVec {n : Nat} (u : Fin n → GF4) : Fin n → ZMod 2 := by
  classical
  exact fun j => if u j = 0 then 0 else 1

noncomputable def binGen {n : Nat} (C : Submodule GF4 (Fin n → GF4)) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) {w | ∃ u, u ∈ C ∧ w = supportVec u}

def isDualGF {n : Nat} (C : Submodule GF4 (Fin n → GF4)) (u : Fin n → GF4) : Prop :=
  ∀ v, v ∈ C → traceStar u v = 0

def isQuantumCode {n : Nat} (k d : Nat) (C : Submodule GF4 (Fin n → GF4)) : Prop :=
  Nat.card ↥C = 2 ^ (n - k) ∧
  (∀ u v, u ∈ C → v ∈ C → traceStar u v = 0) ∧
  (∀ u, isDualGF C u → u ∉ C → d ≤ wtGF u)

def claim_1 : Prop :=
  ∀ (n k d : Nat) (C : Submodule GF4 (Fin n → GF4)),
    k ≤ n →
    isQuantumCode k d C →
    ∀ m : Nat,
      (∃ w : Fin n → ZMod 2,
        (∀ x, x ∈ binGen C → dotBin w x = 0) ∧ wtBin w = m) →
      ∃ k' d',
        k - m ≤ k' ∧
        d ≤ d' ∧
        ∃ C' : Submodule GF4 (Fin (n - m) → GF4), isQuantumCode k' d' C'

end Audit.A3807s7
