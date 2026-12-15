import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3858s51

def HasLocVec (F : Type) [Field F] (n k : Nat) (C : Fin n → Fin k → F)
    (v : Fin k → F) (r : Nat) : Prop :=
  ∃ R : Finset (Fin n), R.card = r ∧ (∀ j ∈ R, C j ≠ v) ∧
    ∃ lam : Fin n → F, v = ∑ j ∈ R, lam j • C j

def LocEqVec (F : Type) [Field F] (n k : Nat) (C : Fin n → Fin k → F)
    (v : Fin k → F) (r : Nat) : Prop :=
  HasLocVec F n k C v r ∧ ∀ m : Nat, m < r → ¬ HasLocVec F n k C v m

def LocGtVec (F : Type) [Field F] (n k : Nat) (C : Fin n → Fin k → F)
    (v : Fin k → F) (r : Nat) : Prop :=
  ∃ m : Nat, r < m ∧ LocEqVec F n k C v m

def HasDistanceVec (F : Type) [Field F] (n k d : Nat) (C : Fin n → Fin k → F) : Prop :=
  ∀ S : Finset (Fin n), Module.finrank F (Submodule.span F (C '' ↑S)) ≤ k - 1 → S.card ≤ n - d

def FullRankVec (F : Type) [Field F] (n k : Nat) (C : Fin n → Fin k → F) : Prop :=
  Module.finrank F (Submodule.span F (Set.range C)) = k

def StandardVec (F : Type) [Field F] {k : Nat} (i : Fin k) : Fin k → F :=
  fun j : Fin k => if j = i then (1 : F) else 0

def SystematicVec (F : Type) [Field F] (n k : Nat) (C : Fin n → Fin k → F) : Prop :=
  ∀ i : Fin k, StandardVec F i ∈ Set.range C

def InfoLocalityVec (F : Type) [Field F] (n k r : Nat) (C : Fin n → Fin k → F) : Prop :=
  ∃ I : Set (Fin k → F), I ⊆ Set.range C ∧
    Submodule.span F I = ⊤ ∧
    ∀ v ∈ I, ∃ m : Nat, m ≤ r ∧ LocEqVec F n k C v m

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k d r : Nat) (C : Fin n → Fin k → F),
    n = k + k / r + d - 2 →
    r < d + 3 →
    r < k →
    r ∣ k →
    SystematicVec F n k C →
    InfoLocalityVec F n k r C →
    FullRankVec F n k C →
    HasDistanceVec F n k d C →
    ∃ I Cp Cpp : Set (Fin k → F),
      I ⊆ Set.range C ∧ Cp ⊆ Set.range C ∧ Cpp ⊆ Set.range C ∧
      Disjoint I Cp ∧ Disjoint I Cpp ∧ Disjoint Cp Cpp ∧
      I ∪ Cp ∪ Cpp = Set.range C ∧
      (∀ c ∈ I ∪ Cp, LocEqVec F n k C c r) ∧
      (∀ c ∈ Cpp, LocGtVec F n k C c r)

end Audit.A3858s51
