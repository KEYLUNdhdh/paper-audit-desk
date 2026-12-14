import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s101

def solFinset3 {F : Type*} [DecidableEq F] [Fintype F] [AddCommMonoid F]
    (D : Finset F) (k : ℕ) (b : F) : Finset (Fin k → F) :=
  Finset.univ.filter (fun f : Fin k → F =>
    (∀ i, f i ∈ D) ∧ (∀ i j, f i = f j → i = j) ∧ (∑ i, f i) = b)

def countM3 {F : Type*} [DecidableEq F] [Fintype F] [AddCommMonoid F]
    (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  (solFinset3 D k b).card

def countNotIncl {F : Type*} [DecidableEq F] [Fintype F] [AddCommMonoid F]
    (k : ℕ) (b c : F) : ℕ :=
  (Finset.univ.filter (fun f : Fin k → F =>
    (∀ i, f i ∈ Finset.univ) ∧ (∀ i j, f i = f j → i = j) ∧
    (∑ i, f i) = b ∧ ¬ ∃ i, f i = c)).card

def countIncl {F : Type*} [DecidableEq F] [Fintype F] [AddCommMonoid F]
    (k : ℕ) (b c : F) : ℕ :=
  (Finset.univ.filter (fun f : Fin k → F =>
    (∀ i, f i ∈ Finset.univ) ∧ (∀ i j, f i = f j → i = j) ∧
    (∑ i, f i) = b ∧ ∃ i, f i = c)).card

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (k : ℕ) (b c : F),
    countNotIncl k b c =
        countM3 (Finset.univ.erase (0 : F)) k (b - c * (k : F)) ∧
    countIncl k b c =
        k * countM3 (Finset.univ.erase (0 : F)) (k - 1) (b - c * (k : F))

end Audit.A3348s101
