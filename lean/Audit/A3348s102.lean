import Mathlib

set_option autoImplicit false

namespace Audit.A3348s102

def solFinset4 {F : Type*} [DecidableEq F] [Fintype F] [AddCommMonoid F]
    (D : Finset F) (k : ℕ) (b : F) : Finset (Fin k → F) :=
  Finset.univ.filter (fun f : Fin k → F =>
    (∀ i, f i ∈ D) ∧ (∀ i j, f i = f j → i = j) ∧ (∑ i, f i) = b)

def countM4 {F : Type*} [DecidableEq F] [Fintype F] [AddCommMonoid F]
    (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  (solFinset4 D k b).card

def fallingInt (x : ℤ) (k : ℕ) : ℤ :=
  ∏ i ∈ Finset.range k, (x - (i : ℤ))

def dVal {F : Type*} [Field F] [Fintype F] [DecidableEq F] (k : ℕ) : ℤ :=
  (countM4 (Finset.univ.erase (0 : F)) k (1 : F) : ℤ) -
    (countM4 (Finset.univ.erase (0 : F)) k (0 : F) : ℤ)

def vInt {F : Type*} [Zero F] [DecidableEq F] (q : ℕ) (b : F) : ℤ :=
  if b = 0 then (q : ℤ) - 1 else -1

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p : ℕ),
    Nat.Prime p → CharP F p →
    ∀ (k : ℕ) (b : F),
      (¬ p ∣ k →
        dVal (F := F) k + (k : ℤ) * dVal (F := F) (k - 1) = 0 ∧
        (Fintype.card F : ℤ) * (countM4 Finset.univ k b : ℤ) =
          fallingInt (Fintype.card F : ℤ) k -
            vInt (Fintype.card F) b *
              (dVal (F := F) k + (k : ℤ) * dVal (F := F) (k - 1))) ∧
      (p ∣ k →
        dVal (F := F) k + (k : ℤ) * dVal (F := F) (k - 1) =
          (Fintype.card F : ℤ) * dVal (F := F) (k - 1) ∧
        (countM4 Finset.univ k b : ℤ) =
          (Fintype.card F : ℤ) *
            (countM4 (Finset.univ.erase (0 : F)) (k - 1) b : ℤ) ∧
        (countM4 Finset.univ k b : ℤ) =
          fallingInt ((Fintype.card F : ℤ) - 1) (k - 1) -
            vInt (Fintype.card F) b * dVal (F := F) (k - 1))

end Audit.A3348s102
