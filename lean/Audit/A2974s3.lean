import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2974s3

def groundSet (m : ℕ) : Finset ℕ := Finset.Icc 1 m

def subfamily (F : Finset (Finset ℕ)) (j : ℕ) : Finset (Finset ℕ) :=
  F.filter (fun A => j ∈ A)

def deletedFamily (F : Finset (Finset ℕ)) (i : ℕ) : Finset (Finset ℕ) :=
  F.image (fun A => A \ {i})

def deletedSub (F : Finset (Finset ℕ)) (i j : ℕ) : Finset (Finset ℕ) :=
  (deletedFamily F i).filter (fun A => j ∈ A)

def deletedSubNot (F : Finset (Finset ℕ)) (i j : ℕ) : Finset (Finset ℕ) :=
  (deletedFamily F i).filter (fun A => j ∉ A)

def overlapX (F : Finset (Finset ℕ)) (i j : ℕ) : ℕ :=
  (F.filter (fun A => i ∉ A ∧ j ∈ A) ∩
    (F.filter (fun B => i ∈ B ∧ j ∈ B)).image (fun B => B \ {i})).card

def overlapY (F : Finset (Finset ℕ)) (i j : ℕ) : ℕ :=
  (F.filter (fun A => i ∉ A ∧ j ∉ A) ∩
    (F.filter (fun B => i ∈ B ∧ j ∉ B)).image (fun B => B \ {i})).card

def claim_1 : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    F.biUnion id = groundSet m →
    ∀ i ∈ groundSet m, ∀ j ∈ groundSet m, j ≠ i →
      (0 : ℝ) ≤ (overlapX F i j : ℝ) ∧
      (overlapX F i j : ℝ) ≤ (deletedSub F i j).card ∧
      (0 : ℝ) ≤ (overlapY F i j : ℝ) ∧
      (overlapY F i j : ℝ) ≤ (deletedSubNot F i j).card ∧
      ((subfamily F j).card : ℝ) / (F.card : ℝ) =
        ((deletedSub F i j).card + (overlapX F i j : ℝ)) /
          ((deletedSub F i j).card + (deletedSubNot F i j).card +
            (overlapX F i j : ℝ) + (overlapY F i j : ℝ))

end Audit.A2974s3
