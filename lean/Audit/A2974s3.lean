import Mathlib

set_option autoImplicit false

namespace Audit.A2974s3

def famHyp (m : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  F ⊆ (Finset.Icc 1 m).powerset ∧
  F.biUnion id = Finset.Icc 1 m ∧
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

def Gfam (F : Finset (Finset ℕ)) (i : ℕ) : Finset (Finset ℕ) :=
  F.image (fun A => A \ {i})

def xval (F : Finset (Finset ℕ)) (i j : ℕ) : ℕ :=
  ((F.filter (fun A => i ∉ A ∧ j ∈ A)) ∩
    ((F.filter (fun B => i ∈ B ∧ j ∈ B)).image (fun B => B \ {i}))).card

def yval (F : Finset (Finset ℕ)) (i j : ℕ) : ℕ :=
  ((F.filter (fun A => i ∉ A ∧ j ∉ A)) ∩
    ((F.filter (fun B => i ∈ B ∧ j ∉ B)).image (fun B => B \ {i}))).card

def claim_1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset ℕ)) (i j : ℕ),
    famHyp m F → m ≥ 2 → i ∈ Finset.Icc 1 m → j ∈ Finset.Icc 1 m → j ≠ i →
    0 ≤ xval F i j ∧
    xval F i j ≤ ((Gfam F i).filter (fun A => j ∈ A)).card ∧
    0 ≤ yval F i j ∧
    yval F i j ≤ ((Gfam F i).filter (fun A => j ∉ A)).card ∧
    ((F.filter (fun A => j ∈ A)).card : ℝ) / F.card =
      (((Gfam F i).filter (fun A => j ∈ A)).card + xval F i j : ℝ) /
      (((Gfam F i).filter (fun A => j ∈ A)).card +
        ((Gfam F i).filter (fun A => j ∉ A)).card + xval F i j + yval F i j : ℝ)

end Audit.A2974s3
