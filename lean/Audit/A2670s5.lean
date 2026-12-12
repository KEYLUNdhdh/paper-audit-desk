import Mathlib

set_option autoImplicit false

namespace Audit.A2670s5

def innerProd {α : Type*} [Fintype α] (X Y : α → ℝ) : ℝ :=
  ∑ i, X i * Y i

def l1Norm {α : Type*} [Fintype α] (X : α → ℝ) : ℝ :=
  ∑ i, |X i|

def frobNormSq {α : Type*} [Fintype α] (X : α → ℝ) : ℝ :=
  ∑ i, (X i) ^ 2

def argminSet {α : Type*} [Fintype α] (f : (α → ℝ) → ℝ) : Set (α → ℝ) :=
  {S | ∀ T, f S ≤ f T}

def claim_1 : Prop :=
  ∀ {α : Type*} [Fintype α] (Y : α → ℝ) (Xseq Nseq Gseq : ℕ → α → ℝ)
    (lam mu : ℝ), 0 < mu → ∀ k : ℕ,
    argminSet (fun S => lam * l1Norm S +
      innerProd (Gseq k) (Y - Xseq (k + 1) - S - Nseq k) +
      mu / 2 * frobNormSq (Y - Xseq (k + 1) - S - Nseq k))
    =
    argminSet (fun S => lam * l1Norm S +
      mu / 2 * frobNormSq (S - (Y - Xseq (k + 1) - Nseq k +
        (fun i : α => Gseq k i / mu))))

end Audit.A2670s5
