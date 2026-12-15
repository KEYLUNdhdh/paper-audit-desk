import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s5

open Finset

noncomputable def boxAvg (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X]
    (I : Type*) [Fintype I] [DecidableEq I] (g : (I → X) → ℝ) : ℝ :=
  (∑ m0 : I → X, ∑ m1 : I → X,
      ∏ ω : I → Bool, g (fun i => if ω i then m1 i else m0 i))
    / ((Fintype.card X ^ Fintype.card I : ℕ) : ℝ) ^ 2

noncomputable def boxNorm (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X]
    (I : Type*) [Fintype I] [DecidableEq I] (g : (I → X) → ℝ) : ℝ :=
  Real.rpow (boxAvg X I g) (1 / (2 ^ Fintype.card I : ℝ))

noncomputable def weightedBoxAvg (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X]
    (A : Type*) [Fintype A] [DecidableEq A]
    (f : (A → X) → ℝ) (ν : (a : A) → (({b // b ≠ a} → X) → ℝ)) : ℝ :=
  (∑ m0 : A → X, ∑ m1 : A → X,
      (∏ ω : A → Bool, f (fun a => if ω a then m1 a else m0 a))
        * ∏ a : A, ∏ ωa : {b // b ≠ a} → Bool,
            ν a (fun b => if ωa b then m1 b.1 else m0 b.1))
    / ((Fintype.card X ^ Fintype.card A : ℕ) : ℝ) ^ 2

noncomputable def weightedBoxNorm (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X]
    (A : Type*) [Fintype A] [DecidableEq A]
    (f : (A → X) → ℝ) (ν : (a : A) → (({b // b ≠ a} → X) → ℝ)) : ℝ :=
  Real.rpow (weightedBoxAvg X A f ν) (1 / (2 ^ Fintype.card A : ℝ))

def claim_1 : Prop :=
  ∀ (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X]
    (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A]
    (f : (A → X) → ℝ)
    (fα : (a : A) → (({b // b ≠ a} → X) → ℝ))
    (να : (a : A) → (({b // b ≠ a} → X) → ℝ)),
    (∀ a : A, ∀ m, 0 ≤ να a m) →
    (∀ a : A, ∀ m, |fα a m| ≤ να a m) →
    |(∑ m : A → X, f m * ∏ a : A, fα a (fun b => m b.1))
        / ((Fintype.card X ^ Fintype.card A : ℕ) : ℝ)|
      ≤ |weightedBoxNorm X A f να|
        * ∏ a : A, Real.rpow (boxNorm X {b // b ≠ a} (να a)) (1 / 2)

end Audit.A3138s5
