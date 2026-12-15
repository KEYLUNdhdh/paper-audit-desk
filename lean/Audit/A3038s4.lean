import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3038s4

def HatSet (d : ℕ) (X : Fin d → Finset ℕ) (S : Finset (Fin d)) (b : Fin d → ℕ × ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset X).filter fun x => (∀ i ∈ S, x i = (b i).1 ∨ x i = (b i).2) ∧ ∀ i ∉ S, x i = (b i).1

def BarCond (d : ℕ) (X : Fin d → Finset ℕ) (S : Finset (Fin d)) (Z : Finset (Fin d → ℕ)) (b : Fin d → ℕ × ℕ) : Prop :=
  (∀ i, (b i).1 ∈ X i) ∧ (∀ i ∈ S, (b i).2 ∈ X i) ∧ (∀ i ∉ S, (b i).2 = (b i).1) ∧ HatSet d X S b ⊆ Z

def dFval (d : ℕ) (X : Fin d → Finset ℕ) (S : Finset (Fin d)) (Z : Finset (Fin d → ℕ)) (F : (Fin d → ℕ) → ZMod 2) (p : {b // BarCond d X S Z b}) : ZMod 2 :=
  if (HatSet d X S p.1).card = 2 ^ S.card then ∑ x ∈ HatSet d X S p.1, F x else 0

def GSet (d : ℕ) (X : Fin d → Finset ℕ) (S : Finset (Fin d)) (Z : Finset (Fin d → ℕ)) : Set ({b // BarCond d X S Z b} → ZMod 2) :=
  Set.range fun F => dFval d X S Z F

def GSetEps (d : ℕ) (X : Fin d → Finset ℕ) (S : Finset (Fin d)) (Z : Finset (Fin d → ℕ)) (ε : ℝ) : Set ({b // BarCond d X S Z b} → ZMod 2) :=
  {g | g ∈ GSet d X S Z ∧ ∃ F : (Fin d → ℕ) → ZMod 2, dFval d X S Z F = g ∧ (((Z.filter fun x => F x = 1).card : ℝ) > (0.5 + ε) * (Z.card : ℝ) ∨ ((Z.filter fun x => F x = 1).card : ℝ) < (0.5 - ε) * (Z.card : ℝ))}

def PiSCard (d : ℕ) (X : Fin d → Finset ℕ) (S : Finset (Fin d)) : ℕ :=
  (Fintype.piFinset fun i : S => X i.1).card

def claim_1 : Prop :=
  ∀ (d : ℕ) (X : Fin d → Finset ℕ) (S : Finset (Fin d)) (Z : Finset (Fin d → ℕ)) (δ ε : ℝ) (n : ℕ),
    (∀ i, (X i).Nonempty) →
    (∀ i j, i ≠ j → Disjoint (X i) (X j)) →
    S.Nonempty →
    2 ≤ S.card →
    Z ⊆ Fintype.piFinset X →
    (∃ c : Fin d → ℕ, ∀ x ∈ Z, ∀ i ∉ S, x i = c i) →
    0 < δ →
    δ * (PiSCard d X S : ℝ) ≤ (Z.card : ℝ) →
    (∀ i ∈ S, n ≤ (X i).card) →
    0 < ε →
    ((GSetEps d X S Z ε).ncard : ℝ) / ((GSet d X S Z).ncard : ℝ) ≤ Real.exp ((PiSCard d X S : ℝ) * (-δ * ε ^ 2 + (2 : ℝ) ^ (S.card + 2) * (n : ℝ) ^ (-1 / (2 : ℝ) ^ S.card)))

end Audit.A3038s4
