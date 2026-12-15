import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3038s5

def hatEmpty {d : ℕ} (S : Finset (Fin d)) (b : Fin d → ℕ × ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun i => if i ∈ S then {(b i).1, (b i).2} else {(b i).1})

def hatT {d : ℕ} (S T : Finset (Fin d)) (b : Fin d → ℕ × ℕ) : Finset (Fin d → ℕ × ℕ) :=
  Fintype.piFinset (fun i => if i ∈ T then {((b i).1, (b i).1), ((b i).1, (b i).2), ((b i).2, (b i).1), ((b i).2, (b i).2)} else {b i})

def barSet {d : ℕ} (X : Fin d → Finset ℕ) (T : Finset (Fin d)) : Finset (Fin d → ℕ × ℕ) :=
  Fintype.piFinset (fun i => if i ∈ T then X i ×ˢ X i else (X i).image (fun p => (p, p)))

def dFval {d : ℕ} (S : Finset (Fin d)) (F : (Fin d → ℕ) → ZMod 2) (b : Fin d → ℕ × ℕ) : ZMod 2 :=
  if (hatEmpty S b).card = 2 ^ S.card then ∑ x ∈ hatEmpty S b, F x else 0

def Gfull {d : ℕ} (S : Finset (Fin d)) : Set ((Fin d → ℕ × ℕ) → ZMod 2) :=
  {g | ∃ F : (Fin d → ℕ) → ZMod 2, ∀ b, g b = dFval S F b}

def piCard {d : ℕ} (X : Fin d → Finset ℕ) (S : Finset (Fin d)) : ℝ :=
  ((S.prod fun i => (X i).card : ℕ) : ℝ)

def nmin {d : ℕ} (X : Fin d → Finset ℕ) (S : Finset (Fin d)) : ℕ :=
  (S.image (fun i => (X i).card)).min.getD 0

def GSeps {d : ℕ} (X : Fin d → Finset ℕ) (S : Finset (Fin d)) (a : ℕ) (ε : ℝ) :
    Set ((Fin d → ℕ × ℕ) → ZMod 2) :=
  {g | g ∈ Gfull S ∧ ∃ (Z : Finset (Fin d → ℕ)) (F : (Fin d → ℕ) → ZMod 2)
      (Acard : Finset (Fin d) → ℕ) (Yc : Finset (Fin d) → Finset (Fin d → ℕ × ℕ))
      (Zbar : Finset (Fin d → ℕ × ℕ)),
      Z ⊆ Fintype.piFinset X ∧
      (∀ T, Yc T ⊆ barSet X T) ∧
      (∃ p : Fin d → ℕ, ∀ x ∈ Z, ∀ i, i ∉ S → x i = p i) ∧
      (∀ T, Acard T ≤ a) ∧
      (∀ b ∈ Zbar, hatEmpty S b ⊆ Z ∧ dFval S F b = g b) ∧
      Zbar = (barSet X S).filter (fun b => ∀ T, T ⊆ S → T ≠ S → ∃ y ∈ hatT S T b, y ∈ Yc T) ∧
      (∀ x, x ∈ Z ↔ (fun i => (x i, x i)) ∈ Yc ∅) ∧
      (((Z.filter (fun x => F x = 1)).card : ℝ) > 0.5 * (Z.card : ℝ) + ε * piCard X S ∨
        ((Z.filter (fun x => F x = 1)).card : ℝ) < 0.5 * (Z.card : ℝ) - ε * piCard X S)}

def claim_1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) (S : Finset (Fin d)) (X : Fin d → Finset ℕ),
    S.Nonempty → 2 ≤ S.card → (∀ i, (X i).Nonempty) →
    (∀ i j : Fin d, i ≠ j → Disjoint (X i) (X j)) →
    ∀ (a : ℕ) (ε : ℝ), 2 ≤ a → 0 < ε → ε < (a : ℝ)⁻¹ →
    Real.log (nmin X S : ℝ) ≥ A * (6 : ℝ) ^ S.card * Real.log ε⁻¹ →
    (Nat.card (GSeps X S a ε) : ℝ) / (Nat.card (Gfull S) : ℝ) ≤
      Real.exp (- piCard X S * (nmin X S : ℝ) ^ (-1 / 2 : ℝ))

end Audit.A3038s5
