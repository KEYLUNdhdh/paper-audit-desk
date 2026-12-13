import Mathlib

set_option autoImplicit false

namespace Audit.A3038s4

def piSCard {d : ℕ} (Xi : Fin d → Finset ℕ) (S : Finset (Fin d)) : ℕ :=
  ∏ i ∈ S, (Xi i).card

def hatSet {d : ℕ} (S : Finset (Fin d)) (c : Fin d → ℕ × ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i => if i ∈ S then {(c i).1, (c i).2} else {(c i).1}

def cubeFinset {d : ℕ} (Xi : Fin d → Finset ℕ) (S : Finset (Fin d)) : Finset (Fin d → ℕ × ℕ) :=
  Fintype.piFinset fun i => if i ∈ S then (Xi i).product (Xi i) else (Xi i).image fun a => (a, a)

noncomputable def extF {d : ℕ} (Xi : Fin d → Finset ℕ) (F : ↥(Fintype.piFinset Xi) → ZMod 2) : (Fin d → ℕ) → ZMod 2 :=
  fun x => if hx : x ∈ Fintype.piFinset Xi then F ⟨x, hx⟩ else 0

noncomputable def dOf {d : ℕ} (Xi : Fin d → Finset ℕ) (S : Finset (Fin d)) (Z : Finset (Fin d → ℕ))
    (F : (Fin d → ℕ) → ZMod 2) : ↥(cubeFinset Xi S) → ZMod 2 :=
  fun cc => if (hatSet S cc.1).card = 2 ^ S.card ∧ hatSet S cc.1 ⊆ Z then ∑ x ∈ hatSet S cc.1, F x else 0

noncomputable def GSof {d : ℕ} (Xi : Fin d → Finset ℕ) (S : Finset (Fin d)) (Z : Finset (Fin d → ℕ)) :
    Finset (↥(cubeFinset Xi S) → ZMod 2) :=
  Finset.univ.image fun F : ↥(Fintype.piFinset Xi) → ZMod 2 => dOf Xi S Z (extF Xi F)

noncomputable def GSepsof {d : ℕ} (Xi : Fin d → Finset ℕ) (S : Finset (Fin d)) (Z : Finset (Fin d → ℕ)) (ε : ℝ) :
    Finset (↥(cubeFinset Xi S) → ZMod 2) :=
  (Finset.univ.filter fun F : ↥(Fintype.piFinset Xi) → ZMod 2 =>
    (0.5 + ε) * (Z.card : ℝ) < ((Z.filter fun x => extF Xi F x = 1).card : ℝ) ∨
    ((Z.filter fun x => extF Xi F x = 1).card : ℝ) < (0.5 - ε) * (Z.card : ℝ)).image
    fun F => dOf Xi S Z (extF Xi F)

noncomputable def claim_1 : Prop :=
  ∀ (d : ℕ) (Xi : Fin d → Finset ℕ) (S : Finset (Fin d)) (Z : Finset (Fin d → ℕ)) (δ ε n : ℝ),
    (∀ i, (Xi i).Nonempty) →
    (∀ i j, i ≠ j → Disjoint (Xi i) (Xi j)) →
    S.Nonempty →
    2 ≤ S.card →
    Z ⊆ Fintype.piFinset Xi →
    (∀ z ∈ Z, ∀ z' ∈ Z, ∀ i, i ∉ S → z i = z' i) →
    0 < δ →
    δ * (piSCard Xi S : ℝ) ≤ (Z.card : ℝ) →
    (∀ i ∈ S, n ≤ (Xi i).card) →
    0 < ε →
    ((GSepsof Xi S Z ε).card : ℝ) / ((GSof Xi S Z).card : ℝ) ≤
      Real.exp ((piSCard Xi S : ℝ) * (-δ * ε ^ 2 + (2 : ℝ) ^ (S.card + 2) * n ^ (-(1 : ℝ) / (2 : ℝ) ^ S.card)))

end Audit.A3038s4
