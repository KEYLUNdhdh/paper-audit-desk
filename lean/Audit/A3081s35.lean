import Mathlib

set_option autoImplicit false

namespace Audit.A3081s35

def Kfam (n : ℕ) (X : Finset ℕ) : Finset (Finset ℕ) :=
  insert X (Finset.filter (fun G => (G ∩ X).card = 2) ((Finset.Icc 1 n).powersetCard 3))
def claim_1 : Prop :=
  ∀ (n : ℕ) (i j k l : ℕ) (𝒢 𝒢' : Finset (Finset ℕ)) (X Y : Finset ℕ),
    X = {j, k, l} →
    Y = (Finset.Icc 1 n) \ X →
    𝒢 = Kfam n X →
    i ∈ Y →
    j ∈ X →
    𝒢' ≠ 𝒢 →
    (∃ Z : Finset ℕ,
      Z ∈ 𝒢' ∧
      Z ∉ 𝒢 ∧
      i ∈ Z ∧
      j ∉ Z ∧
      ({X, {i, k, l}} : Finset (Finset ℕ)) ⊆ 𝒢 ∧
      Z ≠ {i, k, l} ∧
      (Z \ {i} ∪ {j}) ∈ 𝒢 ∧
      ∃ y : ℕ, y ∈ Y ∧ Z = {i, k, y} ∧
        (∀ w : ℕ, w ∈ Y → w ≠ y →
          ({j, l, w} : Finset ℕ) ∈ 𝒢 ∧
          ({j, l, w} : Finset ℕ) ∩ Z = ∅ ∧
          ({j, l, w} : Finset ℕ) ∉ 𝒢' ∧
          ({i, l, w} : Finset ℕ) ∈ 𝒢' ∧
          (∀ v : ℕ, v ∈ Y → v ≠ w →
            ({j, k, v} : Finset ℕ) ∈ 𝒢 ∧
            ({j, k, v} : Finset ℕ) ∩ ({j, l, w} : Finset ℕ) = ∅ ∧
            ({j, k, v} : Finset ℕ) ∉ 𝒢' ∧
            ({i, k, v} : Finset ℕ) ∈ 𝒢')) ∧
        (∀ u : ℕ, u ∈ Y → ({k, l, u} : Finset ℕ) ∈ 𝒢 ∩ 𝒢') ∧
        𝒢 = Kfam n {i, k, l} ∧
        ∃ X' : Finset ℕ, 𝒢' = Kfam n X')

end Audit.A3081s35
