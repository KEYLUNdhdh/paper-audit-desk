import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2697s14

def lieCoeff (i j k : ℕ) : ℤ :=
  if i = 0 ∧ 1 ≤ j ∧ j ≤ 8 ∧ k = j + 1 then 1
  else if i = 1 ∧ j = 2 ∧ k = 4 then 1
  else if i = 1 ∧ j = 2 ∧ k = 5 then 1
  else if i = 1 ∧ j = 3 ∧ k = 5 then 1
  else if i = 1 ∧ j = 3 ∧ k = 6 then 1
  else if i = 1 ∧ j = 4 ∧ k = 6 then 2
  else if i = 1 ∧ j = 4 ∧ k = 7 then 3
  else if i = 1 ∧ j = 4 ∧ k = 8 then 25
  else if i = 1 ∧ j = 5 ∧ k = 7 then 3
  else if i = 1 ∧ j = 5 ∧ k = 8 then 5
  else if i = 1 ∧ j = 5 ∧ k = 9 then 50
  else if i = 1 ∧ j = 6 ∧ k = 8 then 7
  else if i = 1 ∧ j = 6 ∧ k = 9 then 5
  else if i = 1 ∧ j = 7 ∧ k = 9 then 14
  else if i = 1 ∧ j = 8 ∧ k = 9 then -1
  else if i = 2 ∧ j = 3 ∧ k = 6 then -1
  else if i = 2 ∧ j = 3 ∧ k = 7 then -2
  else if i = 2 ∧ j = 3 ∧ k = 8 then -25
  else if i = 2 ∧ j = 4 ∧ k = 7 then -1
  else if i = 2 ∧ j = 4 ∧ k = 8 then -2
  else if i = 2 ∧ j = 4 ∧ k = 9 then -25
  else if i = 2 ∧ j = 5 ∧ k = 8 then -4
  else if i = 2 ∧ j = 6 ∧ k = 9 then -7
  else if i = 2 ∧ j = 7 ∧ k = 9 then 1
  else if i = 3 ∧ j = 4 ∧ k = 8 then 3
  else if i = 3 ∧ j = 4 ∧ k = 9 then -2
  else if i = 3 ∧ j = 5 ∧ k = 9 then 3
  else if i = 3 ∧ j = 6 ∧ k = 9 then -1
  else if i = 4 ∧ j = 5 ∧ k = 9 then 1
  else 0

def lieBracketK (K : Type*) [CommRing K] (x y : Fin 10 → K) : Fin 10 → K :=
  fun k => ∑ i : Fin 10, ∑ j : Fin 10, x i * y j * (lieCoeff i.val j.val k.val : K)

def basisVec (K : Type*) [CommRing K] (i : Fin 10) : Fin 10 → K :=
  fun j => if i = j then 1 else 0

def IsStrictUpper (K : Type*) [CommRing K] (M : Matrix (Fin 11) (Fin 11) K) : Prop :=
  ∀ i j : Fin 11, j ≤ i → M i j = 0

def IsLieMorphism (K : Type*) [Field K]
    (ρ : (Fin 10 → K) → Matrix (Fin 11) (Fin 11) K) : Prop :=
  (∀ x y, ρ (x + y) = ρ x + ρ y) ∧
  (∀ (c : K) x, ρ (c • x) = c • ρ x) ∧
  (∀ x y, ρ (lieBracketK K x y) = ρ x * ρ y - ρ y * ρ x) ∧
  (∀ x, IsStrictUpper K (ρ x))

def claim_1 : Prop :=
  ∀ (K : Type*) [Field K],
    ∀ (ρ σ : (Fin 10 → K) → Matrix (Fin 11) (Fin 11) K),
      IsLieMorphism K ρ → IsLieMorphism K σ →
      ρ (basisVec K 0) = σ (basisVec K 0) →
      ρ (basisVec K 1) = σ (basisVec K 1) →
      ρ = σ

end Audit.A2697s14
