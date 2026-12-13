import Mathlib

set_option autoImplicit false

namespace Audit.A2887s4

def balance (d : ℕ) (m : ℕ → ℕ → ℕ) (i : ℕ) : ℤ :=
  (∑ j ∈ Finset.Ioc i d, (m i j : ℤ)) - (∑ j ∈ Finset.Icc 1 (i - 1), (m j i : ℤ))

def absM (d : ℕ) (m : ℕ → ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 d, ∑ j ∈ Finset.Ioc i d, m i j

def absDiff (d : ℕ) (l m : ℕ → ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 d, ∑ j ∈ Finset.Ioc i d, Int.natAbs ((l i j : ℤ) - (m i j : ℤ))

def IsDiagram (d n : ℕ) (lam : ℕ → ℕ) : Prop :=
  (∀ i, 1 ≤ i → i < d → lam (i + 1) ≤ lam i) ∧
    (∑ i ∈ Finset.Icc 1 d, lam i) = n

def IsSSYT (d : ℕ) (lam : ℕ → ℕ) (m : ℕ → ℕ → ℕ) : Prop :=
  (∀ i j, j ≤ i → m i j = 0) ∧
    (∀ i, 1 ≤ i → i ≤ d → (∑ j ∈ Finset.Ioc i d, m i j) ≤ lam i)

structure TableauVectors (d : ℕ) (lam : ℕ → ℕ) where
  space : Type
  normed : NormedAddCommGroup space
  innerSpace : InnerProductSpace ℂ space
  vec : (ℕ → ℕ → ℕ) → space

def claim_1 : Prop :=
  ∀ (d n : ℕ) (lam : ℕ → ℕ) (m l : ℕ → ℕ → ℕ)
    (B : TableauVectors d lam),
    IsDiagram d n lam →
    IsSSYT d lam m →
    IsSSYT d lam l →
    (∃ i, 1 ≤ i ∧ i ≤ d ∧ balance d m i ≠ balance d l i) →
    @inner ℂ B.space B.innerSpace.toInner (B.vec m) (B.vec l) = 0

end Audit.A2887s4
