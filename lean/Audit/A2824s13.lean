import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s13

def Dset (X : Type) [MetricSpace X] : Set (X → ℝ) :=
  {f | ∀ x y, dist x y ≤ f x + f y}

def Aof (X : Type) [MetricSpace X] (f : X → ℝ) : Set (X × X) :=
  {p | f p.1 + f p.2 = dist p.1 p.2}

def Hset (X : Type) [MetricSpace X] (A : Set (X × X)) : Set (X → ℝ) :=
  {g | ∀ x y, (x, y) ∈ A → g x + g y = dist x y}

def Admissible (X : Type) [MetricSpace X] (A : Set (X × X)) : Prop :=
  ∃ f, f ∈ Dset X ∧ Aof X f = A ∧ ∀ x, ∃ y, f x + f y = dist x y

def dirSub (X : Type) [MetricSpace X] (A : Set (X × X)) : Submodule ℝ (X → ℝ) where
  carrier := {g | ∀ x y, (x, y) ∈ A → g x + g y = 0}
  add_mem' := by
    intro a b ha hb x y hxy
    have ha1 := ha x y hxy
    have hb1 := hb x y hxy
    show (a + b) x + (a + b) y = 0
    simp only [Pi.add_apply]
    linarith
  zero_mem' := by
    intro x y hxy
    simp
  smul_mem' := by
    intro c a ha x y hxy
    have ha1 := ha x y hxy
    show (c • a) x + (c • a) y = 0
    simp only [Pi.smul_apply, smul_eq_mul]
    have hmul : c * a x + c * a y = c * (a x + a y) := by ring
    rw [hmul, ha1]
    simp

noncomputable def sDist (X : Type) (g h : X → ℝ) : ℝ :=
  ⨆ x, |g x - h x|

def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] (A : Set (X × X)) (n : ℕ),
    Admissible X A →
    FiniteDimensional ℝ ↥(dirSub X A) →
    Module.finrank ℝ ↥(dirSub X A) = n →
    1 ≤ n →
    (∀ g, g ∈ Hset X A → ∀ h, h ∈ Hset X A →
      ∃ C, 0 ≤ C ∧ ∀ x, |g x - h x| ≤ C) ∧
    (∃ φ : (X → ℝ) → (Fin n → ℝ),
      (∀ g, g ∈ Hset X A → ∀ h, h ∈ Hset X A → ∀ t : ℝ,
        φ ((1 - t) • g + t • h) = (1 - t) • φ g + t • φ h) ∧
      (∀ g, g ∈ Hset X A → ∀ h, h ∈ Hset X A → φ g = φ h → g = h) ∧
      (∀ y, ∃ g, g ∈ Hset X A ∧ φ g = y) ∧
      (∀ g, g ∈ Hset X A → ∀ h, h ∈ Hset X A →
        sDist X g h = ⨆ i, |φ g i - φ h i|)) ∧
    (∀ (ι : Type) (x : ι → X → ℝ), (∀ i, x i ∈ Hset X A) →
      ∀ r : ι → ℝ,
        (∀ i j, sDist X (x i) (x j) ≤ r i + r j) →
        ∃ g, g ∈ Hset X A ∧ ∀ i, sDist X g (x i) ≤ r i)

end Audit.A2824s13
