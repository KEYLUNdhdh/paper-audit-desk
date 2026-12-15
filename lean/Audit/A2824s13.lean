import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s13

def DeltaSet (X : Type) [MetricSpace X] : Set (X → ℝ) :=
  {f | ∀ x y : X, dist x y ≤ f x + f y}

def TightSet (X : Type) [MetricSpace X] : Set (X → ℝ) :=
  {f | (∀ x y : X, dist x y ≤ f x + f y) ∧ ∀ x : X, ∃ y : X, f x + f y = dist x y}

def EdgeSet (X : Type) [MetricSpace X] (f : X → ℝ) : Set (X × X) :=
  {p | f p.1 + f p.2 = dist p.1 p.2}

def AdmissibleSet (X : Type) [MetricSpace X] (A : Set (X × X)) : Prop :=
  ∃ f : X → ℝ, f ∈ TightSet X ∧ EdgeSet X f = A

def AffineSetHA (X : Type) [MetricSpace X] (A : Set (X × X)) : Set (X → ℝ) :=
  {g | ∀ p ∈ A, g p.1 + g p.2 = dist p.1 p.2}

def DirectionSub (X : Type) [MetricSpace X] (A : Set (X × X)) : Submodule ℝ (X → ℝ) where
  carrier := {g | ∀ p ∈ A, g p.1 + g p.2 = 0}
  add_mem' := by
    intro g h hg hh p hp
    have hg1 := hg p hp
    have hh1 := hh p hp
    simp only [Pi.add_apply]
    linarith
  zero_mem' := by
    intro p hp
    simp
  smul_mem' := by
    intro c g hg p hp
    have hg1 := hg p hp
    simp only [Pi.smul_apply, smul_eq_mul]
    have hfactor : c * g p.1 + c * g p.2 = c * (g p.1 + g p.2) := by ring
    rw [hfactor, hg1, mul_zero]

noncomputable def RankA (X : Type) [MetricSpace X] (A : Set (X × X)) : ℕ :=
  Module.finrank ℝ (DirectionSub X A)

noncomputable def SupDist (X : Type) (f g : X → ℝ) : ℝ :=
  ⨆ x : X, |f x - g x|

def IsInjectiveForDist (Y : Type) (d : Y → Y → ℝ) : Prop :=
  Nonempty Y ∧ ∀ (B : Type) [MetricSpace B] (S : Set B) (f : S → Y),
    (∀ a b : S, d (f a) (f b) ≤ dist a b) →
    ∃ g : B → Y, (∀ a b : B, d (g a) (g b) ≤ dist a b) ∧ ∀ a : S, g a = f a

noncomputable def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] (A : Set (X × X)) (n : ℕ),
    AdmissibleSet X A →
    Module.Finite ℝ (DirectionSub X A) →
    n = RankA X A →
    1 ≤ n →
    (∀ g ∈ AffineSetHA X A, ∀ h ∈ AffineSetHA X A, ∃ C : ℝ, ∀ x : X, |g x - h x| ≤ C) ∧
    (∃ F : AffineSetHA X A → PiLp ⊤ (fun _ : Fin n => ℝ),
      Function.Bijective F ∧
      (∀ p q : AffineSetHA X A, ∀ t : ℝ, ∀ r : AffineSetHA X A,
        r.1 = t • p.1 + (1 - t) • q.1 → F r = t • F p + (1 - t) • F q) ∧
      ∀ p q : AffineSetHA X A, dist (F p) (F q) = SupDist X p.1 q.1) ∧
    IsInjectiveForDist (AffineSetHA X A) (fun p q => SupDist X p.1 q.1)

end Audit.A2824s13
