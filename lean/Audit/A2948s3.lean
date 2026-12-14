import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s3

open Classical

noncomputable def sPow {G : Type*} [Group G] (S : Set G) (n : Nat) : Set G :=
  {x | ∃ l : List G, l.length = n ∧ l.all (fun y => y ∈ S) ∧
    x = l.foldl (· * ·) 1}

def ball {G : Type*} [Group G] (S : Set G) (R : ℝ) : Set G :=
  {g | ∃ n : Nat, (n : ℝ) ≤ R ∧ g ∈ sPow S n}

noncomputable def growthCard {G : Type*} [Group G] (S : Set G) (R : ℝ) : Nat :=
  (ball S R).ncard

def IsGrowthPair {G : Type*} [Group G] (S : Set G) : Prop :=
  Set.Finite S ∧ S.Nonempty ∧
    (∀ s ∈ S, s⁻¹ ∈ S) ∧
    Subgroup.closure S = ⊤

def IsRDGrowth {G : Type*} [Group G] (S : Set G) (R₀ d : ℝ) : Prop :=
  IsGrowthPair S ∧ 0 < d ∧ 0 < R₀ ∧
    Set.Finite (ball S R₀) ∧
    (growthCard S R₀ : ℝ) ≤ R₀ ^ d

def paperComm {G : Type*} [Group G] (g h : G) : G :=
  g * h * g⁻¹ * h⁻¹

def commutatorSet (G : Type*) [Group G] : Set G :=
  {x | ∃ g h : G, x = paperComm g h}

def commutatorSubgroup (G : Type*) [Group G] : Subgroup G :=
  Subgroup.closure (commutatorSet G)

def GeneratesIn {G : Type*} [Group G] (H : Subgroup G) (S : Set G) : Prop :=
  Subgroup.closure S = H

def IsInfSubgroup {G : Type*} [Group G]
    (H : Subgroup G) (S S' : Set G) (R : ℝ) : Prop :=
  H ≤ ⊤ ∧ S' ⊆ ball S R ∧ (∀ x ∈ S', x ∈ H)

def IsRDGrowthSubgroup {G : Type*} [Group G]
    (H : Subgroup G) (S' : Set G) (R₀ d : ℝ) : Prop :=
  IsRDGrowth S' R₀ d

def claim_1 : Prop :=
  ∃ C : ℝ, 100 ≤ C ∧
    ∀ d R₀ κ : ℝ,
      d ≥ 1 → 0 < κ → κ < 1 →
      R₀ ≥ C * d ^ (C / κ) →
      ∀ (G : Type*) [Group G] (S : Set G),
        IsRDGrowth S R₀ d →
        ∃ S' : Set G,
          GeneratesIn (commutatorSubgroup G) S' ∧
          (∀ s ∈ S',
            ∃ e e' : G, ∃ g : G,
              e ∈ S ∧ e' ∈ S ∧
              g ∈ ball S (1 / 2 * R₀ ^ κ - 4) ∧
              s = g * paperComm e e' * g⁻¹) ∧
          IsInfSubgroup (commutatorSubgroup G) S S' (R₀ ^ κ) ∧
          IsRDGrowthSubgroup (commutatorSubgroup G) S'
            (R₀ ^ (1 - κ)) (d / (1 - κ))

end Audit.A2948s3
