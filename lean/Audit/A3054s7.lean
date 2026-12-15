import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3054s7

def IsTournament (V : Type) (E : V → V → Prop) : Prop :=
  (∀ v : V, ¬ E v v) ∧
    ∀ u v : V, u ≠ v → (E u v ∧ ¬ E v u) ∨ (E v u ∧ ¬ E u v)

def IsTransitiveOn (V : Type) (E : V → V → Prop) (X : Finset V) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, ∀ w ∈ X, E u v → E v w → E u w

noncomputable def TournamentAlpha (V : Type) (E : V → V → Prop) : ℕ :=
  sSup {n : ℕ | ∃ X : Finset V, IsTransitiveOn V E X ∧ X.card = n}

def TournamentFree (VS : Type) (ES : VS → VS → Prop) (VT : Type) (ET : VT → VT → Prop) : Prop :=
  ∀ f : VS → VT, Function.Injective f → ¬ (∀ a b : VS, ES a b ↔ ET (f a) (f b))

def HasErdosHajnalProperty (V : Type) (E : V → V → Prop) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (VT : Type) [Fintype VT] (ET : VT → VT → Prop),
    IsTournament VT ET → TournamentFree V E VT ET →
      (TournamentAlpha VT ET : ℝ) ≥ (Fintype.card VT : ℝ) ^ δ

def ObtainedBySubstitution (V1 : Type) (E1 : V1 → V1 → Prop) (V2 : Type) (E2 : V2 → V2 → Prop)
    (VS : Type) (ES : VS → VS → Prop) : Prop :=
  ∃ v : V1, ∃ e : VS ≃ ({x : V1 // x ≠ v} ⊕ V2),
    (∀ (x y : {x : V1 // x ≠ v}) (a b : VS), e a = Sum.inl x → e b = Sum.inl y →
      (ES a b ↔ E1 x.1 y.1)) ∧
    (∀ (x y : V2) (a b : VS), e a = Sum.inr x → e b = Sum.inr y →
      (ES a b ↔ E2 x y)) ∧
    (∀ (x : {x : V1 // x ≠ v}) (y : V2) (a b : VS), e a = Sum.inl x → e b = Sum.inr y →
      (ES a b ↔ E1 x.1 v)) ∧
    (∀ (x : V2) (y : {x : V1 // x ≠ v}) (a b : VS), e a = Sum.inr x → e b = Sum.inl y →
      (ES a b ↔ E1 v y.1))

def claim_1 : Prop :=
  ∀ (V1 V2 VS : Type) [Fintype V1] [Fintype V2] [Fintype VS]
    (E1 : V1 → V1 → Prop) (E2 : V2 → V2 → Prop) (ES : VS → VS → Prop),
    IsTournament V1 E1 → IsTournament V2 E2 → IsTournament VS ES →
    2 ≤ Fintype.card V1 → 2 ≤ Fintype.card V2 →
    HasErdosHajnalProperty V1 E1 → HasErdosHajnalProperty V2 E2 →
    ObtainedBySubstitution V1 E1 V2 E2 VS ES →
    HasErdosHajnalProperty VS ES

end Audit.A3054s7
