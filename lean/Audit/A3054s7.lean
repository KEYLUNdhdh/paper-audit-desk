import Mathlib

set_option autoImplicit false

namespace Audit.A3054s7

def IsTournament {V : Type} (R : V → V → Prop) : Prop :=
  (∀ a : V, ¬ R a a) ∧ (∀ a b : V, a ≠ b → (R a b ↔ ¬ R b a))

def HasInducedIso {VH VG : Type} (H : VH → VH → Prop) (G : VG → VG → Prop) : Prop :=
  ∃ f : VH → VG, Function.Injective f ∧ ∀ a b : VH, H a b ↔ G (f a) (f b)

def SFreeTournament {VS VT : Type} (S : VS → VS → Prop) (T : VT → VT → Prop) : Prop :=
  ¬ HasInducedIso S T

def IsTransitiveSet {V : Type} (R : V → V → Prop) (s : Set V) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, R a b → R b c → R a c

def HasErdosHajnalPropertyTournament {VS : Type} [Fintype VS] (S : VS → VS → Prop) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (VT : Type) [Fintype VT] (T : VT → VT → Prop), IsTournament T → SFreeTournament S T →
      ∃ s : Set VT, IsTransitiveSet T s ∧ (s.ncard : ℝ) ≥ (Fintype.card VT : ℝ) ^ δ

def SubstAdj {X Y : Type} (R1 : X → X → Prop) (R2 : Y → Y → Prop) (v : X) :
    ({x // x ≠ v} ⊕ Y) → ({x // x ≠ v} ⊕ Y) → Prop
  | Sum.inl x, Sum.inl y => R1 x.1 y.1
  | Sum.inl x, Sum.inr _ => R1 x.1 v
  | Sum.inr _, Sum.inl y => R1 v y.1
  | Sum.inr x, Sum.inr y => R2 x y

def ObtainedBySubstitutionTournament {V X Y : Type} [Fintype X] [Fintype Y]
    (S : V → V → Prop) (S1 : X → X → Prop) (S2 : Y → Y → Prop) : Prop :=
  2 ≤ Fintype.card X ∧ 2 ≤ Fintype.card Y ∧
    ∃ v : X, ∃ e : V ≃ ({x // x ≠ v} ⊕ Y),
      ∀ a b : V, S a b ↔ SubstAdj S1 S2 v (e a) (e b)

def claim_1 : Prop :=
  ∀ (V1 : Type) [Fintype V1] (S1 : V1 → V1 → Prop), IsTournament S1 →
    ∀ (V2 : Type) [Fintype V2] (S2 : V2 → V2 → Prop), IsTournament S2 →
      HasErdosHajnalPropertyTournament S1 → HasErdosHajnalPropertyTournament S2 →
      ∀ (V : Type) [Fintype V] (S : V → V → Prop), IsTournament S →
        ObtainedBySubstitutionTournament S S1 S2 → HasErdosHajnalPropertyTournament S

end Audit.A3054s7
