import Mathlib

set_option autoImplicit false

namespace Audit.A3054s6

def IsGraph {V : Type} (R : V → V → Prop) : Prop :=
  (∀ a : V, ¬ R a a) ∧ (∀ a b : V, R a b → R b a)

def HasInducedIso {VH VG : Type} (H : VH → VH → Prop) (G : VG → VG → Prop) : Prop :=
  ∃ f : VH → VG, Function.Injective f ∧ ∀ a b : VH, H a b ↔ G (f a) (f b)

def HFreeGraph {VH VG : Type} (H : VH → VH → Prop) (G : VG → VG → Prop) : Prop :=
  ¬ HasInducedIso H G

def CompleteTo {V : Type} (R : V → V → Prop) (A B : Set V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, R a b

def AnticompleteTo {V : Type} (R : V → V → Prop) (A B : Set V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ R a b

def IsCliqueSet {V : Type} (R : V → V → Prop) (s : Set V) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → R a b

def claim_1 : Prop :=
  ∀ (VH : Type) [Fintype VH] (H : VH → VH → Prop), IsGraph H →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (VG : Type) [Fintype VG] (G : VG → VG → Prop), IsGraph G → HFreeGraph H G →
        (∀ s : Set VG, IsCliqueSet G s → (s.ncard : ℝ) < (Fintype.card VG : ℝ) ^ δ) →
        ∃ A B : Set VG, Disjoint A B ∧
          (A.ncard : ℝ) ≥ (Fintype.card VG : ℝ) ^ δ ∧
          (B.ncard : ℝ) ≥ (Fintype.card VG : ℝ) ^ δ ∧
          AnticompleteTo G A B

end Audit.A3054s6
