import Mathlib

set_option autoImplicit false

namespace Audit.A2599s6

def GoodL {T : Type} (L : Set (T → ℝ)) : Prop :=
  (∀ f : T → ℝ, f ∈ L → ∀ g : T → ℝ, g ∈ L → f + g ∈ L) ∧
  (∀ (α : ℝ) (f : T → ℝ), f ∈ L → α • f ∈ L)
def IsotonicA {T : Type} (L : Set (T → ℝ)) (A : (T → ℝ) → ℝ) : Prop :=
  (∀ (α β : ℝ) (f g : T → ℝ), f ∈ L → g ∈ L →
    A (α • f + β • g) = α * A f + β * A g) ∧
  (∀ (f g : T → ℝ), f ∈ L → g ∈ L → (∀ t : T, g t ≤ f t) → A g ≤ A f)
def ConfigHyp {T : Type} (L : Set (T → ℝ)) (f g h : T → ℝ) (m M : ℝ)
    (A : (T → ℝ) → ℝ) : Prop :=
  GoodL L ∧ h ∈ L ∧ (∀ t : T, 0 ≤ h t) ∧ f * g * h ∈ L ∧ f ^ 2 * h ∈ L ∧
  g ^ 2 * h ∈ L ∧ m • g ≤ f ∧ f ≤ M • g ∧ IsotonicA L A ∧ 0 < A h
def BoundsIneq {T : Type} (f g h : T → ℝ) (m M C : ℝ)
    (A : (T → ℝ) → ℝ) : Prop :=
  0 ≤ A (h * f ^ 2) * A (h * g ^ 2) - (A (h * f * g)) ^ 2 ∧
  A (h * f ^ 2) * A (h * g ^ 2) - (A (h * f * g)) ^ 2 ≤
    C * (M - m) ^ 2 * (A (h * g ^ 2)) ^ 2
def claim_1 : Prop :=
  (∀ (T : Type) (L : Set (T → ℝ)) (f g h : T → ℝ) (m M : ℝ)
    (A : (T → ℝ) → ℝ), ConfigHyp L f g h m M A →
    BoundsIneq f g h m M (1 / 4) A) ∧
  (∀ C : ℝ, C < 1 / 4 → ∃ (T : Type) (L : Set (T → ℝ)) (f g h : T → ℝ)
    (m M : ℝ) (A : (T → ℝ) → ℝ), ConfigHyp L f g h m M A ∧
    ¬ BoundsIneq f g h m M C A)

end Audit.A2599s6
