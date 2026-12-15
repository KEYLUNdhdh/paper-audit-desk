import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3847s5

def mapeLe (p y t : ℝ) : Prop :=
  (y = 0 ∧ p ≠ y) ∨ (y = 0 ∧ p = y ∧ t ≤ 1) ∨ (y ≠ 0 ∧ t ≤ |p - y| / |y|)

def maeLe (p y t : ℝ) : Prop :=
  t ≤ |p - y|

def hPlusMAPE {d : ℕ} (G : Set ((Fin d → ℝ) → ℝ)) : Set (((Fin d → ℝ) × ℝ × ℝ) → ℝ) :=
  {h | ∃ g ∈ G, ∀ z, (mapeLe (g z.1) z.2.1 z.2.2 ∧ h z = 1) ∨ (¬ mapeLe (g z.1) z.2.1 z.2.2 ∧ h z = 0)}

def hPlusMAE {d : ℕ} (G : Set ((Fin d → ℝ) → ℝ)) : Set (((Fin d → ℝ) × ℝ × ℝ) → ℝ) :=
  {h | ∃ g ∈ G, ∀ z, (maeLe (g z.1) z.2.1 z.2.2 ∧ h z = 1) ∨ (¬ maeLe (g z.1) z.2.1 z.2.2 ∧ h z = 0)}

noncomputable def traceCard {X : Type*} (F : Set (X → ℝ)) (m : ℕ) (z : Fin m → X) : ℕ∞ :=
  (Nat.card {θ : Fin m → ℝ // ∃ f ∈ F, ∀ i, θ i = f (z i)} : ℕ∞)

noncomputable def shatterCoeff {X : Type*} (F : Set (X → ℝ)) (m : ℕ) : ℕ∞ :=
  ⨆ z : Fin m → X, traceCard F m z

noncomputable def vcDim {X : Type*} (F : Set (X → ℝ)) : ℕ∞ :=
  sSup {n : ℕ∞ | ∃ m : ℕ, 0 < m ∧ n = (m : ℕ∞) ∧ shatterCoeff F m = ((2 ^ m : ℕ) : ℕ∞)}

def claim_1 : Prop :=
  ∀ (d : ℕ) (G : Set ((Fin d → ℝ) → ℝ)), (∀ g ∈ G, Measurable g) →
    vcDim (hPlusMAPE G) ≤ vcDim (hPlusMAE G)

end Audit.A3847s5
