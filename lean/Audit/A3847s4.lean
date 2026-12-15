import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3847s4

noncomputable def lossMAPE (p y : ℝ) : ℝ := |p - y| / |y|

noncomputable def lossMAE (p y : ℝ) : ℝ := |p - y|

def Hset {d : ℕ} (G : Set ((Fin d → ℝ) → ℝ)) (l : ℝ → ℝ → ℝ) : Set (((Fin d → ℝ) × ℝ) → ℝ) :=
  {h | ∃ g ∈ G, ∀ z, h z = l (g z.1) z.2}

noncomputable def lpDist {d n : ℕ} (X : Fin n → (Fin d → ℝ)) (Y : Fin n → ℝ) (p : ℝ)
    (f₁ f₂ : ((Fin d → ℝ) × ℝ) → ℝ) : ℝ :=
  ((∑ i, |f₁ (X i, Y i) - f₂ (X i, Y i)| ^ p) / (n : ℝ)) ^ (1 / p)

def coverExists {α : Type*} (F : Set α) (κ : α → α → ℝ) (ε : ℝ) (m : ℕ) : Prop :=
  ∃ t : Fin m → α, (∀ j, t j ∈ F) ∧ ∀ f ∈ F, ∃ j, κ f (t j) < ε

noncomputable def coverNum {α : Type*} (F : Set α) (κ : α → α → ℝ) (ε : ℝ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ m : ℕ, coverExists F κ ε m ∧ k = (m : ℕ∞)}

def claim_1 : Prop :=
  ∀ (d n : ℕ), 0 < n → ∀ (G : Set ((Fin d → ℝ) → ℝ)) (X : Fin n → (Fin d → ℝ)) (Y : Fin n → ℝ),
    (∀ g ∈ G, Measurable g) →
    (∀ i, Y i ≠ 0) →
    ∀ ε : ℝ, 0 < ε →
    ∀ p : ℝ, 1 ≤ p →
      coverNum (Hset G lossMAPE) (lpDist X Y p) ε ≤
        coverNum (Hset G lossMAE) (lpDist X Y p) (ε * ⨅ i, |Y i|)

end Audit.A3847s4
