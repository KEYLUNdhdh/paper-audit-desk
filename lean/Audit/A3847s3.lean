import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3847s3

open MeasureTheory
noncomputable def hMape3 {d : ℕ} (G : Set ((Fin d → ℝ) → ℝ)) : Set (((Fin d → ℝ) × ℝ) → ℝ) :=
  {h | ∃ g ∈ G, ∀ z, h z = |g z.1 - z.2| / |z.2|}
noncomputable def hMae3 {d : ℕ} (G : Set ((Fin d → ℝ) → ℝ)) : Set (((Fin d → ℝ) × ℝ) → ℝ) :=
  {h | ∃ g ∈ G, ∀ z, h z = |g z.1 - z.2|}
noncomputable def supNormYL3 {d : ℕ} (YL : ℝ) : (((Fin d → ℝ) × ℝ) → ℝ) → (((Fin d → ℝ) × ℝ) → ℝ) → ℝ :=
  fun f₁ f₂ => ⨆ x, ⨆ y : {y : ℝ // YL ≤ |y|}, |f₁ (x, y.1) - f₂ (x, y.1)|
noncomputable def supNorm3 {d : ℕ} : (((Fin d → ℝ) × ℝ) → ℝ) → (((Fin d → ℝ) × ℝ) → ℝ) → ℝ :=
  fun f₁ f₂ => ⨆ x, ⨆ y, |f₁ (x, y) - f₂ (x, y)|
noncomputable def coverNumber3 {α : Type} (F : Set (α → ℝ)) (κ : (α → ℝ) → (α → ℝ) → ℝ) (ε : ℝ) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ p : ℕ, (p : ℕ∞) = n ∧ ∃ fs : Fin p → (α → ℝ), (∀ i, fs i ∈ F) ∧ ∀ f ∈ F, ∃ i, κ f (fs i) < ε}
noncomputable def claim_1 : Prop :=
  ∀ (d : ℕ) (G : Set ((Fin d → ℝ) → ℝ)),
    (∀ g ∈ G, Measurable g) →
    (∃ B : ℝ, ∀ g ∈ G, ∀ x, |g x| ≤ B) →
    ∀ YL : ℝ, 0 < YL →
    ∀ ε : ℝ, 0 < ε →
      coverNumber3 (hMape3 G) (supNormYL3 YL) ε ≤ coverNumber3 (hMae3 G) supNorm3 (ε * YL)

end Audit.A3847s3
