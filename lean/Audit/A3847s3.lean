import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3847s3

noncomputable def mapeLoss (p y : ℝ) : ℝ := |p - y| / |y|

noncomputable def maeLoss (p y : ℝ) : ℝ := |p - y|

def lossClass {d : ℕ} (G : Set ((Fin d → ℝ) → ℝ)) (l : ℝ → ℝ → ℝ) :
    Set (((Fin d → ℝ) × ℝ) → ℝ) :=
  {h | ∃ g ∈ G, ∀ z, h z = l (g z.1) z.2}

def coverExists {β : Type*} (F : Set (β → ℝ))
    (κ : (β → ℝ) → (β → ℝ) → ℝ) (ε : ℝ) (n : ℕ) : Prop :=
  ∃ elems : Fin n → (β → ℝ),
    (∀ i, elems i ∈ F) ∧ ∀ f ∈ F, ∃ i, κ f (elems i) < ε

noncomputable def coverNum {β : Type*} (F : Set (β → ℝ))
    (κ : (β → ℝ) → (β → ℝ) → ℝ) (ε : ℝ) : WithTop ℕ :=
  ⨅ n : ℕ, ⨅ _ : coverExists F κ ε n, (n : WithTop ℕ)

noncomputable def supDissim {β : Type*} (f g : β → ℝ) : ℝ :=
  ⨆ z, |f z - g z|

noncomputable def supDissimYL (d : ℕ) (Y_L : ℝ)
    (f g : ((Fin d → ℝ) × ℝ) → ℝ) : ℝ :=
  ⨆ x : Fin d → ℝ,
    ⨆ y : {y : ℝ // y ≤ -Y_L ∨ Y_L ≤ y},
      |f (x, y.1) - g (x, y.1)|

def classBounded {d : ℕ} (G : Set ((Fin d → ℝ) → ℝ)) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ g ∈ G, ∀ x, |g x| ≤ B

def claim_1 : Prop :=
  ∀ d : ℕ,
    ∀ G : Set ((Fin d → ℝ) → ℝ),
      (∀ g ∈ G, Measurable g) →
      classBounded G →
      ∀ Y_L : ℝ, 0 < Y_L →
        ∀ ε : ℝ, 0 < ε →
          coverNum (lossClass G mapeLoss) (supDissimYL d Y_L) ε
            ≤ coverNum (lossClass G maeLoss) supDissim (ε * Y_L)

end Audit.A3847s3
