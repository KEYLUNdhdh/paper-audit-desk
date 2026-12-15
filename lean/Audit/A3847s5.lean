import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3847s5

noncomputable def mapeLoss (p y : ℝ) : EReal :=
  if y = 0 then (if p - y = 0 then 1 else ⊤) else ((|p - y| / |y| : ℝ) : EReal)

noncomputable def maeLoss (p y : ℝ) : EReal :=
  ((|p - y| : ℝ) : EReal)

noncomputable def Hplus {d : ℕ} (G : Set ((Fin d → ℝ) → ℝ)) (l : ℝ → ℝ → EReal) :
    Set (((Fin d → ℝ) × ℝ × ℝ) → Bool) :=
  {h | ∃ g ∈ G, ∀ x y t, h (x, y, t) = decide ((t : EReal) ≤ l (g x) y)}

noncomputable def realizedCard {Z : Type*} (F : Set (Z → Bool)) (s : Finset Z) : ℕ :=
  Nat.card {pat : s → Bool // ∃ h ∈ F, ∀ z : s, h z.1 = pat z}

noncomputable def shatterCoeff {Z : Type*} (F : Set (Z → Bool)) (n : ℕ) : ℕ :=
  sSup {k | ∃ s : Finset Z, s.card = n ∧ k = realizedCard F s}

noncomputable def vcDim {Z : Type*} (F : Set (Z → Bool)) : WithTop ℕ :=
  sSup ((fun n : ℕ => (n : WithTop ℕ)) '' {n | 0 < n ∧ shatterCoeff F n = 2 ^ n})

def claim_1 : Prop :=
  ∀ (d : ℕ) (G : Set ((Fin d → ℝ) → ℝ)),
    (∀ g ∈ G, Measurable g) →
    vcDim (Hplus G mapeLoss) ≤ vcDim (Hplus G maeLoss)

end Audit.A3847s5
