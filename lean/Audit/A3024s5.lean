import Mathlib

set_option autoImplicit false

namespace Audit.A3024s5

open scoped EuclideanGeometry
abbrev Pt := EuclideanSpace ℝ (Fin 2)
def ProperG {V : Type} (adj : V → V → Prop) (c : V → Fin 4) : Prop :=
  ∀ i j : V, adj i j → c i ≠ c j
def MonoIn {V : Type} (s : Finset V) (c : V → Fin 4) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, ∃ d ∈ s, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ c a = c b ∧ c b = c d
def OptC {V : Type} (centre : V) (link : ZMod 6 → V) (c : V → Fin 4) : Prop :=
  ∃ s : ZMod 6, ∃ col : Fin 4, col ≠ c centre ∧
    c (link s) = c centre ∧ c (link (s + 3)) = c centre ∧
    (∀ t : ZMod 6, t ≠ s → t ≠ s + 3 → c (link t) = col)
def claim_1 : Prop :=
  ∃ (p : Fin 61 → Pt) (copies : Fin 26 → Finset (Fin 61))
    (centre : Fin 2 → Fin 61) (link : Fin 2 → ZMod 6 → Fin 61),
    Function.Injective p ∧
    (∀ k : Fin 26, (copies k).card = 7) ∧
    (∃ θ : ℝ, θ = 2 * Real.arcsin (1 / 4) ∧
      ∀ s : ZMod 6, dist (p (link 0 s)) (p (link 1 s)) = 1) ∧
    (∀ c : Fin 61 → Fin 4,
      ProperG (fun i j => dist (p i) (p j) = 1) c →
      (∀ k : Fin 26, ¬ MonoIn (copies k) c) →
      (∀ q : Fin 2, OptC (centre q) (link q) c) ∧
      (∀ q : Fin 2, ∀ s : ZMod 6, c (link q s) = c (link q (s + 3))) ∧
      ((∀ s : ZMod 6, c (link 0 s) = c (link 0 (s + 3))) ∧
       (∀ s : ZMod 6, c (link 1 s) = c (link 1 (s + 3)))))

end Audit.A3024s5
