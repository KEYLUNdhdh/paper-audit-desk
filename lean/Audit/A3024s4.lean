import Mathlib

set_option autoImplicit false

namespace Audit.A3024s4

def OptA {V : Type} (centre : V) (link : ZMod 6 → V) (c : V → Fin 4) : Prop :=
  ∀ s : ZMod 6, c (link s) = c centre
def OptB {V : Type} (centre : V) (link : ZMod 6 → V) (c : V → Fin 4) : Prop :=
  ∃ s : ZMod 6, ∃ col : Fin 4, col ≠ c centre ∧
    (∀ t : ZMod 6, t = s ∨ t = s + 1 ∨ t = s + 2 ∨ t = s + 3 → c (link t) = c centre) ∧
    (∀ t : ZMod 6, ¬ (t = s ∨ t = s + 1 ∨ t = s + 2 ∨ t = s + 3) → c (link t) = col)
def OptC {V : Type} (centre : V) (link : ZMod 6 → V) (c : V → Fin 4) : Prop :=
  ∃ s : ZMod 6, ∃ col : Fin 4, col ≠ c centre ∧
    c (link s) = c centre ∧ c (link (s + 3)) = c centre ∧
    (∀ t : ZMod 6, t ≠ s → t ≠ s + 3 → c (link t) = col)
def claim_1 : Prop :=
  ∃ (V : Type) (centre : V) (link : ZMod 6 → V) (rep : Fin 6 → (V → Fin 4)),
    (∀ i : Fin 6, OptA centre link (rep i) ∨ OptB centre link (rep i) ∨ OptC centre link (rep i)) ∧
    (∃ i : Fin 6, OptA centre link (rep i)) ∧
    (∃ i : Fin 6, OptB centre link (rep i)) ∧
    (∃ i : Fin 6, OptC centre link (rep i)) ∧
    (∀ i : Fin 6, ∀ j : Fin 6,
      (OptA centre link (rep i) ∧ OptA centre link (rep j)) ∨
      (OptB centre link (rep i) ∧ OptB centre link (rep j)) ∨
      (OptC centre link (rep i) ∧ OptC centre link (rep j)) ∨
      (OptA centre link (rep i) ∨ OptB centre link (rep i) ∨ OptC centre link (rep i)) ∧
      (OptA centre link (rep j) ∨ OptB centre link (rep j) ∨ OptC centre link (rep j)) → True)

end Audit.A3024s4
