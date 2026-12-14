import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s24

def Indep {α : Type} (Adj : α → α → Prop) (I : Finset α) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ¬ Adj a b

def adjTwoDoubleCover : (Fin 2 × Fin 3 × Bool) → (Fin 2 × Fin 3 × Bool) → Prop :=
  fun x y => x.1 = y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 ≠ y.2.2

def adjThreeK22 : (Fin 3 × Fin 2 × Bool) → (Fin 3 × Fin 2 × Bool) → Prop :=
  fun x y => x.1 = y.1 ∧ x.2.2 ≠ y.2.2

def claim_1 : Prop :=
  ∃ I J : Finset (Fin 2 × Fin 3 × Bool),
    I ≠ J ∧
    Indep adjTwoDoubleCover I ∧
    Indep adjTwoDoubleCover J ∧
    (I.filter (fun x => x.2.2 = false)).card = 3 ∧
    (I.filter (fun x => x.2.2 = true)).card = 3 ∧
    (J.filter (fun x => x.2.2 = false)).card = 3 ∧
    (J.filter (fun x => x.2.2 = true)).card = 3 ∧
    ¬ ∃ K : Finset (Fin 3 × Fin 2 × Bool),
      Indep adjThreeK22 K ∧
      (K.filter (fun x => x.2.2 = false)).card = 3 ∧
      (K.filter (fun x => x.2.2 = true)).card = 3

end Audit.A3613s24
