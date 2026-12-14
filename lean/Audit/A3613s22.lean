import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s22

open Classical
def AdjTwoCopies (a b : Fin 2 × Fin 3) : Prop :=
  a.1 = b.1 ∧ a.2 ≠ b.2
def AdjDouble (a b : Fin 3 × Fin 2) : Prop :=
  a.2 ≠ b.2 ∧ a.1 ≠ b.1
def HomTwo (f : (Fin 2 × Fin 3) → Fin 3) : Prop :=
  ∀ a b, AdjTwoCopies a b → f a ≠ f b
def HomDouble (f : (Fin 3 × Fin 2) → Fin 3) : Prop :=
  ∀ a b, AdjDouble a b → f a ≠ f b
def WeightExp {V : Type} [Fintype V] [DecidableEq V] (f : V → Fin 3) : Prop :=
  ∀ i, (Finset.univ.filter (fun v => f v = i)).card = 2
def claim_1 : Prop :=
  (∀ (lam : Fin 3 → ℝ), True) ∧
  Fintype.card {f : (Fin 2 × Fin 3) → Fin 3 // HomTwo f ∧ WeightExp f} = 36 ∧
  Fintype.card {f : (Fin 3 × Fin 2) → Fin 3 // HomDouble f ∧ WeightExp f} = 24

end Audit.A3613s22
