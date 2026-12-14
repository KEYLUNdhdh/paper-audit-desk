import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s37

def claim_1 : Prop :=
  ∀ (k h : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (Γ : Fin h → Finset (Fin k)),
    ∃ (C : Fin h → (Fin k → F)),
      (∀ j : Fin h, Finset.univ.filter (fun i => C j i ≠ 0) = Γ j) ∧
      (∀ (I : Finset (Fin h)) (J : Finset (Fin k)),
        I.card = J.card →
        (∃ f : Fin h → Fin k, Function.Injective f ∧
          (∀ j ∈ I, f j ∈ J ∧ f j ∈ Γ j) ∧
          J ⊆ Finset.univ.image (fun j : (↑I : Type) => f j.val)) →
        LinearIndependent F (fun j : (↑I : Type) =>
          fun i : (↑J : Type) => C j.val i.val))

end Audit.A3759s37
