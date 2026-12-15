import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s2

noncomputable def M {F : Type*} [Field F] [Fintype F] (k : ℕ) (b : F) (D : Set F) : ℕ :=
  Set.ncard {f : Fin k → F | (∀ i, f i ∈ D) ∧ Function.Injective f ∧ (∑ i : Fin k, f i) = b}

noncomputable def claim_1 : Prop :=
  ∀ {F : Type*} [Field F] [Fintype F] (k : ℕ) (b : F) (D : Set F),
    (D = Set.univ ∨ D = {x : F | x ≠ 0}) →
    1 ≤ k →
    (k : ℕ) ≤ Set.ncard D →
    b ≠ 0 →
    M k b D = M k 1 D

end Audit.A3348s2
