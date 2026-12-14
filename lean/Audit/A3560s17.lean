import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s17

def claim_1 : Prop :=
  ∀ (s : ℕ) (hs : 0 < s) (V : Type*) [Fintype V]
    (n : Fin s → ℕ)
    (hn : ∀ i, 0 < n i)
    (g : Fin s → (V → ℤ))
    (hg : ∀ i, ∑ v, g i v = 0)
    (a : Fin s → ℤ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ (n i : ℤ) - 1),
  ∃ (D : V → ℤ),
    D = fun v => ∑ i : Fin s, a i * g ⟨s.pred, Nat.pred_lt (Nat.pos_iff_ne_zero.mp hs)⟩ v

end Audit.A3560s17
