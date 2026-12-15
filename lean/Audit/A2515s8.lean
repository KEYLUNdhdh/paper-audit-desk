import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2515s8

def claim_1 : Prop :=
  ∀ (H : ℂ → ℕ → ℂ) (HN : ℂ → ℂ → ℕ → ℕ → ℂ),
  ∀ (u x : ℂ), u ≠ 1 → ∀ (N n : ℕ),
    HN u x N n =
      ∑ m : Fin (n + 1),
        ∑ l : Fin N → Fin (n + 1),
          if (∑ i : Fin N, (l i).val) + m.val = n then
            ((Nat.factorial n : ℂ) /
              ((∏ i : Fin N, (Nat.factorial (l i).val : ℂ)) * (Nat.factorial m.val : ℂ))) *
              (∏ i : Fin N, H u (l i).val) *
              (x ^ m.val)
          else 0

end Audit.A2515s8
