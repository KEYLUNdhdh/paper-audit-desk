import Mathlib

set_option autoImplicit false

namespace Audit.A2515s8

def claim_1 : Prop :=
  ∀ (N n : ℕ) (u x : ℂ), u ≠ 1 →
  ∀ (H : ℕ → ℂ → ℂ) (HN : ℕ → ℕ → ℂ → ℂ → ℂ),
    HN N n x u =
      ∑ ℓ : Fin N → Fin (n + 1),
        ∑ m : Fin (n + 1),
          if (∑ i, (ℓ i).val) + m.val = n then
            (((Nat.factorial n : ℕ) : ℂ) /
              ((∏ i, ((Nat.factorial (ℓ i).val : ℕ) : ℂ)) *
                ((Nat.factorial m.val : ℕ) : ℂ))) *
              (∏ i, H (ℓ i).val u) * x ^ m.val
          else 0

end Audit.A2515s8
