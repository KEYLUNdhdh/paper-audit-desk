import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s7

def invS (q n : ℕ) (s : Finset (ZMod (q ^ n - 1))) : Finset (ZMod (q ^ n - 1)) :=
  (s ×ˢ s).filter (fun p => p.1 ≠ p.2) |>.image (fun p => p.1 - p.2)

def claim_1 : Prop :=
  ∀ (q n k : ℕ) (hq : q.Prime) (hn : 1 ≤ n)
    (X Y : Finset (ZMod (q ^ n - 1))) (hX : X.card = q ^ k - 1) (hY : Y.card = q ^ k - 1),
    (∃ i : ℕ, i ≤ q ^ n - 2 ∧
      Y = X.image (fun x => x + (i : ZMod (q ^ n - 1)))) →
    invS q n X = invS q n Y

end Audit.A2706s7
