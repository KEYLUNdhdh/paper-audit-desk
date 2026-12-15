import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s22

def claim_1 : Prop :=
  ∀ (q n : ℕ) (hq : Nat.Prime q) (hn : 0 < n) (k : ℕ) (hk : k ≤ n)
    (X : Finset (ZMod (q^n - 1))) (hX : X.card = q^k - 1)
    (m : ℕ) (hm : m = q^k - 1),
    let shift : ZMod (q^n - 1) → ZMod (q^n - 1) := fun x => x + 1
    let Y : Finset (ZMod (q^n - 1)) := X.image shift
    let rho : ZMod (q^n - 1) → ℕ := fun x =>
      sInf {v : ℕ | ∃ i : Fin n, (x.val * q^i.val) % (q^n - 1) = v}
    let invN : Finset (ZMod (q^n - 1)) → Finset ℕ := fun Z =>
      (Z ×ˢ Z).image (fun p => if p.1 ≠ p.2 then rho (p.1 - p.2) else 0)
    invN X = invN Y

end Audit.A2706s22
