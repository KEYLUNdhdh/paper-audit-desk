import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s8

noncomputable def rho (q n : ℕ) (x : ℕ) : ℕ :=
  sInf ((fun i => (x * q ^ i) % (q ^ n - 1)) '' Set.Icc 0 (n - 1))

noncomputable def invN (q n k : ℕ) (xs : Finset ℕ) : Finset ℕ :=
  (((xs ×ˢ xs).filter (fun p => p.1 ≠ p.2)).image
    (fun p => ((p.1 : ZMod (q ^ n - 1)) - (p.2 : ZMod (q ^ n - 1))).val)).image (rho q n)

def claim_1 : Prop :=
  ∀ (q n k : ℕ), Nat.Prime q → 1 ≤ n →
    ∀ (xs ys : Finset ℕ),
      xs.card = q ^ k - 1 → (∀ x ∈ xs, x < q ^ n - 1) →
      ys.card = q ^ k - 1 → (∀ y ∈ ys, y < q ^ n - 1) →
      (∃ (i t : ℕ), i ≤ n - 1 ∧
        ys = xs.image (fun x => (x * q ^ i + t) % (q ^ n - 1))) →
      invN q n k xs = invN q n k ys

end Audit.A2706s8
