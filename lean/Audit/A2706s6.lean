import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s6

noncomputable def rho (q n : ℕ) (x : ℕ) : ℕ :=
  sInf ((fun i => (x * q ^ i) % (q ^ n - 1)) '' Set.Icc 0 (n - 1))

noncomputable def invF (q n : ℕ) (xs : Finset ℕ) : Finset ℕ :=
  xs.image (rho q n)

def claim_1 : Prop :=
  ∀ (q n k : ℕ), Nat.Prime q → 1 ≤ n →
    ∀ (xs ys : Finset ℕ),
      xs.card = q ^ k - 1 → (∀ x ∈ xs, x < q ^ n - 1) →
      ys.card = q ^ k - 1 → (∀ y ∈ ys, y < q ^ n - 1) →
      (∃ i : ℕ, i ≤ n - 1 ∧
        ys = xs.image (fun x => (x * q ^ i) % (q ^ n - 1))) →
      invF q n xs = invF q n ys

end Audit.A2706s6
