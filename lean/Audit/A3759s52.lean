import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s52

def IsPrimePower (q : Nat) : Prop :=
  ∃ p : Nat, p.Prime ∧ ∃ e : Nat, q = p ^ e

def claim_1 : Prop :=
  ∀ (n k r : Nat) (q : Nat) (d : Nat) (t : Nat),
    IsPrimePower q →
    0 < n ∧ 0 < k ∧ 0 < r ∧ 0 < t ∧ 2 ≤ d →
    r + 1 ∣ n →
    n - k = (k + r - 1) / r + d - 2 →
    ∀ (P : Fin t → Finset (Fin k)) (S : Finset (Fin k))
      (dependent : Prop) (noCore : Prop),
      (∀ i : Fin t, (P i).card = r + 1) →
      (∀ i : Fin t, (P i) ⊆ S → True) →
      dependent →
      noCore →
      let b : Nat := Finset.univ.filter (fun i : Fin t => (P i) ⊆ S) |>.card
      (S.card - b ≤ k - 1 ∧ b * r ≤ k - 1 ∧
        S.card ≤ k + ((k - 1) / r) - 1 ∧
        (k - 1) / r = (k + r - 1) / r - 1)

end Audit.A3759s52
