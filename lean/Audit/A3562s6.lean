import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s6

def iterSumAux {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : ℕ → Finset G
  | 0 => A
  | n + 1 => ((iterSumAux A n).product A).image (fun p => p.1 + p.2)
def kSumSet {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (k : ℕ) : Finset G :=
  iterSumAux A (k - 1)
def claim_1 : Prop :=
  ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (C : ℕ),
    1 ≤ C →
    Finset.image (fun x : G => -x) A = A →
    (kSumSet A 4).card ≤ C * A.card →
    ∀ k : ℕ, 4 ≤ k →
    (kSumSet A k).card ≤ Nat.choose (C + k - 3) (k - 2) * C * A.card

end Audit.A3562s6
