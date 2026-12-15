import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3749s5

def sumSet {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G) : Finset G :=
  (A ×ˢ B).image (fun p => p.1 + p.2)

def addComb {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (n : ℕ) (s : Fin n → Bool) : Finset G :=
  (Fintype.piFinset (fun _ => A)).image (fun f => ∑ i, if s i then f i else -f i)

def claim_1 : Prop :=
  ∀ n : ℕ, ∃ C : ℕ, ∀ (G : Type*) [AddCommGroup G] [DecidableEq G] (A B : Finset G) (K : ℕ) (s : Fin n → Bool),
    A.Nonempty → B.Nonempty → (sumSet A B).card ≤ K * min A.card B.card →
    (addComb A n s).card ≤ C * K ^ C * A.card

end Audit.A3749s5
