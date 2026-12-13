import Mathlib

set_option autoImplicit false

namespace Audit.A3075s8

def evalQ {K : Type} [Field K] (q n : Nat) (f : Fin n → K) (x : K) : K :=
  ∑ i, f i * x ^ (q ^ i.val)

def claim_1 : Prop :=
  ∀ (q n : Nat) (K : Type) [Field K] [Fintype K],
    0 < n →
    (∃ p m : Nat, Nat.Prime p ∧ 0 < m ∧ q = p ^ m) →
    Fintype.card K = q ^ n →
    ∀ L1 L2 : Fin n → K, ∀ ρ : K ≃+* K,
      Function.Bijective (evalQ q n L1) →
      Function.Bijective (evalQ q n L2) →
      ((fun b : K => fun x : K => b * x) '' Set.univ =
        (fun a : K => fun x : K => evalQ q n L1 (ρ a * evalQ q n L2 x)) '' Set.univ) →
      ∃ r : Int, ∃ c d : K, c ≠ 0 ∧ d ≠ 0 ∧
        (∀ i : Fin n, L1 i = if i.val = (r % (n : Int)).toNat then c else 0) ∧
        (∀ i : Fin n, L2 i = if i.val = (((n : Int) - r) % (n : Int)).toNat then d else 0)

end Audit.A3075s8
