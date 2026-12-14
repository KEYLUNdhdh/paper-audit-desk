import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s16

def cDiffLe {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (c : K) (t : Nat) : Prop :=
  ∀ a b : K, (Finset.univ.filter fun x : K => F (x + a) - c * F x = b).card ≤ t

def IsPcN {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (c : K) : Prop :=
  cDiffLe F c 1

def IsAPcN {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (c : K) : Prop :=
  cDiffLe F c 2

def claim_1 : Prop :=
  ∀ (p m n : Nat) (K : Type) [Field K] [Fintype K] [DecidableEq K] (B : Subfield K) [Fintype B] [DecidableEq B],
    Nat.Prime p → 0 < m → 0 < n → CharP K p →
    Fintype.card K = p ^ (m * n) → Fintype.card B = p ^ m →
    ∀ (u c : K) (d : Nat) (φ g : Polynomial K),
      u ∈ B → u ≠ 0 → c ∈ B → c ≠ 1 → 0 < d → d ∣ (Fintype.card B - 1) →
      (∀ x y : K, Polynomial.eval (x + y) φ = Polynomial.eval x φ + Polynomial.eval y φ) →
      (∀ a x : K, a ∈ B → Polynomial.eval (a * x) φ = a * Polynomial.eval x φ) →
      let J : Set K := {y : K | ∃ x : K, y = x ^ (Fintype.card B) - x}
      let F : K → K := fun x : K => u * Polynomial.eval x φ + (Polynomial.eval (x ^ (Fintype.card B) - x) g) ^ ((Fintype.card K - 1) / d)
      (((IsPcN F c) ↔ ((∀ x : K, x ∈ B → Polynomial.eval x φ = 0 → x = 0) ∧ Set.BijOn (fun x : K => Polynomial.eval x φ) J J)) ∧
      ((∃ m0 : Nat, Fintype.card B = 2 ^ m0) →
        (∀ y : K, y ∈ B → (Finset.univ.filter fun x : B => Polynomial.eval (x : K) φ = y).card = 2) →
        Set.BijOn (fun x : K => Polynomial.eval x φ) J J →
        IsAPcN F c))

end Audit.A3475s16
