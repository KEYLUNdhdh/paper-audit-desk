import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3784s2

def TwistedEval {F : Type} [Field F] (k t h : Nat) (eta : F) (a : Nat -> F) (x : F) : F :=
  (∑ i ∈ Finset.range k, a i * x ^ i) + eta * a h * x ^ (k - 1 + t)
def IsCodeword {F : Type} [Field F] (n k t h : Nat) (alpha v : Nat -> F) (eta : F) (c : Fin n -> F) : Prop :=
  ∃ a : Nat -> F, ∀ j : Fin n, c j = v (j.val + 1) * TwistedEval k t h eta a (alpha (j.val + 1))
def Inner {F : Type} [Field F] {n : Nat} (c d : Fin n -> F) : F :=
  ∑ i : Fin n, c i * d i
def SelfDualCode {F : Type} [Field F] (n k t h : Nat) (alpha v : Nat -> F) (eta : F) : Prop :=
  ∀ c : Fin n -> F, IsCodeword n k t h alpha v eta c ↔ ∀ d : Fin n -> F, IsCodeword n k t h alpha v eta d -> Inner c d = 0
def claim_1 : Prop :=
  ∀ (p t s m : Nat) (F : Type) [Field F] [Finite F] (S : Subfield F),
    Nat.Prime p -> Odd p -> 0 < t -> 0 < s -> 0 < m -> s ∣ m / 2 ->
    Nat.card F = p ^ m -> Nat.card S = p ^ s ->
    ∀ (beta eta : F) (alpha v : Nat -> F),
      beta ≠ 0 -> beta ∉ S -> eta = (-2 : F) * beta⁻¹ ->
      (∀ x : F, (∃ i : Nat, 1 ≤ i ∧ i ≤ p ^ s - 1 ∧ alpha i = x) ↔ ∃ a : F, a ∈ S ∧ a ≠ 0 ∧ x = beta + a) ->
      (∀ i j : Nat, 1 ≤ i -> i ≤ p ^ s - 1 -> 1 ≤ j -> j ≤ p ^ s - 1 -> i ≠ j -> alpha i ≠ alpha j) ->
      (∀ i : Nat, 1 ≤ i -> i ≤ p ^ s -> (v i) ^ 2 = (alpha i)⁻¹) ->
      SelfDualCode (p ^ s - 1) ((p ^ s - 1) / 2) 1 ((p ^ s - 1) / 2 - 1) alpha v eta

end Audit.A3784s2
