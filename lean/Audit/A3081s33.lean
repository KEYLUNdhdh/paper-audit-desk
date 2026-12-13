import Mathlib

set_option autoImplicit false

namespace Audit.A3081s33

def AdjFin {α : Type*} [DecidableEq α] (A B : Finset α) : Prop :=
  ((A \ B) ∪ (B \ A)).card = 2

def AdjPairs {α : Type*} [DecidableEq α] : List (Finset α) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => AdjFin a b ∧ AdjPairs (b :: rest)

def ReachFin {α : Type*} [DecidableEq α] (A B : Finset α) : Prop :=
  A = B ∨ ∃ rest : List (Finset α), AdjPairs (A :: (rest ++ [B]))

def HamFin {α : Type*} [DecidableEq α] (V : Finset (Finset α)) : Prop :=
  V.card ≤ 1 ∨ ∃ (a : Finset α) (rest : List (Finset α)),
    (a :: rest).Nodup ∧
    (∀ x : Finset α, x ∈ a :: rest → x ∈ V) ∧
    (a :: rest).length = V.card ∧
    AdjPairs ((a :: rest) ++ [a])

def claim_1 : Prop :=
  ∀ (α : Type*) [DecidableEq α] (M : Finset α) (s : ℕ), s ≤ M.card →
    (∀ A ∈ M.powersetCard s, ∀ B ∈ M.powersetCard s, ReachFin A B) ∧
    HamFin (M.powersetCard s)

end Audit.A3081s33
