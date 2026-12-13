import Mathlib

set_option autoImplicit false

namespace Audit.A3075s1

def IsPrimePower (q : ℕ) : Prop :=
  ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ q = p ^ e

def claim_1 : Prop :=
  ∀ (q δ s n : ℕ), IsPrimePower q → 0 < δ → 0 < s → 0 < n →
  Nat.Coprime n s → δ < n →
  ∀ (L : Type) [Field L] [Fintype L], Nat.card L = q ^ (s * n) →
  ∀ (S T P : Subfield L), Nat.card S = q ^ s → Nat.card T = q ^ n → Nat.card P = q →
  ∀ U : Submodule S L, Module.finrank S U = δ →
  Module.finrank P (Submodule.span P (((U : Set L) ∩ (T : Set L)) : Set L)) ≤ δ

end Audit.A3075s1
