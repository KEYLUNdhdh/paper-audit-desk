import Mathlib

set_option autoImplicit false

namespace Audit.A3075s2

def IsPrimePower (q : ℕ) : Prop :=
  ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ q = p ^ e

def IsQSPoly {L : Type} [Field L] (q s n : ℕ) (f : L → L) : Prop :=
  ∃ a : ℕ → L, ∀ x : L, f x = ∑ i ∈ Finset.range (s * n), a i * x ^ ((q ^ s) ^ i)

def TildeSet {L : Type} [Field L] (q n : ℕ) (T : Subfield L) (Mset : Set (L → L)) : Set (L → L) :=
  Mset ∩ {f | ∃ a : ℕ → T, ∀ x : L, f x = ∑ i ∈ Finset.range n, (a i : L) * x ^ (q ^ i)}

def IsMRDTilde {L : Type} [Field L] (q n k : ℕ) (P T : Subfield L) (C : Set (L → L)) : Prop :=
  (∀ a : P, ∀ f ∈ C, ∀ g ∈ C, (fun x => (a : L) * f x + g x) ∈ C) ∧
  Nat.card C = q ^ (n * k) ∧
  (∀ f ∈ C, f ≠ 0 → Nat.card {x : T // f (x : L) = 0} ≤ q ^ (k - 1)) ∧
  (∀ f ∈ C, ∃ a : ℕ → T, ∀ x : L, f x = ∑ i ∈ Finset.range n, (a i : L) * x ^ (q ^ i))

def claim_1 : Prop :=
  ∀ (q s n : ℕ), IsPrimePower q → 0 < s → 0 < n → Nat.Coprime n s →
  ∀ (L : Type) [Field L] [Fintype L], Nat.card L = q ^ (s * n) →
  ∀ (S T P : Subfield L), Nat.card S = q ^ s → Nat.card T = q ^ n → Nat.card P = q →
  ∀ (Msub : Submodule S (L → L)) (k : ℕ), k < n →
  Module.finrank S Msub = k →
  (∀ f ∈ (Msub : Set (L → L)), IsQSPoly q s n f) →
  (∀ f ∈ (Msub : Set (L → L)), f ≠ 0 → Nat.card {x : L // f x = 0} ≤ (q ^ s) ^ (k - 1)) →
  (IsMRDTilde q n k P T (TildeSet q n T (Msub : Set (L → L))) ↔
    Nat.card (TildeSet q n T (Msub : Set (L → L))) = q ^ (n * k))

end Audit.A3075s2
