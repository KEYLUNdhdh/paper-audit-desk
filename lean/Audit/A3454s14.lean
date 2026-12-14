import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s14

def wt {F : Type} [Field F] [DecidableEq F] {n : ℕ} (v : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

def hasParams {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (k d : ℕ) : Prop :=
  Module.finrank F C = k ∧
  (∀ v ∈ C, v ≠ 0 → d ≤ wt v) ∧
  (k = 0 ∨ ∃ v ∈ C, v ≠ 0 ∧ wt v = d)

def isMDS {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (k : ℕ) : Prop :=
  ∀ v ∈ C, v ≠ 0 → n + 1 ≤ wt v + k

def isEuclidLCD {F : Type} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Prop :=
  ∀ v ∈ C, (∀ c ∈ C, ∑ i, v i * c i = 0) → v = 0

def claim_1 : Prop :=
  ∀ (p q m₀ : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F],
    p.Prime → 0 < m₀ → q = p ^ m₀ → 3 < q → Fintype.card F = q →
    ∀ (k n : ℕ), k ≤ n →
      (n ≤ q + 1 ∨
        ((∃ m, 0 < m ∧ q = 2 ^ m) ∧ n = q + 2 ∧ (k = 3 ∨ k = q - 1))) →
      ∃ C : Submodule F (Fin n → F),
        hasParams C k (n + 1 - k) ∧ isMDS C k ∧ isEuclidLCD C

end Audit.A3454s14
