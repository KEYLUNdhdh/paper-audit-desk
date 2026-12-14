import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s10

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
  ∀ (m : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F],
    1 < m → Fintype.card F = 2 ^ m →
    (∃ C : Submodule F (Fin (2 ^ m + 2) → F),
      hasParams C 3 (2 ^ m) ∧ isMDS C 3 ∧ isEuclidLCD C) ∧
    (∃ C : Submodule F (Fin (2 ^ m + 2) → F),
      hasParams C (2 ^ m - 1) 4 ∧ isMDS C (2 ^ m - 1) ∧ isEuclidLCD C)

end Audit.A3454s10
