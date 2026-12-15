import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2693s6

def condA {n : ℕ} (x y : Fin n → ZMod 4) : Prop := ∃ i, y i - x i = 2
def condB {n : ℕ} (x y : Fin n → ZMod 4) : Prop := ∃ i j, i ≠ j ∧ x i ≠ y i ∧ x j ≠ y j
def cliqueG {n : ℕ} (S : Finset (Fin n → ZMod 4)) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → condA x y
def vec4 (a b c d : ZMod 4) : Fin 4 → ZMod 4 := ![a, b, c, d]
def tS0 : Finset (Fin 4 → ZMod 4) := {vec4 0 0 0 0, vec4 0 0 1 2, vec4 0 2 1 3, vec4 0 2 3 0, vec4 0 3 3 2, vec4 1 0 2 0, vec4 2 1 0 0, vec4 2 1 1 2, vec4 2 2 2 0, vec4 2 3 0 1, vec4 2 3 2 2, vec4 3 1 3 2}
def tS2 : Finset (Fin 4 → ZMod 4) := {vec4 0 2 1 1, vec4 1 1 3 2, vec4 2 3 0 3, vec4 3 0 2 0}
def tTilde : Finset (Fin 4 → ZMod 4) := tS0 ∪ tS2
def claim_1 : Prop :=
  tTilde.card = 2 ^ 4 ∧ cliqueG tTilde ∧
  ∀ x ∈ tTilde, ∀ y ∈ tTilde, x ≠ y →
    ((condA x y ∧ condB x y) ↔ ¬ (
      ((x = vec4 0 2 1 3 ∧ y = vec4 0 2 1 1) ∨ (x = vec4 0 2 1 1 ∧ y = vec4 0 2 1 3)) ∨
      ((x = vec4 3 1 3 2 ∧ y = vec4 1 1 3 2) ∨ (x = vec4 1 1 3 2 ∧ y = vec4 3 1 3 2)) ∨
      ((x = vec4 2 3 0 1 ∧ y = vec4 2 3 0 3) ∨ (x = vec4 2 3 0 3 ∧ y = vec4 2 3 0 1)) ∨
      ((x = vec4 1 0 2 0 ∧ y = vec4 3 0 2 0) ∨ (x = vec4 3 0 2 0 ∧ y = vec4 1 0 2 0))))

end Audit.A2693s6
