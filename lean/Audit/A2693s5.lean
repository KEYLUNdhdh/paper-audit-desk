import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2693s5

def condA {n : ℕ} (x y : Fin n → ZMod 4) : Prop := ∃ i, y i - x i = 2
def condB {n : ℕ} (x y : Fin n → ZMod 4) : Prop := ∃ i j, i ≠ j ∧ x i ≠ y i ∧ x j ≠ y j
def cliqueG {n : ℕ} (S : Finset (Fin n → ZMod 4)) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → condA x y
def vec3z (a b c : ZMod 4) : Fin 3 → ZMod 4 := ![a, b, c]
def tT3 : Finset (Fin 3 → ZMod 4) := {vec3z 0 0 0, vec3z 2 0 1, vec3z 1 2 0, vec3z 0 1 2, vec3z 2 0 3, vec3z 3 2 0, vec3z 0 3 2, vec3z 2 2 2}
def claim_1 : Prop :=
  tT3.card = 8 ∧ cliqueG tT3 ∧
  ∀ x ∈ tT3, ∀ y ∈ tT3, x ≠ y →
    ((condA x y ∧ condB x y) ↔ ¬ (
      ((x = vec3z 2 0 1 ∧ y = vec3z 2 0 3) ∨ (x = vec3z 2 0 3 ∧ y = vec3z 2 0 1)) ∨
      ((x = vec3z 1 2 0 ∧ y = vec3z 3 2 0) ∨ (x = vec3z 3 2 0 ∧ y = vec3z 1 2 0)) ∨
      ((x = vec3z 0 1 2 ∧ y = vec3z 0 3 2) ∨ (x = vec3z 0 3 2 ∧ y = vec3z 0 1 2))))

end Audit.A2693s5
