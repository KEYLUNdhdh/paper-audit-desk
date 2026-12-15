import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2693s7

def condA {n : ℕ} (x y : Fin n → ZMod 4) : Prop := ∃ i, y i - x i = 2
def condB {n : ℕ} (x y : Fin n → ZMod 4) : Prop := ∃ i j, i ≠ j ∧ x i ≠ y i ∧ x j ≠ y j
def cliqueG {n : ℕ} (S : Finset (Fin n → ZMod 4)) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → condA x y
def cliqueStar {n : ℕ} (S : Finset (Fin n → ZMod 4)) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → condA x y ∧ condB x y
def cliqueStarSet {n : ℕ} (S : Set (Fin n → ZMod 4)) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → condA x y ∧ condB x y
def vec4 (a b c d : ZMod 4) : Fin 4 → ZMod 4 := ![a, b, c, d]
def vec3s (a b c : Fin 5) : Fin 3 → Fin 5 := ![a, b, c]
def tSet : Finset (Fin 3 → Fin 5) := {vec3s 0 0 0, vec3s 3 0 2, vec3s 2 3 0, vec3s 0 2 3, vec3s 3 1 4, vec3s 4 3 1, vec3s 1 4 3, vec3s 3 3 3}
def getSet {k : ℕ} (S0 S0p S1 S2 S3 : Finset (Fin k → ZMod 4)) (s : Fin 5) : Finset (Fin k → ZMod 4) := if s = 0 then S0 else if s = 1 then S0p else if s = 2 then S1 else if s = 3 then S2 else S3
def glue {k : ℕ} (w : Fin 3 → Fin k → ZMod 4) : Fin (3 * k) → ZMod 4 := fun t => w (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
def blockSet {k : ℕ} (S0 S0p S1 S2 S3 : Finset (Fin k → ZMod 4)) : Set (Fin (3 * k) → ZMod 4) := {v | ∃ m ∈ tSet, ∃ w : Fin 3 → Fin k → ZMod 4, (∀ i, w i ∈ getSet S0 S0p S1 S2 S3 (m i)) ∧ v = glue w}
def tS0 : Finset (Fin 4 → ZMod 4) := {vec4 0 0 0 0, vec4 0 0 1 2, vec4 0 2 1 3, vec4 0 2 3 0, vec4 0 3 3 2, vec4 1 0 2 0, vec4 2 1 0 0, vec4 2 1 1 2, vec4 2 2 2 0, vec4 2 3 0 1, vec4 2 3 2 2, vec4 3 1 3 2}
def tS0p : Finset (Fin 4 → ZMod 4) := {vec4 0 3 0 3, vec4 1 0 1 1, vec4 1 1 1 3, vec4 1 1 3 0, vec4 1 3 2 3, vec4 1 3 3 1, vec4 2 2 1 1, vec4 3 0 0 1, vec4 3 0 2 2, vec4 3 1 0 3, vec4 3 2 2 3, vec4 3 2 3 1}
def tS2 : Finset (Fin 4 → ZMod 4) := {vec4 0 2 1 1, vec4 1 1 3 2, vec4 2 3 0 3, vec4 3 0 2 0}
def tS1 : Finset (Fin 4 → ZMod 4) := {vec4 1 0 0 0, vec4 1 0 1 2, vec4 1 2 1 3, vec4 1 2 3 0, vec4 1 3 3 2, vec4 2 0 2 0, vec4 3 1 0 0, vec4 3 1 1 2, vec4 3 2 2 0, vec4 3 3 0 1, vec4 3 3 2 2, vec4 0 1 3 2}
def tS3 : Finset (Fin 4 → ZMod 4) := {vec4 1 2 1 1, vec4 2 1 3 2, vec4 3 3 0 3, vec4 0 0 2 0}
def claim_1 : Prop :=
  tS0.card = 12 ∧ tS0p.card = 12 ∧ tS1.card = 12 ∧ tS2.card = 4 ∧ tS3.card = 4 ∧
  12 + 4 = 2 ^ 4 ∧ 12 + 4 = 2 ^ 4 ∧
  (cliqueStar tS0 ∧ cliqueStar tS0p ∧ cliqueStar tS1 ∧ cliqueStar tS2 ∧ cliqueStar tS3) ∧
  (Disjoint tS0 tS0p ∧ Disjoint tS0 tS1 ∧ Disjoint tS0 tS2 ∧ Disjoint tS0 tS3 ∧ Disjoint tS0p tS1 ∧ Disjoint tS0p tS2 ∧ Disjoint tS0p tS3 ∧ Disjoint tS1 tS2 ∧ Disjoint tS1 tS3 ∧ Disjoint tS2 tS3) ∧
  (cliqueG (tS0 ∪ tS2) ∧ cliqueG (tS0p ∪ tS2) ∧ cliqueG (tS1 ∪ tS3)) ∧
  (blockSet tS0 tS0p tS1 tS2 tS3).ncard = 12 ^ 3 + 3 * 12 * 12 * 4 + 3 * 12 * 4 * 4 + 4 ^ 3 ∧
  12 ^ 3 + 3 * 12 * 12 * 4 + 3 * 12 * 4 * 4 + 4 ^ 3 = 2 ^ (3 * 4) ∧
  cliqueStarSet (blockSet tS0 tS0p tS1 tS2 tS3)

end Audit.A2693s7
