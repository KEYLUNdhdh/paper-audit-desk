import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2693s2

def condA {n : ℕ} (x y : Fin n → ZMod 4) : Prop := ∃ i, y i - x i = 2
def condB {n : ℕ} (x y : Fin n → ZMod 4) : Prop := ∃ i j, i ≠ j ∧ x i ≠ y i ∧ x j ≠ y j
def cliqueG {n : ℕ} (S : Finset (Fin n → ZMod 4)) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → condA x y
def cliqueStar {n : ℕ} (S : Finset (Fin n → ZMod 4)) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → condA x y ∧ condB x y
def cliqueStarSet {n : ℕ} (S : Set (Fin n → ZMod 4)) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → condA x y ∧ condB x y
def vec3s (a b c : Fin 5) : Fin 3 → Fin 5 := ![a, b, c]
def tSet : Finset (Fin 3 → Fin 5) := {vec3s 0 0 0, vec3s 3 0 2, vec3s 2 3 0, vec3s 0 2 3, vec3s 3 1 4, vec3s 4 3 1, vec3s 1 4 3, vec3s 3 3 3}
def getSet {k : ℕ} (S0 S0p S1 S2 S3 : Finset (Fin k → ZMod 4)) (s : Fin 5) : Finset (Fin k → ZMod 4) := if s = 0 then S0 else if s = 1 then S0p else if s = 2 then S1 else if s = 3 then S2 else S3
def glue {k : ℕ} (w : Fin 3 → Fin k → ZMod 4) : Fin (3 * k) → ZMod 4 := fun t => w (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
def blockSet {k : ℕ} (S0 S0p S1 S2 S3 : Finset (Fin k → ZMod 4)) : Set (Fin (3 * k) → ZMod 4) := {v | ∃ m ∈ tSet, ∃ w : Fin 3 → Fin k → ZMod 4, (∀ i, w i ∈ getSet S0 S0p S1 S2 S3 (m i)) ∧ v = glue w}
def claim_1 : Prop :=
  ∀ (k a b c d : ℕ) (S0 S0p S1 S2 S3 : Finset (Fin k → ZMod 4)),
    S0.card = a → S0p.card = a → S1.card = b → S2.card = c → S3.card = d →
    a + c = 2 ^ k → b + d = 2 ^ k →
    (cliqueStar S0 ∧ cliqueStar S0p ∧ cliqueStar S1 ∧ cliqueStar S2 ∧ cliqueStar S3) →
    (Disjoint S0 S0p ∧ Disjoint S0 S1 ∧ Disjoint S0 S2 ∧ Disjoint S0 S3 ∧ Disjoint S0p S1 ∧ Disjoint S0p S2 ∧ Disjoint S0p S3 ∧ Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3) →
    (cliqueG (S0 ∪ S2) ∧ cliqueG (S0p ∪ S2) ∧ cliqueG (S1 ∪ S3)) →
    (blockSet S0 S0p S1 S2 S3).ncard = a ^ 3 + 3 * a * b * c + 3 * a * c * d + c ^ 3 ∧
    a ^ 3 + 3 * a * b * c + 3 * a * c * d + c ^ 3 = 2 ^ (3 * k) ∧
    cliqueStarSet (blockSet S0 S0p S1 S2 S3)

end Audit.A2693s2
