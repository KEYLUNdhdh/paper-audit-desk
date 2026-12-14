import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2940s8

def flipSingleton (n : ℕ) (w : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if j = i then !w j else w j

def flipSet (n : ℕ) (w : Fin n → Bool) (B : Finset (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ B then !w i else w i

def sensitivityAt (n : ℕ) (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => f w ≠ f (flipSingleton n w i)).card

def sensitivity (n : ℕ) (f : (Fin n → Bool) → Bool) (k : ℕ) : Prop :=
  ∃ w : Fin n → Bool,
    sensitivityAt n f w = k ∧
      ∀ w' : Fin n → Bool, sensitivityAt n f w' ≤ k

def validBlocks (n : ℕ) (f : (Fin n → Bool) → Bool) (w : Fin n → Bool)
    (blocks : List (Finset (Fin n))) : Prop :=
  blocks.Pairwise (fun A B => Disjoint A B) ∧
    ∀ B ∈ blocks, f w ≠ f (flipSet n w B)

def blockSensitivity (n : ℕ) (f : (Fin n → Bool) → Bool) (k : ℕ) : Prop :=
  ∃ w : Fin n → Bool,
    ∃ blocks : List (Finset (Fin n)),
      validBlocks n f w blocks ∧
      blocks.length = k ∧
      ∀ w' : Fin n → Bool,
        ∀ blocks' : List (Finset (Fin n)),
          validBlocks n f w' blocks' → blocks'.length ≤ k

def permissible (n s bs : ℕ) : Prop :=
  ∃ f : (Fin n → Bool) → Bool,
    sensitivity n f s ∧ blockSensitivity n f bs

def claim_1 : Prop :=
  ∀ n s bs : ℕ, n ≤ 12 →
    (permissible n s bs ↔
      ((4 ≤ n ∧ s = 2 ∧ bs = 3) ∨
       (5 ≤ n ∧ s = 3 ∧ bs = 4) ∨
       (6 ≤ n ∧ s = 4 ∧ bs = 5) ∨
       (7 ≤ n ∧ s = 3 ∧ bs = 5) ∨
       (7 ≤ n ∧ s = 5 ∧ bs = 6) ∨
       (8 ≤ n ∧ s = 4 ∧ bs = 6) ∨
       (8 ≤ n ∧ s = 6 ∧ bs = 7) ∨
       (9 ≤ n ∧ s = 3 ∧ bs = 6) ∨
       (9 ≤ n ∧ s = 5 ∧ bs = 7) ∨
       (9 ≤ n ∧ s = 7 ∧ bs = 8) ∨
       (10 ≤ n ∧ s = 4 ∧ bs = 7) ∨
       (10 ≤ n ∧ s = 6 ∧ bs = 8) ∨
       (10 ≤ n ∧ s = 8 ∧ bs = 9) ∨
       (11 ≤ n ∧ s = 5 ∧ bs = 8) ∨
       (11 ≤ n ∧ s = 7 ∧ bs = 9) ∨
       (11 ≤ n ∧ s = 9 ∧ bs = 10) ∨
       (n = 12 ∧ s = 4 ∧ bs = 8) ∨
       (n = 12 ∧ s = 6 ∧ bs = 9) ∨
       (n = 12 ∧ s = 8 ∧ bs = 10) ∨
       (n = 12 ∧ s = 10 ∧ bs = 11)))

end Audit.A2940s8
