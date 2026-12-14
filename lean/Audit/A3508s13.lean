import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3508s13

def isPermutationMatrix (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n),
    ∀ i j, M i j = if σ i = j then (1 : ZMod 2) else 0

def permSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) (ZMod 2)) :=
  {M | isPermutationMatrix n M}

def transvection (n : ℕ) (u : Fin n → ZMod 2) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => u i * u j

def hammingWeight (n : ℕ) (u : Fin n → ZMod 2) : ℕ :=
  Finset.card (Finset.filter (fun i => u i ≠ 0) Finset.univ)

def orthogonalSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) (ZMod 2)) :=
  {M | M * M.transpose = 1}

def generatorSet (n : ℕ) (u : Fin n → ZMod 2) :
    Set (Matrix (Fin n) (Fin n) (ZMod 2)) :=
  permSet n ∪ {transvection n u}

def generatedSet (n : ℕ) (u : Fin n → ZMod 2) :
    Set (Matrix (Fin n) (Fin n) (ZMod 2)) :=
  {M | ∃ l : List (Matrix (Fin n) (Fin n) (ZMod 2)),
    (∀ x ∈ l, x ∈ generatorSet n u) ∧ l.prod = M}

def claim_1 : Prop :=
  ∀ n : ℕ, n ≥ 4 →
    ∀ u : Fin n → ZMod 2, hammingWeight n u = 4 →
      orthogonalSet n = generatedSet n u

end Audit.A3508s13
