import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s43

def isKGraph (n k : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, A.card = k ∧ ∀ x ∈ A, 1 ≤ x ∧ x ≤ n

def hasMatchNum (n k s : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  isKGraph n k F ∧
  ∀ (M : Finset (Finset ℕ)), M ⊆ F →
    (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) →
    M.card ≤ s

def kPrecedes (k : ℕ) (A B : Finset ℕ) : Prop :=
  A.card = k ∧ B.card = k ∧ A ≠ B ∧
  ∀ (i : ℕ), i < k →
    (A.sort (· ≤ ·)).getD i 0 ≤ (B.sort (· ≤ ·)).getD i 0

def isInitial (n k : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  isKGraph n k F ∧
  ∀ A B : Finset ℕ, kPrecedes k A B → B ∈ F → A ∈ F

def fEmpty (n k s : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.filter (fun A => ∀ x ∈ A, x ≥ s + 2)

def shadowOf (G : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  G.biUnion (fun A => A.powerset.filter (fun B => B.card = A.card - 1))

def claim_1 : Prop :=
  ∀ (k : ℕ), k ≥ 2 →
  ∃ (s₀ : ℕ), ∀ (s : ℕ), s ≥ s₀ →
  ∀ (eps : ℝ), eps > 0 →
  let c : ℝ := 1.666
  let n : ℕ := s + ⌊(c + eps) * (s : ℝ) * ((k : ℝ) - 1)⌋₊
  ∀ (F : Finset (Finset ℕ)),
    isInitial n k F →
    hasMatchNum n k s F →
    ∀ (q' : ℝ),
    q' > 0 →
    q' * ((shadowOf (fEmpty n k s F)).card : ℝ) = ((fEmpty n k s F).card : ℝ) →
    ∀ (lambda beta : ℝ),
    lambda > 0 → beta > 0 →
    ((shadowOf (fEmpty n k s F)).card : ℝ) = lambda * (Nat.choose (n - s - 1) (k - 1) : ℝ) →
    ((fEmpty n k s F).card : ℝ) = beta * (Nat.choose (n - s - 1) k : ℝ) →
    (lambda ≤ (s : ℝ) * (c - 1) / (q' * c) ∨
     beta ≤ (c - 1) * (k : ℝ) / (c ^ 2 * ((k : ℝ) - 1)) - eps) →
    ((F.card : ℝ) ≤ (Nat.choose n k : ℝ) - (Nat.choose (n - s) k : ℝ))

end Audit.A3526s43
