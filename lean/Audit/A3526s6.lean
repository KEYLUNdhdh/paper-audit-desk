import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s6

def groundSet (n : ℕ) : Finset ℕ := Finset.Icc 1 n

def precedes (G F : Finset ℕ) : Prop :=
  G ≠ F ∧ List.Forall₂ (· ≤ ·) (G.sort (· ≤ ·)) (F.sort (· ≤ ·))

def isInitial (ff : Finset (Finset ℕ)) : Prop :=
  ∀ G F : Finset ℕ, F ∈ ff → precedes G F → G ∈ ff

def matchingNumberLe (ff : Finset (Finset ℕ)) (s : ℕ) : Prop :=
  ∀ M : Finset (Finset ℕ), M ⊆ ff →
    (∀ F ∈ M, ∀ G ∈ M, F ≠ G → Disjoint F G) → M.card ≤ s

def shadowOfEmptyFamily (ff : Finset (Finset ℕ)) (n k s : ℕ) : Finset (Finset ℕ) :=
  ((groundSet n).powersetCard (k - 1)).filter
    (fun H => ∃ F ∈ ff, Disjoint F (groundSet (s + 1)) ∧ H ⊂ F \ ∅)

def claim_1 : Prop :=
  ∀ (n k s : ℕ) (ff : Finset (Finset ℕ)),
    0 < n → 0 < k → 0 < s → k * (s + 1) ≤ n →
    ff ⊆ (groundSet n).powersetCard k →
    isInitial ff → matchingNumberLe ff s →
    matchingNumberLe (shadowOfEmptyFamily ff n k s) s

end Audit.A3526s6
