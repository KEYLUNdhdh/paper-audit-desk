import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2861s3

def FiniteColoring (r : ℕ) (C : Fin r → Set ℕ) : Prop := ⋃ i, C i = Set.univ

def claim_1 : Prop :=
  ∀ ℓ : ℕ,
    (∀ r : ℕ, ∀ C : Fin r → Set ℕ, FiniteColoring r C →
      ∃ i : Fin r, ∃ a d : ℕ, ∀ j : ℕ, j < ℓ → a + j * d ∈ C i) ↔
    (∃ W : Ultrafilter (ℕ × ℕ),
      ∀ j : ℕ, j < ℓ →
        Ultrafilter.map (fun p : ℕ × ℕ => p.1 + j * p.2) W =
          Ultrafilter.map (fun p : ℕ × ℕ => p.1) W)

end Audit.A2861s3
