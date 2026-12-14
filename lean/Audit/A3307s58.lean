import Mathlib

set_option autoImplicit false

namespace Audit.A3307s58

structure FolnerSequence where
  sets : Nat → Set Nat
  finite : ∀ N, (sets N).Finite
  nonempty : ∀ N, (sets N).Nonempty

structure SeminormFamily where
  seminorm : (Nat → ℂ) → FolnerSequence → ℝ

def EventuallyAgreesWithSubsequence (Ψ Φ : FolnerSequence) : Prop :=
  ∃ k : Nat → Nat,
    StrictMono k ∧ ∃ N₀, ∀ N ≥ N₀, Ψ.sets N = Φ.sets (k N)

def claim_1 : Prop :=
  ∀ (Φ Ψ : FolnerSequence) (S : SeminormFamily) (f : Nat → ℂ),
    EventuallyAgreesWithSubsequence Ψ Φ →
      S.seminorm f Ψ ≤ S.seminorm f Φ

end Audit.A3307s58
