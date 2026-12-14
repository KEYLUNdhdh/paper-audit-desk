import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s2

def HasRepLe {F : Type} [Field F] {n k : ℕ} (v : Fin n → Fin k → F) (i : Fin n) (bound : ℕ) : Prop :=
  ∃ R : Finset (Fin n), R.card ≤ bound ∧ i ∉ R ∧ ∃ coeff : Fin n → F, v i = ∑ j ∈ R, coeff j • v j

def IsLinearCode (F : Type) [Field F] (n k d : ℕ) (v : Fin n → Fin k → F) : Prop :=
  Submodule.span F (Set.range v) = ⊤ ∧
    ∀ S : Finset (Fin n),
      Module.finrank F (Submodule.span F (v '' ↑S)) ≤ k - 1 →
      (S.card : ℤ) ≤ (n : ℤ) - (d : ℤ)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k d : ℕ) (v : Fin n → Fin k → F),
    IsLinearCode F n k d v → 2 ≤ d →
    ∀ i : Fin n,
      Submodule.span F (v '' {j : Fin n | j ≠ i}) = ⊤ ∧ HasRepLe v i k

end Audit.A3759s2
