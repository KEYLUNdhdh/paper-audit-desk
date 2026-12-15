import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2887s7

def RowIndex (d : ℕ) (lam : Fin d → ℕ) := Σ i : Fin d, Fin (lam i)

def TabIndex (d : ℕ) (lam : Fin d → ℕ) := RowIndex d lam → Fin d

def zeroTab (d : ℕ) (lam : Fin d → ℕ) : TabIndex d lam := fun p => p.1

noncomputable def basisVec (d : ℕ) (lam : Fin d → ℕ) (a : TabIndex d lam) : TabIndex d lam → ℂ :=
  letI : DecidableEq (TabIndex d lam) := Classical.decEq _
  Pi.single a 1

noncomputable def fZero (d : ℕ) (lam : Fin d → ℕ) : TabIndex d lam → ℂ :=
  basisVec d lam (zeroTab d lam)

def permutedZeroTab (d : ℕ) (lam : Fin d → ℕ) (sigma : ∀ i : Fin d, Equiv.Perm (Fin (lam i))) : TabIndex d lam :=
  fun p => zeroTab d lam ((Equiv.sigmaCongrRight sigma) p)

noncomputable def pAppliedFZero (d : ℕ) (lam : Fin d → ℕ) : TabIndex d lam → ℂ :=
  ∑ sigma : (∀ i : Fin d, Equiv.Perm (Fin (lam i))), basisVec d lam (permutedZeroTab d lam sigma)

def claim_1 : Prop :=
  ∀ (n d : ℕ) (lam : Fin d → ℕ),
    Antitone lam →
    (∑ i : Fin d, lam i) = n →
    pAppliedFZero d lam = (((∏ i : Fin d, Nat.factorial (lam i)) : ℕ) : ℂ) • fZero d lam

end Audit.A2887s7
