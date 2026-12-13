import Mathlib

set_option autoImplicit false

namespace Audit.A2974s17

/-- Global convention: F is a finite union-closed family of subsets of M_m
    whose union is all of M_m, with m ≥ 2. -/
def FC (m : ℕ) (F : Finset (Finset (Fin m))) : Prop :=
  m ≥ 2 ∧
  F.biUnion id = Finset.univ ∧
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

/-- T(F) ≥ 2 means F contains no singleton (since the inf is over k ≥ 1). -/
def Tge2 (m : ℕ) (F : Finset (Finset (Fin m))) : Prop :=
  ∀ A ∈ F, A.card ≠ 1

def claim_1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))),
    FC m F →
    Tge2 m F →
    ∃ i j : Fin m, i ≠ j ∧
      2 * (F.filter (fun A => i ∈ A)).card ≥ F.card ∧
      2 * (F.filter (fun A => j ∈ A)).card ≥ F.card

end Audit.A2974s17
