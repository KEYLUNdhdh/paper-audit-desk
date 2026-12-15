import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s20

def addMulSet (F : Type) [Field F]
    (A B C : Set F) : Set F :=
  {z | ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, z = a + b * c}

def mulAddSet (F : Type) [Field F]
    (A B C : Set F) : Set F :=
  {z | ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, z = a * (b + c)}

def claim_1 : Prop :=
  ∀ (F : Type) [Field F]
    (A B C : Set F) (p : Nat),
    A.Finite → B.Finite → C.Finite →
    A ≠ ({0} : Set F) → B ≠ ({0} : Set F) → C ≠ ({0} : Set F) →
    (p.Prime ∧ CharP F p) →
    (∃ c : ℝ, 0 < c ∧
      ((A.ncard : ℝ) * (B.ncard : ℝ) * (C.ncard : ℝ)) ≤
        c * (p : ℝ) ^ 2) →
    ((∃ c : ℝ, 0 < c ∧
      ((addMulSet F A B C).ncard : ℝ) ≥
        c * (((A.ncard : ℝ) * (B.ncard : ℝ) * (C.ncard : ℝ)) ^
          (1 / 2 : ℝ))) ∧
     (∃ c : ℝ, 0 < c ∧
      ((mulAddSet F A B C).ncard : ℝ) ≥
        c * (((A.ncard : ℝ) * (B.ncard : ℝ) * (C.ncard : ℝ)) ^
          (1 / 2 : ℝ))))

end Audit.A3254s20
