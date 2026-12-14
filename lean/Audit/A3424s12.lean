import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s12

def hammingWeight {F : Type*} [DecidableEq F] [Zero F] {n : Nat}
    (c : Fin n → F) : Nat :=
  (Finset.univ.filter (fun i => c i ≠ (0 : F))).card

def hasMinDistance {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : Nat}
    (V : Submodule F (Fin n → F)) (d : Nat) : Prop :=
  ∀ v ∈ V, v ≠ (0 : Fin n → F) → d ≤ hammingWeight v

def claim_1 : Prop :=
  ∀ (q p r : Nat),
    Nat.Prime p → 0 < r → q = p ^ r → 2 < q →
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
        Fintype.card F = q →
          ∃ (Ctilde C : Submodule F (Fin (q^3 - 1) → F)),
            Module.finrank F Ctilde = 7 ∧
            Module.finrank F C = 8 ∧
            hasMinDistance Ctilde (q^3 - q^2 - q - 1) ∧
            hasMinDistance C (q^3 - q^2 - q - 2)

end Audit.A3424s12
