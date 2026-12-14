import Mathlib

set_option autoImplicit false

namespace Audit.A3348s3

def Mcnt {F : Type*} [Field F] [Fintype F] [DecidableEq F] (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  ((Finset.univ : Finset (Fin k → F)).filter (fun f => (∀ i, f i ∈ D) ∧ Function.Injective f ∧ (∑ i, f i) = b)).card
def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] (p : ℕ) [CharP F p] (k : ℕ) (b c : F),
    1 ≤ k → k ≤ Fintype.card F →
    (Mcnt Finset.univ k b : ℚ) =
      (Mcnt (Finset.univ.filter (fun x => x ≠ 0)) k (b - c * (k : F)) : ℚ) +
        (k : ℚ) * (Mcnt (Finset.univ.filter (fun x => x ≠ 0)) (k - 1) (b - c * (k : F)) : ℚ)

end Audit.A3348s3
