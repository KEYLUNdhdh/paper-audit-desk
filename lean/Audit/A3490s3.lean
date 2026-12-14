import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s3

def claim_1 : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T] [DecidableEq T]
    (ρ : S → T),
    ((Fintype.card {p : S × S // ρ p.1 = ρ p.2} : ℕ) : ℝ) *
      (Fintype.card T : ℝ) ≥
      (Fintype.card S : ℝ) ^ 2

end Audit.A3490s3
