import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s27

def claim_1 : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ι : Type*) [Fintype ι] [DecidableEq ι] (v : ι → E),
    let M : Matrix ι ι ℝ := Matrix.of (fun i j => inner ℝ (v i) (v j))
    M.PosSemidef ∧ (IsUnit M ↔ LinearIndependent ℝ v)

end Audit.A3914s27
