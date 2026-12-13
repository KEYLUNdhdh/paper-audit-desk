import Mathlib

set_option autoImplicit false

namespace Audit.A2670s8

abbrev Tensor3 (m n p : ℕ) : Type := Fin m × Fin n × Fin p → ℝ
noncomputable def softScalar (d x : ℝ) : ℝ :=
  if x > d then x - d else if x < d then x + d else 0
noncomputable def softTensor3 {m n p : ℕ} (d : ℝ) (t : Tensor3 m n p) : Tensor3 m n p :=
  fun i => softScalar d (t i)
def claim_1 : Prop :=
  ∀ (m n p : ℕ) (Y : Tensor3 m n p) (Xseq Sseq Gamma1seq : ℕ → Tensor3 m n p) (lam mu : ℝ) (k : ℕ),
    0 < mu → 0 < lam → 0 < lam / mu →
    Sseq (k + 1) = softTensor3 (lam / mu) (fun i => Y i - Xseq (k + 1) i + Gamma1seq k i / mu)

end Audit.A2670s8
