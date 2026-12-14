import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3492s14

noncomputable def harmonic : ℕ → ℝ
  | 0 => 0
  | n + 1 => harmonic n + 1 / (n + 1 : ℝ)

variable {LossFunction : Type}
variable {Algorithm : Type}
variable {PM : ℝ → Algorithm}
variable {concave_on_arg : (ℝ → ℝ) → Prop}
variable {spread_bounded : LossFunction → (ℝ → ℝ) → Prop}
variable {cr : Algorithm → LossFunction → ℝ → ℝ}

def claim_1 : Prop :=
  ∀ (k : ℕ) (γ : ℝ) (hγ : γ > 0) (ℓ : LossFunction) (S_ℓ : ℝ → ℝ)
    (h_spread : spread_bounded ℓ S_ℓ)
    (h_concave : concave_on_arg S_ℓ)
    (ε : ℝ),
    cr (PM γ) ℓ ε ≤ 2 * min (1 + ((1 + γ) / γ) * S_ℓ ε) (min (γ * harmonic k) (k : ℝ))

end Audit.A3492s14
