import Mathlib

set_option autoImplicit false

namespace Audit.A3313s77

open Finset
def claim_1 : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℝ), 0 < n →
    (Finset.univ.filter (fun i => lam i = 0)).card = n - 1 ∧
    (Finset.univ.filter (fun i => lam i = (n : ℝ) - 1)).card = 1

end Audit.A3313s77
