import Mathlib

set_option autoImplicit false

namespace Audit.A3348s70

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (n k : ℕ) (D : Finset K)
    (hD : D.card = n) (hkn : 1 ≤ k) (hk : k ≤ n),
  ∀ (u_poly v_poly : Polynomial K) (hv : v_poly.natDegree < k),
  let u : D → K := fun ⟨x, _⟩ => u_poly.eval x
  let v : D → K := fun ⟨x, _⟩ => v_poly.eval x
  let d_uv : ℕ := (D.filter (fun x => u_poly.eval x ≠ v_poly.eval x)).card
  let N_D : ℕ := (D.filter (fun x => (u_poly - v_poly).eval x = 0)).card
  d_uv = n - N_D

end Audit.A3348s70
