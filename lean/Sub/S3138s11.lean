import Mathlib
import Audit.A3138
import Audit.A3138s11

set_option autoImplicit false

namespace Sub.S3138s11

theorem solution : Audit.A3138.claim_11 ↔ Audit.A3138s11.claim_1 := by
  have h1 : ¬ Audit.A3138.claim_11 := Audit.A3138.refute_claim_11
  have hBA : Audit.A3138s11.claim_1 → Audit.A3138.claim_11 := by
    intro h R _ d P hd hne
    have hdeg : P.degree ≤ (d : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hne]
      exact_mod_cast hd
    exact h R P d hdeg hne
  constructor
  · intro h
    exact absurd h h1
  · intro h
    exact absurd h (fun hb => h1 (hBA hb))

end Sub.S3138s11
