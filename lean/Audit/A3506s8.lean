import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s8

noncomputable def degv (n : ℕ) (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  Nat.card {u : Fin n // T.Adj v u}

noncomputable def V1set (n : ℕ) (T : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => degv n T v = 1)

noncomputable def V3set (n : ℕ) (T : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => 3 ≤ degv n T v)

def claim_1 : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree → 2 ≤ n →
    (((V3set n T).card : ℤ) ≤ ((V1set n T).card : ℤ) - 2)

end Audit.A3506s8
