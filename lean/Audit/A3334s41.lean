import Mathlib

set_option autoImplicit false

namespace Audit.A3334s41

def claim_1 : Prop :=
  Finset.card (Finset.filter (fun s : Finset ℕ => (20 : ℕ) ∈ s) (Finset.powerset (Finset.Icc (1 : ℕ) 20))) = 2 ^ 20

end Audit.A3334s41
