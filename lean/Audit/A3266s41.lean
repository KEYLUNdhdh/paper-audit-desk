import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3266s41

def claim_1 : Prop :=
  Finset.card (Finset.filter (fun s : Finset ℕ => (20 : ℕ) ∈ s) (Finset.powerset (Finset.Icc (1 : ℕ) 20))) = 2 ^ 20

end Audit.A3266s41
