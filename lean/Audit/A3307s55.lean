import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s55

def ultraMinus (A : Set ℕ) (p : Ultrafilter ℕ) : Set ℕ :=
  {n : ℕ | ({m : ℕ | m + n ∈ A} : Set ℕ) ∈ (p : Filter ℕ)}
def ultraPlusSet (p q : Ultrafilter ℕ) : Set (Set ℕ) :=
  {A : Set ℕ | ultraMinus A q ∈ (p : Filter ℕ)}
def claim_1 : Prop :=
  ¬ ∀ p q : Ultrafilter ℕ, ultraPlusSet p q = ultraPlusSet q p

end Audit.A3307s55
