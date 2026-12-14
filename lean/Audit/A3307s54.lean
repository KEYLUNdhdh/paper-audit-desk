import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s54

def ultraMinus (A : Set ℕ) (p : Ultrafilter ℕ) : Set ℕ :=
  {n : ℕ | ({m : ℕ | m + n ∈ A} : Set ℕ) ∈ (p : Filter ℕ)}
def ultraPlusSet (p q : Ultrafilter ℕ) : Set (Set ℕ) :=
  {A : Set ℕ | ultraMinus A q ∈ (p : Filter ℕ)}
def claim_1 : Prop :=
  (∀ (A : Set ℕ) (p : Ultrafilter ℕ),
    ultraMinus A p = {n : ℕ | ({m : ℕ | m + n ∈ A} : Set ℕ) ∈ (p : Filter ℕ)}) ∧
  (∀ p q : Ultrafilter ℕ,
    ultraPlusSet p q = {A : Set ℕ | ultraMinus A q ∈ (p : Filter ℕ)} ∧
    ∀ A : Set ℕ, A ∈ ultraPlusSet p q ↔
      ({n : ℕ | ({m : ℕ | n + m ∈ A} : Set ℕ) ∈ (q : Filter ℕ)} : Set ℕ) ∈ (p : Filter ℕ))

end Audit.A3307s54
