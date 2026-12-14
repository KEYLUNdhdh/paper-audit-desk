import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s27

def E2mCnt (m : ℕ) (S : Finset (Fin 0 → ZMod 3)) : ℕ := 0
def E2mCntN (N : ℕ) (m : ℕ) (S : Finset (Fin N → ZMod 3)) : ℕ :=
  (Finset.univ.filter (fun p : (Fin m → (Fin N → ZMod 3)) × (Fin m → (Fin N → ZMod 3)) => (∀ i, p.1 i ∈ S) ∧ (∀ i, p.2 i ∈ S) ∧ (∑ i, p.1 i) = (∑ i, p.2 i))).card
def claim_1 : Prop :=
∀ (N m : ℕ), ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Fin N → ZMod 3)) (d k : ℕ), S.card = d → Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (S : Set (Fin N → ZMod 3))) = d - k → (E2mCntN N m S : ℝ) ≤ C * (k : ℝ) ^ (2 * m)

end Audit.A3490s27
