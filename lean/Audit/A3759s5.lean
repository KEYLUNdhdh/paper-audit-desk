import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s5

open Finset
def Enc {F : Type} [Field F] {n k : ℕ} (c : Fin n → Fin k → F) (x : Fin k → F) (i : Fin n) : F := ∑ j, c i j * x j
def claim_1 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (n k r : ℕ) (c : Fin n → Fin k → F), ∀ S : Finset (Fin n), ((S.card ≤ r + 1) ∧ ∃ lam : Fin n → F, (∀ i ∈ S, lam i ≠ 0) ∧ ∑ i ∈ S, lam i • c i = 0) ↔ ∃ v : Fin n → F, (∀ x : Fin k → F, ∑ i, v i * Enc c x i = 0) ∧ (univ.filter fun i => v i ≠ 0) = S ∧ S.card ≤ r + 1

end Audit.A3759s5
