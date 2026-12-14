import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s10

def Dot3 {N : ℕ} (x y : Fin N → ZMod 3) : ZMod 3 := ∑ i, x i * y i
def IsSubspaceFinset {N : ℕ} (S : Finset (Fin N → ZMod 3)) : Prop := 0 ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ a b : ZMod 3, a • x + b • y ∈ S
def IsAnnihilatorFinset {N : ℕ} (H Hp : Finset (Fin N → ZMod 3)) : Prop := IsSubspaceFinset Hp ∧ ∀ x, x ∈ Hp ↔ ∀ h ∈ H, Dot3 x h = 0
def IsTransverseFinset {N : ℕ} (V Hp : Finset (Fin N → ZMod 3)) : Prop := ∀ x : Fin N → ZMod 3, ∃ v ∈ V, ∃ p ∈ Hp, v + p = x
def claim_1 : Prop := ∀ (N : ℕ) (A H Hp V : Finset (Fin N → ZMod 3)) (hatA : (Fin N → ZMod 3) → ℂ) (fiberCard : (Fin N → ZMod 3) → ℕ), IsSubspaceFinset H → IsSubspaceFinset V → IsAnnihilatorFinset H Hp → IsTransverseFinset V Hp → V.card = H.card → (∑ h ∈ H, ‖hatA h‖ ^ 2 = (H.card : ℝ) * (3 : ℝ) ^ (-2 * (N : ℤ)) * ∑ v ∈ V, (fiberCard v : ℝ) ^ 2) ∧ (∑ h ∈ H.filter (fun h => h ≠ 0), ‖hatA h‖ ^ 2 = (H.card : ℝ) * (3 : ℝ) ^ (-2 * (N : ℤ)) * ∑ v ∈ V, ((fiberCard v : ℝ) - (A.card : ℝ) / (H.card : ℝ)) ^ 2)

end Audit.A3490s10
