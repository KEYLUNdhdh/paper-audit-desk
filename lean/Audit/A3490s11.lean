import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s11

def Dot3 {N : ℕ} (x y : Fin N → ZMod 3) : ZMod 3 := ∑ i, x i * y i
def IsSubspaceFinset {N : ℕ} (S : Finset (Fin N → ZMod 3)) : Prop := 0 ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ a b : ZMod 3, a • x + b • y ∈ S
def IsAnnihilatorFinset {N : ℕ} (H Hp : Finset (Fin N → ZMod 3)) : Prop := IsSubspaceFinset Hp ∧ ∀ x, x ∈ Hp ↔ ∀ h ∈ H, Dot3 x h = 0
def IsTransverseFinset {N : ℕ} (V Hp : Finset (Fin N → ZMod 3)) : Prop := ∀ x : Fin N → ZMod 3, ∃ v ∈ V, ∃ p ∈ Hp, v + p = x
def claim_1 : Prop := ∀ (N : ℕ) (H K Hp Kp V W Q : Finset (Fin N → ZMod 3)) (hatA : (Fin N → ZMod 3) → ℂ) (hatFiber : (Fin N → ZMod 3) → (Fin N → ZMod 3) → ℂ), IsSubspaceFinset H → IsSubspaceFinset K → H ⊆ K → IsSubspaceFinset V → IsSubspaceFinset W → V ⊆ W → IsAnnihilatorFinset H Hp → IsAnnihilatorFinset K Kp → IsTransverseFinset V Hp → IsTransverseFinset W Kp → V.card = H.card → W.card = K.card → Q ⊆ K → ∑ k ∈ K.filter (fun k => k ≠ 0), ‖hatA k‖ ^ 2 = (∑ h ∈ H.filter (fun h => h ≠ 0), ‖hatA h‖ ^ 2) + (1 / (H.card : ℝ)) * ∑ v ∈ V, ∑ k ∈ Q.filter (fun k => k ≠ 0), ‖hatFiber v k‖ ^ 2

end Audit.A3490s11
