import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s10

def indR {G : Type*} [DecidableEq G] (S : Finset G) (x : G) : ℝ := if x ∈ S then 1 else 0
def hatC {G H : Type*} [Fintype G] [AddCommGroup H] (pair : H → G → ℂ) (f : G → ℂ) (γ : H) : ℂ := ∑ x, f x * pair γ x
def addFinset {G : Type*} [AddCommGroup G] [DecidableEq G] (S T : Finset G) : Finset G := (S ×ˢ T).image (fun p => p.1 + p.2)
def convF {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] (f : G → ℝ) (B' : Finset G) (x : G) : ℝ := ∑ y, f y * indR B' (x - y)
def claim_1 : Prop :=
  ∀ (G H : Type*) [Fintype G] [AddCommGroup G] [DecidableEq G] [Fintype H] [AddCommGroup H] [DecidableEq H]
    (pair : H → G → ℂ) (B B' : Finset G) (Γ : Finset H) (f : G → ℝ) (α ν : ℝ),
    (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
    α = (∑ x, ‖f x‖) / (B.card : ℝ) →
    0 < B.card →
    (∑ γ ∈ Γ, ‖hatC pair (fun x => ((f x - α * indR B x : ℝ) : ℂ)) γ‖ ^ 2 ≥ ν * α * (∑ x, ‖f x‖) * (Fintype.card G : ℝ)) →
    (∀ x ∈ B', -x ∈ B') →
    (∀ γ ∈ Γ, (1 / 2 : ℝ) * (B.card : ℝ) ≤ ‖hatC pair (fun x => ((indR B' x : ℝ) : ℂ)) γ‖) →
    (((addFinset (addFinset B' B') B) \ B).card : ℝ) ≤ (1 / 16 : ℝ) * ν * α * (B.card : ℝ) →
    (1 + (1 / 8 : ℝ) * ν) * α * (B'.card : ℝ) ≤ ⨆ x : G, ‖convF f B' x‖

end Audit.A3491s10
