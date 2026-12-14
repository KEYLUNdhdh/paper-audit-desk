import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s10

def convSup {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (f : G → ℝ) (B B' : Finset G) : ℝ :=
  Finset.sup' Finset.univ ⟨0, Finset.mem_univ 0⟩ fun x =>
    |∑ y : G, (if y ∈ B then f y else (0 : ℝ)) * (if x - y ∈ B' then (1 : ℝ) else 0)|

def threeSum {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (B B' : Finset G) : Finset G :=
  Finset.univ.filter fun x => ∃ a ∈ B', ∃ b ∈ B', ∃ c ∈ B, a + b + c = x

def claim_1 : Prop :=
  ∀ (G Â : Type*) [AddCommGroup G] [AddCommGroup Â] [DecidableEq G]
    [DecidableEq Â] [Fintype G] [Fintype Â]
    (χ : Â → G → ℂ) (B B' : Finset G) (Γ : Finset Â) (f : G → ℝ) (ν : ℝ),
    let α : ℝ := (∑ x ∈ B, |f x|) / (B.card : ℝ)
    let N : ℝ := (Fintype.card G : ℝ)
    (∀ x ∈ B, 0 ≤ f x ∧ f x ≤ 1) →
    (∑ γ ∈ Γ, ‖∑ x : G,
      (((if x ∈ B then f x - α else (0 : ℝ)) : ℝ) : ℂ) * χ γ x‖ ^ 2 ≥
        ν * α * (∑ x ∈ B, |f x|) * N) →
    (∀ x ∈ B', -x ∈ B') →
    (∀ γ ∈ Γ,
      ‖∑ x : G, ((if x ∈ B' then (1 : ℂ) else 0) * χ γ x)‖ ≥
        (B.card : ℝ) / 2) →
    (((threeSum B B') \ B).card : ℝ) ≤ ν * α * (B.card : ℝ) / 16 →
    convSup f B B' ≥ (1 + ν / 8) * α * (B'.card : ℝ)

end Audit.A3491s10
