import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s6

noncomputable def cardSet (G : Type*) [Fintype G] (B : Set G) : ℝ :=
  letI := Classical.propDecidable
  ∑ x : G, if x ∈ B then (1 : ℝ) else 0

noncomputable def sumSet (G : Type*) [AddCommGroup G] (B B' : Set G) : Set G :=
  {z | ∃ x ∈ B, ∃ y ∈ B', z = x + y}

noncomputable def fourier (G : Type*) [AddCommGroup G] [Fintype G]
    (B : Set G) (χ : G → ℂ) : ℂ :=
  letI := Classical.propDecidable
  ∑ x : G, (if x ∈ B then (1 : ℂ) else 0) * χ x

noncomputable def spectrum (G : Type*) [AddCommGroup G] [Fintype G]
    (B : Set G) (ε : ℝ) : Set (G → ℂ) :=
  letI := Classical.propDecidable
  {χ | (∀ x y : G, χ (x + y) = χ x * χ y) ∧
    (∀ x : G, ‖χ x‖ = 1) ∧
    ‖fourier G B χ‖ ≥ ε * cardSet G B}

noncomputable def hasControl (G : Type*) [AddCommGroup G] [Fintype G]
    (B' : Set G) (Γ : Set (G → ℂ)) (ε : ℝ) : Prop :=
  ∀ x ∈ B', ∀ χ ∈ Γ, ‖1 - χ x‖ ≤ ε

def claim_1 : Prop :=
  ∀ (G : Type*) [AddCommGroup G] [Fintype G]
    (B B' : Set G) (c ε : ℝ),
    c > 0 →
    0 ≤ ε →
    ε ≤ 1 →
    cardSet G ((sumSet G B B') \ B) ≤ c * ε * cardSet G B →
    hasControl G B' (spectrum G B ε) (2 * c)

end Audit.A3491s6
