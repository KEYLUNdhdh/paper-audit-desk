import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s3

def claim_1 : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S]
    (A : Type) [Fintype A] [DecidableEq A]
    (d : S → ℝ) (π πβ : S → A → ℝ)
    (n : ℕ) (F : (S × A) → Fin n → ℝ)
    (FTDF_inv : Fin n → Fin n → ℝ)
    (Qhat : (S × A) → ℝ)
    (backup : (S × A) → ℝ)
    (Qtab : (S × A) → ℝ)
    (alpha : ℝ),
    (∀ s a, 0 < πβ s a) →
    let D : S × A → ℝ := fun sa => d sa.1 * πβ sa.1 sa.2
    let P : (S × A) → (S × A) → ℝ :=
      fun i j => ∑ a : Fin n, ∑ b : Fin n, F i a * FTDF_inv a b * F j b
    let num : (S × A) → ℝ :=
      fun i => D i * ∑ j, (P i j - (if i = j then (1 : ℝ) else 0)) * backup j
    let ratio : (S × A) → ℝ :=
      fun sa => (π sa.1 sa.2 - πβ sa.1 sa.2) / πβ sa.1 sa.2
    let den : (S × A) → ℝ :=
      fun i => D i * ∑ j, P i j * D j * ratio j
    (alpha ≥ max (⨆ sa : S × A, num sa / den sa) 0) →
    (∑ sa : S × A, D sa * Qhat sa) ≤ (∑ sa : S × A, D sa * Qtab sa)

end Audit.A3829s3
