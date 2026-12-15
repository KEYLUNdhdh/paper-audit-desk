import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3832s1

open scoped Classical

def isEquivRel {α : Type*} [Fintype α] [DecidableEq α] (r : α → α → Bool) : Prop :=
  (∀ x, r x x = true) ∧
  (∀ x y, r x y = r y x) ∧
  (∀ x y z, r x y = true → r y z = true → r x z = true)

noncomputable def equivClasses {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → α → Bool) : Finset (Finset α) :=
  Finset.univ.image (fun x => Finset.univ.filter (fun y => r x y = true))

noncomputable def F_tau (m : ℕ) (τ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m,
    ((k - 1).factorial : ℝ) * (Nat.stirlingSecond m k : ℝ) * (-1 : ℝ) ^ (m - k) * τ ^ k

def OmegaEq {n N : ℕ} (r : Fin (2 * n) → Fin (2 * n) → Bool) :
    Set (Fin (2 * n) → Fin N) :=
  { ω | ∀ a b, (r a b = true ↔ ω a = ω b) }

def OmegaLe {n N : ℕ} (r : Fin (2 * n) → Fin (2 * n) → Bool) :
    Set (Fin (2 * n) → Fin N) :=
  { ω | ∀ a b, r a b = true → ω a = ω b }

def claim_1 : Prop :=
  ∀ (n N : ℕ), 1 ≤ n → 1 ≤ N →
  ∀ (τ : ℝ), 0 ≤ τ → τ < 1 / 2 →
  ∀ (f : (Fin (2 * n) → Fin N) → ℂ),
    ∑ r ∈ (Finset.univ.filter (fun r : Fin (2 * n) → Fin (2 * n) → Bool => isEquivRel r)),
      (τ : ℂ) ^ (equivClasses r).card *
        ∑ ω ∈ (Finset.univ.filter (fun ω => ω ∈ OmegaEq r)), f ω =
    ∑ r₁ ∈ (Finset.univ.filter (fun r : Fin (2 * n) → Fin (2 * n) → Bool => isEquivRel r)),
      (∑ ω ∈ (Finset.univ.filter (fun ω => ω ∈ OmegaLe r₁)), f ω) *
        ∏ A' ∈ equivClasses r₁, (F_tau A'.card τ : ℂ)

end Audit.A3832s1
