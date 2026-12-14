import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3370s6

def stir : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => stir n k + (k + 1) * stir n (k + 1)
def fFun (m : ℕ) (τ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, (Nat.factorial (k - 1) : ℝ) * (stir m k : ℝ) *
    (-1 : ℝ) ^ (m - k) * τ ^ k
def canonRep {α : Type} [Fintype α] [DecidableEq α] [LinearOrder α] (f : α → α) : Prop :=
  (∀ x, f (f x) = f x) ∧ (∀ x, f x ≤ x) ∧ (∀ x y, f y = f x → f x ≤ y)
def claim_1 : Prop :=
  ∀ (α γ : Type) [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] [LinearOrder α]
    (τ : ℝ) (f : (α → γ) → ℂ) (partA : Finset (α → α)),
    (∀ r ∈ partA, canonRep r) →
    (∀ r : α → α, canonRep r → r ∈ partA) →
    (∑ r ∈ partA, (τ : ℂ) ^ (Finset.univ.image r).card *
        (∑ ω ∈ Finset.univ.filter (fun ω : α → γ => ∀ a b, ω a = ω b ↔ r a = r b), f ω)) =
      ∑ r ∈ partA,
        (∑ ω ∈ Finset.univ.filter (fun ω : α → γ => ∀ a b, r a = r b → ω a = ω b), f ω) *
          ∏ y ∈ Finset.univ.image r,
            ((fFun (Finset.univ.filter (fun a => r a = y)).card τ : ℝ) : ℂ)

end Audit.A3370s6
