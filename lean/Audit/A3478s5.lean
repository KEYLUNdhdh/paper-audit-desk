import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s5

noncomputable def eFun (α : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (α : ℂ))
noncomputable def primeSet₁ (eps : ℝ) (H : ℕ) : Finset ℕ :=
  (Finset.range (Nat.ceil (eps ^ 2 * (H : ℝ)) + 1)).filter
    (fun p => Nat.Prime p ∧ eps ^ 2 / 2 * (H : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ eps ^ 2 * (H : ℝ))
noncomputable def SH₁ (eps : ℝ) (H : ℕ) (c : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ p ∈ primeSet₁ eps H, (c p / (p : ℂ)) * eFun (α * (p : ℝ))
noncomputable def XiSet₁ (a : ℕ) (b h : ℤ) (eps : ℝ) (H : ℕ) (c : ℕ → ℂ) : Finset ℕ :=
  (Finset.range H).filter
    (fun ξ => ∃ η ∈ Finset.range a,
      eps ^ 2 / Real.log (H : ℝ) ≤
        ‖SH₁ eps H c (-(((b + h : ℝ) * (η : ℝ) / (a : ℝ)) + ((h : ℝ) * (ξ : ℝ) / (H : ℝ))))‖)
noncomputable def claim_1 : Prop :=
  ∀ (a : ℕ) (h : ℤ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (b : ℤ) (eps : ℝ) (H : ℕ) (c : ℕ → ℂ) (x1 x2 : ℕ → ℂ),
      1 ≤ a → h ≠ 0 → 0 < eps → ((a : ℤ) ∣ (H : ℤ)) → 2 ≤ H →
      (∀ p, ‖c p‖ ≤ 1) →
      (∀ j ∈ Finset.Icc 1 H, ‖x1 j‖ ≤ 1 ∧ ‖x2 j‖ ≤ 1) →
      ‖∑ p ∈ primeSet₁ eps H, (c p / (p : ℂ)) *
          ∑ j ∈ Finset.Icc 1 H,
            (if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧
                  (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ) ∧
                  (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)])
             then x1 j * x2 (Int.toNat ((j : ℤ) + (p : ℤ) * h)) else 0)‖ ≤
        C * ((H : ℝ) / Real.log (H : ℝ)) *
          (eps ^ 2 + ∑ ξ ∈ XiSet₁ a b h eps H c,
            (1 / (H : ℝ)) * ‖∑ j ∈ Finset.Icc 1 H, x1 j * eFun (-(j : ℝ) * (ξ : ℝ) / (H : ℝ))‖)

end Audit.A3478s5
