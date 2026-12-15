import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s4

noncomputable def fFun3 (a b h : ℤ) (H PH : ℕ) (cp : ℕ → ℂ) (Pset : Finset ℕ)
    (x1 x2 : ℕ → ℂ) (y : ℕ) : ℂ :=
  ∑ p ∈ Pset, cp p *
    ∑ j ∈ (Finset.range (H + 1)).filter
      (fun j => 1 ≤ j ∧ j ≤ H ∧ 1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)),
      if ((a * (y : ℤ) + (j : ℤ)) % (a * (p : ℤ)) = ((p : ℤ) * b) % (a * (p : ℤ)))
        then x1 j * x2 (((j : ℤ) + (p : ℤ) * h).toNat) else 0
noncomputable def avgFFun3 (a b h : ℤ) (H PH : ℕ) (cp : ℕ → ℂ) (Pset : Finset ℕ)
    (x1 x2 : ℕ → ℂ) : ℂ :=
  (1 : ℂ) / (PH : ℂ) *
    ∑ y ∈ Finset.range PH, fFun3 a b h H PH cp Pset x1 x2 y
noncomputable def eSet3 (a b h : ℤ) (H PH : ℕ) (eps : ℝ) (cp : ℕ → ℂ) (Pset : Finset ℕ)
    (x1 x2 : ℕ → ℂ) : Finset ℕ :=
  (Finset.range PH).filter (fun y =>
    eps ^ 2 * (H : ℝ) / Real.log (H : ℝ) ≤
      ‖fFun3 a b h H PH cp Pset x1 x2 y - avgFFun3 a b h H PH cp Pset x1 x2‖)
noncomputable def claim_1 : Prop :=
  ∀ (a b h : ℤ) (H PH : ℕ) (eps : ℝ) (cp : ℕ → ℂ) (Pset : Finset ℕ) (x1 x2 : ℕ → ℂ),
    0 < a → 1 < H → 0 < eps →
    Pset = (Finset.Icc (Nat.ceil (eps ^ 2 / 2 * (H : ℝ))) (Nat.ceil (eps ^ 2 * (H : ℝ)))).filter Nat.Prime →
    PH = ∏ p ∈ Pset, p →
    (∀ p ∈ Pset, ‖cp p‖ = 1) →
    (∀ j : ℕ, ‖x1 j‖ ≤ 1 ∧ ‖x2 j‖ ≤ 1) →
    ((eSet3 a b h H PH eps cp Pset x1 x2).card : ℝ) ≤
      Real.exp (-(eps ^ 7 * (H : ℝ) / Real.log (H : ℝ))) * (PH : ℝ)

end Audit.A3478s4
