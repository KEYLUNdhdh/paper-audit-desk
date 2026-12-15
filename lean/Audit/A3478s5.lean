import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s5

noncomputable def eFun4 (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
noncomputable def sFun4 (cp : ℕ → ℂ) (Pset : Finset ℕ) (alpha : ℝ) : ℂ :=
  ∑ p ∈ Pset, cp p / (p : ℂ) * eFun4 (alpha * (p : ℝ))
noncomputable def xiSet4 (a b h : ℤ) (H : ℕ) (eps : ℝ) (cp : ℕ → ℂ) (Pset : Finset ℕ) : Finset ℕ :=
  (Finset.range H).filter (fun xi =>
    ∃ eta ∈ Finset.range (Int.toNat a),
      eps ^ 2 / Real.log (H : ℝ) ≤
        ‖sFun4 cp Pset (-(((b + h : ℝ) * (eta : ℝ)) / (a : ℝ)) - (h : ℝ) * (xi : ℝ) / (H : ℝ))‖)
noncomputable def lhsFun4 (a b h : ℤ) (H : ℕ) (cp : ℕ → ℂ) (Pset : Finset ℕ)
    (x1 x2 : ℕ → ℂ) : ℂ :=
  ∑ p ∈ Pset, cp p / (p : ℂ) *
    ∑ j ∈ (Finset.range (H + 1)).filter
      (fun j => 1 ≤ j ∧ j ≤ H ∧ 1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)),
      if ((j : ℤ) % a = (((p : ℤ) * b) % a))
        then x1 j * x2 (((j : ℤ) + (p : ℤ) * h).toNat) else 0
noncomputable def claim_1 : Prop :=
  ∀ (a b h : ℤ) (H : ℕ) (eps : ℝ) (cp : ℕ → ℂ) (Pset : Finset ℕ),
    0 < a → 0 < H → (a : ℤ) ∣ (H : ℤ) → 1 < H → 0 < eps →
    Pset = (Finset.Icc (Nat.ceil (eps ^ 2 / 2 * (H : ℝ))) (Nat.ceil (eps ^ 2 * (H : ℝ)))).filter Nat.Prime →
    (∀ p ∈ Pset, ‖cp p‖ = 1) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x1 x2 : ℕ → ℂ,
      (∀ j : ℕ, ‖x1 j‖ ≤ 1 ∧ ‖x2 j‖ ≤ 1) →
      ‖lhsFun4 a b h H cp Pset x1 x2‖ ≤
        C * ((H : ℝ) / Real.log (H : ℝ)) *
          (eps ^ 2 + ∑ xi ∈ xiSet4 a b h H eps cp Pset,
            (1 : ℝ) / (H : ℝ) *
              ‖∑ j ∈ Finset.Icc 1 H, x1 j * eFun4 (-(j : ℝ) * (xi : ℝ) / (H : ℝ))‖)

end Audit.A3478s5
