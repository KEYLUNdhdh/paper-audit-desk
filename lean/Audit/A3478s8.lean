import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s8

open Classical
noncomputable def primeSet4 (ε : ℝ) (H : ℕ) : Finset ℕ :=
  Finset.filter (fun p => Nat.Prime p ∧ ε ^ 2 / 2 * (H : ℝ) ≤ (p : ℝ) ∧
    (p : ℝ) ≤ ε ^ 2 * (H : ℝ)) (Finset.range (H + 1))
noncomputable def eFun4 (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * α)
noncomputable def SH4 (ε : ℝ) (H : ℕ) (c : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ p ∈ primeSet4 ε H, c p / (p : ℂ) * eFun4 (α * p)
noncomputable def XiSet4 (a : ℕ) [NeZero a] (b h : ℤ) (ε : ℝ) (H : ℕ) [NeZero H]
    (c : ℕ → ℂ) : Finset (ZMod H) :=
  Finset.univ.filter (fun ξ =>
    ∃ η : ZMod a, ε ^ 2 / Real.log H ≤
      ‖SH4 ε H c (-((b + h : ℝ) * (η.val : ℝ) / a) - (h : ℝ) * (ξ.val : ℝ) / H)‖)
noncomputable def claim_1 : Prop :=
  ∀ (a : ℕ) [NeZero a] (h : ℤ) (ε : ℝ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (b : ℤ) (H : ℕ) [NeZero H] (c : ℕ → ℂ),
      ((XiSet4 a b h ε H c).card : ℝ) ≤ C

end Audit.A3478s8
