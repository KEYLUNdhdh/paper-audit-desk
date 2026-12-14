import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3370s11

noncomputable def hatFourier (N : ℕ) (g : Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ t : Fin N, g t * Complex.exp (-Complex.I * (2 * Real.pi * (k : ℝ) * (t : ℝ) / (N : ℝ) : ℂ))

noncomputable def sgnVec (N : ℕ) (f : Fin N → ℂ) (t : Fin N) : ℂ :=
  if f t = 0 then 0 else f t / (‖f t‖ : ℂ)

noncomputable def l1Norm (N : ℕ) (g : Fin N → ℂ) : ℝ :=
  ∑ t : Fin N, ‖g t‖

noncomputable def feasibleP1 (N : ℕ) (Ω : Finset (Fin N)) (f g : Fin N → ℂ) : Prop :=
  ∀ k : Fin N, k ∈ Ω → hatFourier N g k = hatFourier N f k

noncomputable def uniqueMinimizerP1 (N : ℕ) (Ω : Finset (Fin N)) (f : Fin N → ℂ) : Prop :=
  (∀ g : Fin N → ℂ, feasibleP1 N Ω f g → l1Norm N f ≤ l1Norm N g) ∧
    (∀ g : Fin N → ℂ, feasibleP1 N Ω f g → l1Norm N g = l1Norm N f → g = f)

noncomputable def fourierSubInjective (N : ℕ) (Ω : Finset (Fin N)) (f : Fin N → ℂ) : Prop :=
  ∀ u : Fin N → ℂ,
    (∀ t : Fin N, f t = 0 → u t = 0) →
    (∀ k : Fin N, k ∈ Ω → hatFourier N u k = 0) →
    u = 0

noncomputable def existsDualP (N : ℕ) (Ω : Finset (Fin N)) (f : Fin N → ℂ) : Prop :=
  ∃ P : Fin N → ℂ,
    (∀ k : Fin N, k ∉ Ω → hatFourier N P k = 0) ∧
    (∀ t : Fin N, f t ≠ 0 → P t = sgnVec N f t) ∧
    (∀ t : Fin N, f t = 0 → ‖P t‖ < 1)

noncomputable def claim_1 : Prop :=
  ∀ (N : ℕ) (Ω : Finset (Fin N)) (f : Fin N → ℂ),
    existsDualP N Ω f →
    ((fourierSubInjective N Ω f → uniqueMinimizerP1 N Ω f) ∧
      (uniqueMinimizerP1 N Ω f → existsDualP N Ω f))

end Audit.A3370s11
