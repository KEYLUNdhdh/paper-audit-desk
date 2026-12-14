import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3370s11

noncomputable def fourierT {N : ℕ} (f : Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ t, f t * Complex.exp (-Complex.I *
    (((2 * Real.pi * (k.val : ℝ) / (N : ℝ)) * (t.val : ℝ) : ℂ)))
noncomputable def suppVec {N : ℕ} (f : Fin N → ℂ) : Finset (Fin N) :=
  Finset.univ.filter fun t => f t ≠ 0
noncomputable def signVec {N : ℕ} (f : Fin N → ℂ) (t : Fin N) : ℂ :=
  if f t = 0 then 0 else f t / (‖f t‖ : ℂ)
noncomputable def l1Norm {N : ℕ} (g : Fin N → ℂ) : ℝ := ∑ t, ‖g t‖
noncomputable def claim_1 : Prop :=
  ∀ (N : ℕ) (Ω : Finset (Fin N)) (f : Fin N → ℂ),
    let Pprop : (Fin N → ℂ) → Prop := fun P =>
      (∀ k, k ∉ Ω → fourierT P k = 0) ∧
      (∀ t, t ∈ suppVec f → P t = signVec f t) ∧
      (∀ t, t ∉ suppVec f → ‖P t‖ < 1)
    let uniqMin : Prop :=
      (∀ g, (∀ ω ∈ Ω, fourierT g ω = fourierT f ω) → l1Norm f ≤ l1Norm g) ∧
      (∀ g, (∀ ω ∈ Ω, fourierT g ω = fourierT f ω) → l1Norm g = l1Norm f → g = f)
    let injR : Prop :=
      ∀ x y : Fin N → ℂ,
        (∀ t, t ∉ suppVec f → x t = 0) → (∀ t, t ∉ suppVec f → y t = 0) →
        (∀ ω ∈ Ω, fourierT x ω = fourierT y ω) → x = y
    (((∃ P, Pprop P) → injR → uniqMin) ∧ (uniqMin → ∃ P, Pprop P))

end Audit.A3370s11
