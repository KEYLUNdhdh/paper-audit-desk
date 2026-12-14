import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s14

noncomputable def l1normC {G : Type*} [Fintype G] (f : G → ℂ) : ℝ :=
  ∑ x : G, ‖f x‖

noncomputable def l1normR {H : Type*} [Fintype H] (w : H → ℝ) : ℝ :=
  ∑ y : H, |w y|

noncomputable def linfNormC {G : Type*} [Fintype G] [Nonempty G] (f : G → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun x : G => ‖f x‖

noncomputable def fourierTransform {G H : Type*} [Fintype G] (pair : H → G → ℂ) (f : G → ℂ) (y : H) : ℂ :=
  ∑ x : G, f x * pair y x

noncomputable def lShorthand (d : ℝ) : ℝ :=
  2 + (⌈Real.log (1 / d)⌉ : ℝ)

noncomputable def spectrumSet {G H : Type*} [Fintype G] [Fintype H] (pair : H → G → ℂ) (e : ℝ) (f : G → ℂ) : Finset H :=
  Finset.univ.filter fun y : H => e * l1normC f ≤ ‖fourierTransform pair f y‖

noncomputable def indicatorFinset {G : Type*} [DecidableEq G] (B : Finset G) : G → ℂ :=
  fun x : G => if x ∈ B then 1 else 0

def isCoveredBy {H : Type*} [AddCommGroup H] (S T : Finset H) (d : ℝ) : Prop :=
  ∃ L : Finset H, (L.card : ℝ) ≤ d ∧ ∀ y ∈ S, ∃ g1 ∈ T, ∃ g2 ∈ T, ∃ e : H → ℤ,
    (∀ z ∈ L, e z = -1 ∨ e z = 0 ∨ e z = 1) ∧ y = g1 - g2 + ∑ z ∈ L, e z • z

def claim_1 : Prop :=
  ∀ {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    [AddCommGroup H] [Fintype H] [DecidableEq H],
    ∀ (pair : H → G → ℂ) (B : Finset G) (f : G → ℂ) (eta eps : ℝ) (w : H → ℝ),
      (∀ x : G, x ∉ B → f x = 0) →
      (∀ y : H, 0 ≤ w y) →
      (∀ y : H, y ∉ spectrumSet pair eta f → w y = 0) →
      0 ≤ eta → eta ≤ 1 →
      0 ≤ eps →
      eps ≤ Real.exp (-8 * lShorthand eta * lShorthand (l1normC f / (linfNormC f * (B.card : ℝ)))) →
      ∃ D : Finset H, D ⊆ spectrumSet pair eta f ∧
        (2 : ℝ) ^ (-12 : ℤ) * eta * l1normR w ≤ ∑ y ∈ D, w y ∧
        isCoveredBy D (spectrumSet pair eps (indicatorFinset B))
          ((2 : ℝ) ^ (14 : ℤ) * lShorthand (l1normC f / (linfNormC f * (B.card : ℝ))) * eta⁻¹)

end Audit.A3491s14
