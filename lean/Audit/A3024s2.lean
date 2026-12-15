import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3024s2

noncomputable def hPoint : Fin 7 → ℂ :=
  ![0, 1, (1 / 2 : ℂ) + (↑(Real.sqrt 3) / 2) * Complex.I,
    (-1 / 2 : ℂ) + (↑(Real.sqrt 3) / 2) * Complex.I, -1,
    (-1 / 2 : ℂ) - (↑(Real.sqrt 3) / 2) * Complex.I,
    (1 / 2 : ℂ) - (↑(Real.sqrt 3) / 2) * Complex.I]

def IsProperColouring (c : Fin 7 → Fin 4) : Prop :=
  ∀ i j : Fin 7, ‖hPoint i - hPoint j‖ = 1 → c i ≠ c j

def HasMonochromaticTriple (c : Fin 7 → Fin 4) : Prop :=
  ∃ i j k : Fin 7, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ c i = c j ∧ c j = c k

def EssentiallyEqual (c d : Fin 7 → Fin 4) : Prop :=
  ∃ σ : Equiv.Perm (Fin 7), ∃ φ : Equiv.Perm (Fin 4),
    σ 0 = 0 ∧
    (∀ i j : Fin 7, ‖hPoint (σ i) - hPoint (σ j)‖ = ‖hPoint i - hPoint j‖) ∧
    ∀ i : Fin 7, d i = φ (c (σ i))

def claim_1 : Prop :=
  ∃ c1 c2 c3 c4 : Fin 7 → Fin 4,
    IsProperColouring c1 ∧ IsProperColouring c2 ∧
    IsProperColouring c3 ∧ IsProperColouring c4 ∧
    HasMonochromaticTriple c1 ∧ HasMonochromaticTriple c2 ∧
    ¬ HasMonochromaticTriple c3 ∧ ¬ HasMonochromaticTriple c4 ∧
    ¬ EssentiallyEqual c1 c2 ∧ ¬ EssentiallyEqual c1 c3 ∧
    ¬ EssentiallyEqual c1 c4 ∧ ¬ EssentiallyEqual c2 c3 ∧
    ¬ EssentiallyEqual c2 c4 ∧ ¬ EssentiallyEqual c3 c4 ∧
    ∀ c : Fin 7 → Fin 4, IsProperColouring c →
      EssentiallyEqual c c1 ∨ EssentiallyEqual c c2 ∨
      EssentiallyEqual c c3 ∨ EssentiallyEqual c c4

end Audit.A3024s2
