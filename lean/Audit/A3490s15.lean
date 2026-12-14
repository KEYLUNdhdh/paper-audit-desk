import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s15

open Classical in
noncomputable def e3 : ZMod 3 → ℂ := fun t =>
  if t = 0 then 1
  else if t = 1 then ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  else ((-1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

noncomputable def dot3 {N : ℕ} (a x : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i, a i * x i

noncomputable def Ahat {N : ℕ} (A : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3) : ℂ :=
  ((3 : ℂ) ^ N)⁻¹ * ∑ a ∈ A, e3 (dot3 a x)

noncomputable def rhoOf {N : ℕ} (A : Finset (Fin N → ZMod 3)) : ℝ :=
  (A.card : ℝ) / ((3 : ℝ) ^ N)

noncomputable def NoStrongIncrements {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ V : Submodule (ZMod 3) (Fin N → ZMod 3),
    let d : ℕ := N - Module.finrank (ZMod 3) V
    (d : ℝ) ≤ (N : ℝ) / 2 →
    ((Set.ncard ((A : Set (Fin N → ZMod 3)) ∩ (V : Set (Fin N → ZMod 3))) : ℝ) /
      ((Set.ncard (V : Set (Fin N → ZMod 3)) : ℝ))) ≤
      rhoOf A + ((20 : ℝ) * (d : ℝ) * rhoOf A) / (N : ℝ)

noncomputable def Spectrum {N : ℕ} (c : ℝ) (A : Finset (Fin N → ZMod 3)) :
    Set (Fin N → ZMod 3) :=
  {x | x ≠ 0 ∧ c * (rhoOf A) ^ 2 ≤ ‖Ahat A x‖}

open Classical in
noncomputable def claim_1 : Prop :=
  ∀ (N : ℕ) (ε : ℝ), 0 < ε →
    ∀ A : Finset (Fin N → ZMod 3), NoStrongIncrements A →
      ∃ c C₁ C₂ : ℝ, 0 < c ∧ 0 < C₁ ∧ 0 < C₂ ∧
        ∀ W : Submodule (ZMod 3) (Fin N → ZMod 3),
          let d : ℕ := Module.finrank (ZMod 3) W
          (d : ℝ) ≤ (N : ℝ) / 2 →
          (((Spectrum c A ∩ (W : Set (Fin N → ZMod 3))).ncard : ℝ) ≤
            C₁ * (d : ℝ) * (N : ℝ) ^ (1 + 2 * ε)) ∧
          ((∑ w : Fin N → ZMod 3,
              if w ∈ W ∧ w ≠ 0 then ‖Ahat A w‖ ^ 2 else 0) ≤
            C₂ * (rhoOf A) ^ 2 * (d : ℝ) / (N : ℝ))

end Audit.A3490s15
