import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s8

noncomputable def eChar (x : ZMod 3) : ℂ :=
  if x = 0 then 1
  else if x = 1 then (-(1 / 2 : ℂ)) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  else (-(1 / 2 : ℂ)) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

def dotZMod3 {N : ℕ} (a x : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i, a i * x i

noncomputable def hatA {N : ℕ} (A : Set (Fin N → ZMod 3)) (x : Fin N → ZMod 3) : ℂ :=
  ((3 : ℂ) ^ N)⁻¹ * ∑ a, Set.indicator A (fun a => eChar (dotZMod3 a x)) a

def isCapSet {N : ℕ} (A : Set (Fin N → ZMod 3)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b + c = 0 → ¬ (a ≠ b ∧ b ≠ c ∧ a ≠ c)

noncomputable def densityRho {N : ℕ} (A : Set (Fin N → ZMod 3)) : ℝ :=
  (A.ncard : ℝ) / (3 : ℝ) ^ N

noncomputable def hasNoStrongIncrements {N : ℕ} (A : Set (Fin N → ZMod 3)) : Prop :=
  ∀ V : Submodule (ZMod 3) (Fin N → ZMod 3),
    ((N : ℝ) - (Module.finrank (ZMod 3) V : ℝ)) ≤ (N : ℝ) / 2 →
    ((A ∩ (V : Set (Fin N → ZMod 3))).ncard : ℝ) / ((V : Set (Fin N → ZMod 3)).ncard : ℝ) ≤
      densityRho A + 20 * ((N : ℝ) - (Module.finrank (ZMod 3) V : ℝ)) * densityRho A / (N : ℝ)

noncomputable def isSpectrum {N : ℕ} (A Δ : Set (Fin N → ZMod 3)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Δ = {x | x ≠ 0 ∧ c * (densityRho A) ^ 2 ≤ ‖hatA A x‖}

def claim_1 : Prop :=
  ∀ (N : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    ∀ (A Δ : Set (Fin N → ZMod 3)),
      isCapSet A →
      hasNoStrongIncrements A →
      (3 : ℝ) ^ N / (N : ℝ) ^ (1 + ε) < (A.ncard : ℝ) →
      isSpectrum A Δ →
      ∃ f : ℝ → ℝ,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) ∧
        Filter.Tendsto f (nhdsWithin 0 (Set.Icc (0 : ℝ) 1)) (nhds 0) ∧
        ∃ (H : Submodule (ZMod 3) (Fin N → ZMod 3)) (Λ : Set (Fin N → ZMod 3)),
          (Module.finrank (ZMod 3) H : ℝ) = (N : ℝ) ^ (f ε) ∧
          (Λ.ncard : ℝ) = (N : ℝ) ^ (2 - f ε) ∧
          ∃ (Hlam : (Fin N → ZMod 3) → Set (Fin N → ZMod 3)),
            (∀ lam ∈ Λ, Hlam lam ⊆ (H : Set (Fin N → ZMod 3))) ∧
            (∃ C : ℝ, 0 < C ∧ ∀ lam ∈ Λ, C * (N : ℝ) ^ (1 - f ε) ≤ ((Hlam lam).ncard : ℝ)) ∧
            Set.PairwiseDisjoint Λ (fun lam => (fun h => lam + h) '' Hlam lam) ∧
            (∀ lam ∈ Λ, (fun h => lam + h) '' Hlam lam ⊆ Δ) ∧
            ∀ W : Submodule (ZMod 3) (Fin N → ZMod 3),
              ((Λ ∩ (W : Set (Fin N → ZMod 3))).ncard : ℝ) ≤
                (Module.finrank (ZMod 3) W : ℝ) * (N : ℝ) ^ (f ε)

end Audit.A3490s8
