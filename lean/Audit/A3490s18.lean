import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s18

noncomputable def eChar (t : ZMod 3) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) / 3)

def dot3 {N : ℕ} (a x : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i, a i * x i

noncomputable def fourierHat {N : ℕ} (A : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3) : ℂ :=
  (1 / (3 ^ N : ℂ)) * ∑ a ∈ A, eChar (dot3 a x)

noncomputable def densityRho {N : ℕ} (A : Finset (Fin N → ZMod 3)) : ℝ :=
  (A.card : ℝ) / (3 ^ N : ℝ)

def IsCapSet {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ¬ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a + b + c = 0

noncomputable def NoStrongIncrements {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ V : Submodule (ZMod 3) (Fin N → ZMod 3),
    let d := Module.finrank (ZMod 3) ((Fin N → ZMod 3) ⧸ V)
    (d : ℝ) ≤ (N : ℝ) / 2 →
      ((@Finset.filter (Fin N → ZMod 3) (fun a => a ∈ V) (fun a => Classical.propDecidable _) A).card : ℝ) / (Nat.card ↥V : ℝ) ≤
        densityRho A + 20 * (d : ℝ) * densityRho A / (N : ℝ)

def IsSpectrum {N : ℕ} (A Δ : Finset (Fin N → ZMod 3)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x : Fin N → ZMod 3,
    x ∈ Δ ↔ x ≠ 0 ∧ c * (densityRho A) ^ 2 ≤ ‖fourierHat A x‖

def NullityAtLeast {N : ℕ} (S : Finset (Fin N → ZMod 3)) (d k : ℕ) : Prop :=
  Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (S : Set (Fin N → ZMod 3))) ≤ d - k

noncomputable def probNullityAtLeast {N : ℕ} (Δ : Finset (Fin N → ZMod 3)) (d k : ℕ) : ℝ :=
  let total := (Δ.powersetCard d).card
  if total = 0 then 0
  else ((@Finset.filter (Finset (Fin N → ZMod 3)) (fun S => NullityAtLeast S d k) (fun S => Classical.propDecidable _) (Δ.powersetCard d)).card : ℝ) / (total : ℝ)

def claim_1 : Prop :=
  ∀ (N : ℕ) (ε : ℝ) (A Δ : Finset (Fin N → ZMod 3)),
    0 < ε →
    0 < N →
    IsCapSet A →
    NoStrongIncrements A →
    (3 ^ N : ℝ) / (N : ℝ) ^ (1 + ε) ≤ (A.card : ℝ) →
    IsSpectrum A Δ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d k : ℕ,
      (d : ℝ) ≤ (N : ℝ) ^ (1 - ε) →
      d ≤ Δ.card →
      k ≤ d →
      probNullityAtLeast Δ d k ≤ C * (1 / 2 : ℝ) ^ k

end Audit.A3490s18
