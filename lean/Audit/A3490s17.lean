import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s17

noncomputable def e3 (t : ZMod 3) : ℂ :=
  if t = 0 then 1
  else if t = 1 then ⟨-1 / 2, Real.sqrt 3 / 2⟩
  else ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩

def dot3 {N : ℕ} (a x : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i, a i * x i

noncomputable def fourierHat {N : ℕ} (A : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3) : ℂ :=
  ((3 : ℂ) ^ N)⁻¹ * ∑ a ∈ A, e3 (dot3 a x)

noncomputable def rhoDen {N : ℕ} (A : Finset (Fin N → ZMod 3)) : ℝ :=
  (A.card : ℝ) / (3 : ℝ) ^ N

noncomputable def IsCapSet {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b + c = 0 → a = b ∨ b = c ∨ a = c

noncomputable def IsLargeCapSet {N : ℕ} (ε : ℝ) (A : Finset (Fin N → ZMod 3)) : Prop :=
  IsCapSet A ∧ (3 : ℝ) ^ N / (N : ℝ) ^ (1 + ε) < (A.card : ℝ)

noncomputable def NoStrongIncrements (N : ℕ) (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ V : Submodule (ZMod 3) (Fin N → ZMod 3),
    let d : ℕ := N - Module.finrank (ZMod 3) ↥V
    (d : ℝ) ≤ (N : ℝ) / 2 →
    (Nat.card {a : Fin N → ZMod 3 // a ∈ A ∧ a ∈ V} : ℝ) / (Nat.card ↥V : ℝ) ≤
      rhoDen A + 20 * (d : ℝ) * rhoDen A / (N : ℝ)

noncomputable def IsSpectrum {N : ℕ} (A Δ : Finset (Fin N → ZMod 3)) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ x : Fin N → ZMod 3, x ∈ Δ ↔ x ≠ 0 ∧ c * (rhoDen A) ^ 2 ≤ ‖fourierHat A x‖

noncomputable def E8count {N : ℕ} (Δ : Finset (Fin N → ZMod 3)) : ℕ :=
  (Finset.univ.filter (fun t : Fin 8 → (Fin N → ZMod 3) =>
    (∀ i, t i ∈ Δ) ∧
    t 0 + t 1 + t 2 + t 3 = t 4 + t 5 + t 6 + t 7)).card

noncomputable def IsAdditivelySmoothing (N : ℕ) (ε : ℝ) (Δ : Finset (Fin N → ZMod 3)) : Prop :=
  ∃ σ : ℝ, 30 * ε < σ ∧ ∃ C : ℝ, 0 < C ∧
    C * (N : ℝ) ^ (15 + σ) ≤ (E8count Δ : ℝ)

noncomputable def claim_1 : Prop :=
  ∀ (N : ℕ) (ε : ℝ), 0 < ε →
    ∀ (A Δ : Finset (Fin N → ZMod 3)),
      IsLargeCapSet ε A →
      NoStrongIncrements N A →
      IsSpectrum A Δ →
      ¬ IsAdditivelySmoothing N ε Δ

end Audit.A3490s17
