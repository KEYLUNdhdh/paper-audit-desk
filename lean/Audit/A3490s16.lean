import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s16

noncomputable def dot3 {N : ℕ} (a x : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i, a i * x i
noncomputable def eChar (x : ZMod 3) : ℂ :=
  if x = 0 then 1
  else if x = 1 then (-(1 / 2 : ℂ) + ((Real.sqrt 3 : ℂ) / 2) * Complex.I)
  else (-(1 / 2 : ℂ) - ((Real.sqrt 3 : ℂ) / 2) * Complex.I)
noncomputable def hatA {N : ℕ} (A : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3) : ℂ :=
  (∑ a ∈ A, eChar (dot3 a x)) / ((3 : ℂ) ^ N)
noncomputable def isCapSet {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b + c = 0 → a = b ∨ b = c ∨ a = c
noncomputable def spectrum {N : ℕ} (A : Finset (Fin N → ZMod 3)) (ρ c : ℝ) :
    Finset (Fin N → ZMod 3) :=
  Finset.univ.filter (fun x => x ≠ 0 ∧ c * ρ ^ 2 ≤ ‖hatA A x‖)
noncomputable def quadCount {N : ℕ} (S : Finset (Fin N → ZMod 3)) : ℕ :=
  (Finset.univ.filter (fun q : (Fin N → ZMod 3) × (Fin N → ZMod 3) ×
      (Fin N → ZMod 3) × (Fin N → ZMod 3) =>
      q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
      q.1 + q.2.1 = q.2.2.1 + q.2.2.2)).card
noncomputable def claim_1 : Prop :=
  ∀ (N : ℕ) (ε ρ : ℝ) (A : Finset (Fin N → ZMod 3)),
    0 < ε → 0 < ρ → 0 < N →
    (A.card : ℝ) = ρ * (3 : ℝ) ^ N →
    (3 : ℝ) ^ N / (N : ℝ) ^ (1 + ε) < (A.card : ℝ) →
    isCapSet A →
    ∃ c : ℝ, 0 < c →
      ∀ (D Dp : Finset (Fin N → ZMod 3)),
        D = spectrum A ρ c →
        Dp ⊆ D →
        (∀ x ∈ Dp, -x ∈ Dp) →
        ((D.card : ℝ) / 2 ≤ (Dp.card : ℝ)) →
        ∃ C : ℝ, 0 < C ∧
          C * ((D.card : ℝ) ^ 4 / (N : ℝ) ^ (5 + 5 * ε)) ≤ (quadCount Dp : ℝ)

end Audit.A3490s16
