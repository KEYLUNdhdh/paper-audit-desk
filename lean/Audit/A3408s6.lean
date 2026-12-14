import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3408s6

noncomputable def D2val (f g : ℕ → ℂ) (X : ℝ) : ℝ :=
  ∑ p ∈ Finset.filter Nat.Prime (Finset.range (⌊X⌋₊ + 1)), (1 - (f p * star (g p)).re) / (p : ℝ)
noncomputable def Ddistval (f g : ℕ → ℂ) (X : ℝ) : ℝ :=
  (D2val f g X) ^ ((1 : ℝ) / 2)
noncomputable def Mval (f : ℕ → ℂ) (X : ℝ) : ℝ :=
  ⨅ t ∈ Set.Icc (-X) X, (Ddistval f (fun n => Complex.exp (Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))) X) ^ 2
noncomputable def IsOneBddMult (f : ℕ → ℂ) : Prop :=
  (∀ n, ‖f n‖ ≤ 1) ∧ f 1 = 1 ∧ ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n
noncomputable def Fval (f : ℕ → ℂ) (Sset : Set ℕ) (X t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊2 * X⌋₊ + 1), if X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X then Set.indicator Sset f n / (n : ℂ) ^ ((1 : ℂ) + Complex.I * (t : ℂ)) else 0
def claim_1 : Prop :=
  ∀ f : ℕ → ℂ, IsOneBddMult f → ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → η < 1 / 6 →
    ∀ X X0 : ℝ, ∀ Pj Qj : ℕ → ℝ, ∀ J : ℕ, ∀ Sset : Set ℕ,
      Real.sqrt X ≤ X0 → X0 ≤ X →
      (∀ n : ℕ, n ∈ Sset ↔ (X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j → j ≤ J →
        ∃ p : ℕ, Nat.Prime p ∧ Pj j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Qj j ∧ p ∣ n)) →
      Qj 1 ≤ Real.exp (Real.sqrt (Real.log X0)) →
      (∀ j : ℕ, 2 ≤ j → Real.log (Real.log (Qj j)) / (Real.log (Pj (j - 1)) - 1) ≤ η / (4 * (j : ℝ) ^ 2)) →
      (∀ j : ℕ, 2 ≤ j → 8 * Real.log (Qj (j - 1)) + 16 * Real.log (j : ℝ) ≤ η / (j : ℝ) ^ 2 * Real.log (Pj j)) →
      (Qj J ≤ Real.exp ((Real.log X0) ^ ((1 : ℝ) / 2)) ∧ ∀ j : ℕ, Qj j ≤ Real.exp ((Real.log X0) ^ ((1 : ℝ) / 2)) → j ≤ J) →
      ∀ T : ℝ, 1 ≤ T →
        (∫ t in (-T)..T, ‖Fval f Sset X t‖ ^ 2) ≤
          C * ((T / (X / Qj 1) + 1) * ((Real.log (Qj 1)) ^ ((1 : ℝ) / 3) / (Pj 1) ^ ((1 : ℝ) / 6 - η) + Mval f X / Real.exp (Mval f X) + 1 / (Real.log X) ^ ((1 : ℝ) / 50)))

end Audit.A3408s6
