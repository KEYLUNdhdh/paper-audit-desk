import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s1

noncomputable def intervalSet (x ω : ℝ) : Finset ℕ :=
  Finset.filter (fun n : ℕ => x / ω < (n : ℝ) ∧ (n : ℝ) ≤ x) (Finset.range (⌊x⌋₊ + 1))

noncomputable def denomSum (x ω : ℝ) : ℝ :=
  ∑ n ∈ intervalSet x ω, (1 : ℝ) / (n : ℝ)

noncomputable def probInter (x ω : ℝ) (q : ℕ) (r : ℤ) (E : ℤ → Bool) : ℝ :=
  (∑ n ∈ intervalSet x ω, if E (n : ℤ) ∧ (n : ℤ) % (q : ℤ) = r % (q : ℤ) then (1 : ℝ) / (n : ℝ) else 0) / denomSum x ω

noncomputable def probShifted (x ω : ℝ) (q : ℕ) (r : ℤ) (E : ℤ → Bool) : ℝ :=
  (∑ n ∈ intervalSet x ω, if E ((q : ℤ) * (n : ℤ) + r) then (1 : ℝ) / (n : ℝ) else 0) / denomSum x ω

noncomputable def expectInter (x ω : ℝ) (q : ℕ) (r : ℤ) (Xv : ℤ → ℂ) : ℂ :=
  (∑ n ∈ intervalSet x ω, if (n : ℤ) % (q : ℤ) = r % (q : ℤ) then Xv (n : ℤ) / (n : ℂ) else 0) / (denomSum x ω : ℂ)

noncomputable def expectShifted (x ω : ℝ) (q : ℕ) (r : ℤ) (Xv : ℤ → ℂ) : ℂ :=
  (∑ n ∈ intervalSet x ω, Xv ((q : ℤ) * (n : ℤ) + r) / (n : ℂ)) / (denomSum x ω : ℂ)

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, 0 ≤ C →
    ∃ A0 : ℝ, ∀ (x ω A : ℝ) (Hplus q : ℕ) (r : ℤ) (E : ℤ → Bool) (Xv : ℤ → ℂ),
      A0 ≤ A →
      (Hplus : ℝ) ≤ A →
      A ≤ ω →
      ω ≤ x →
      0 < q →
      q ≤ Hplus →
      |(r : ℝ)| ≤ (Hplus : ℝ) →
      denomSum x ω ≠ 0 →
      (∀ z : ℤ, ‖Xv z‖ ≤ C) →
      |probInter x ω q r E - (1 : ℝ) / (q : ℝ) * probShifted x ω q r E| ≤ ε ∧
      ‖expectInter x ω q r Xv - (1 : ℂ) / (q : ℂ) * expectShifted x ω q r Xv‖ ≤ ε

end Audit.A3478s1
