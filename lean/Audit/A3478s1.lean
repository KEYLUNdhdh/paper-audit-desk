import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s1

noncomputable def intervalFinset (x ω : ℝ) : Finset ℕ :=
  Finset.filter (fun n : ℕ => x / ω < (n : ℝ) ∧ (n : ℝ) ≤ x) (Finset.range (⌊x⌋₊ + 1))

noncomputable def totalWeight (x ω : ℝ) : ℝ :=
  ∑ n ∈ intervalFinset x ω, (1 : ℝ) / (n : ℝ)

noncomputable def expectC (x ω : ℝ) (f : ℤ → ℂ) : ℂ :=
  (∑ n ∈ intervalFinset x ω, f (n : ℤ) / (n : ℂ)) / ((totalWeight x ω : ℝ) : ℂ)

def indCongr (q : ℕ) (r : ℤ) (m : ℤ) : ℂ :=
  if m % (q : ℤ) = r % (q : ℤ) then 1 else 0

def indBool (b : Bool) : ℂ :=
  if b = true then 1 else 0

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ (Hplus : ℕ) (q : ℕ) (r : ℤ) (P : ℤ → Bool) (X : ℤ → ℂ) (C : ℝ),
      1 ≤ q →
      q ≤ Hplus →
      |r| ≤ (Hplus : ℤ) →
      (∀ m : ℤ, ‖X m‖ ≤ C) →
      ∃ A0 : ℝ, ∀ (A x ω : ℝ),
        A0 ≤ A →
        A ≤ ω →
        ω ≤ x →
        ω ≤ x / Real.log x →
        1 ≤ ω →
        1 < x →
        ‖expectC x ω (fun m : ℤ => indBool (P m) * indCongr q r m) -
            (1 : ℂ) / (q : ℂ) * expectC x ω (fun m : ℤ => indBool (P ((q : ℤ) * m + r)))‖ ≤ ε ∧
        ‖expectC x ω (fun m : ℤ => X m * indCongr q r m) -
            (1 : ℂ) / (q : ℂ) * expectC x ω (fun m : ℤ => X ((q : ℤ) * m + r))‖ ≤ ε

end Audit.A3478s1
