import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s18

noncomputable def e3 : ZMod 3 → ℂ := fun t => if t = 0 then 1 else if t = 1 then (-1 / 2 + (Real.sqrt 3 / 2) * Complex.I) else (-1 / 2 - (Real.sqrt 3 / 2) * Complex.I)

def dot3 {N : ℕ} (a x : Fin N → ZMod 3) : ZMod 3 := ∑ i, a i * x i

noncomputable def Ahat {N : ℕ} (A : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3) : ℂ := ((3 : ℂ) ^ N)⁻¹ * ∑ a ∈ A, e3 (dot3 a x)

noncomputable def spectrum {N : ℕ} (A : Finset (Fin N → ZMod 3)) (ρ c : ℝ) : Finset (Fin N → ZMod 3) := by
  classical
  exact Finset.univ.filter (fun x => x ≠ 0 ∧ c * ρ ^ 2 ≤ ‖Ahat A x‖)

def IsCap {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c → a + b + c ≠ 0

noncomputable def interCard {N : ℕ} (A : Finset (Fin N → ZMod 3)) (V : Submodule (ZMod 3) (Fin N → ZMod 3)) : ℕ := by
  classical
  exact (A.filter (fun a => a ∈ V)).card

noncomputable def NoStrongIncrements {N : ℕ} (A : Finset (Fin N → ZMod 3)) (ρ : ℝ) : Prop :=
  ∀ V : Submodule (ZMod 3) (Fin N → ZMod 3),
    let d := N - Module.finrank (ZMod 3) V
    (d : ℝ) ≤ (N : ℝ) / 2 →
    ((interCard A V : ℝ) / (Nat.card V : ℝ)) ≤ ρ + 20 * d * ρ / N

noncomputable def nullity {N : ℕ} (S : Finset (Fin N → ZMod 3)) : ℕ :=
  S.card - Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (S : Set (Fin N → ZMod 3)))

noncomputable def probNullityAtLeast {N : ℕ} (Δ : Finset (Fin N → ZMod 3)) (d k : ℕ) : ℝ := by
  classical
  let total := (Δ.powersetCard d).card
  let good := ((Δ.powersetCard d).filter (fun S => k ≤ nullity S)).card
  exact (good : ℝ) / (total : ℝ)

def claim_1 : Prop :=
  ∀ (N : ℕ) (ε ρ c : ℝ) (A : Finset (Fin N → ZMod 3)) (d k : ℕ),
    0 < N →
    0 < ε →
    0 < c →
    0 ≤ ρ →
    ρ ≤ 1 →
    (A.card : ℝ) = ρ * (3 : ℝ) ^ N →
    (3 : ℝ) ^ N / (N : ℝ) ^ (1 + ε) < (A.card : ℝ) →
    IsCap A →
    NoStrongIncrements A ρ →
    (d : ℝ) ≤ (N : ℝ) ^ (1 - ε) →
    d ≤ (spectrum A ρ c).card →
    k ≤ d →
    ∃ C : ℝ, 0 ≤ C ∧ probNullityAtLeast (spectrum A ρ c) d k ≤ C * (((2 : ℝ) ^ k)⁻¹)

end Audit.A3490s18
