import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s16

noncomputable def eChar (z : ZMod 3) : ℂ :=
  if z = 0 then 1
  else if z = 1 then -1 / 2 + Complex.I * (Real.sqrt 3 / 2)
  else -1 / 2 - Complex.I * (Real.sqrt 3 / 2)

def dotProd {N : ℕ} (a x : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i, a i * x i

noncomputable def Ahat {N : ℕ} (A : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3) : ℂ :=
  (((3 : ℝ) ^ N : ℂ))⁻¹ * ∑ a ∈ A, eChar (dotProd a x)

def IsCapSet {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c → a + b + c ≠ 0

def IsLargeCapSet {N : ℕ} (A : Finset (Fin N → ZMod 3)) (ε ρ : ℝ) : Prop :=
  IsCapSet A ∧ (A.card : ℝ) = ρ * (3 : ℝ) ^ N ∧
    ∃ L : ℝ, 0 < L ∧ L * ((3 : ℝ) ^ N / (N : ℝ) ^ (1 + ε)) ≤ (A.card : ℝ)

def IsSpectrum {N : ℕ} (A : Finset (Fin N → ZMod 3)) (ρ : ℝ)
    (Δ : Finset (Fin N → ZMod 3)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Δ = Finset.univ.filter
    (fun x => x ≠ 0 ∧ c * ρ ^ 2 ≤ ‖Ahat A x‖)

def IsSymmetric {N : ℕ} (Δ' : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ x ∈ Δ', -x ∈ Δ'

def E4 {N : ℕ} (Δ' : Finset (Fin N → ZMod 3)) : ℕ :=
  ((Δ' ×ˢ Δ' ×ˢ Δ' ×ˢ Δ').filter
    (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2)).card

noncomputable def claim_1 : Prop :=
  ∀ (N : ℕ) (ε : ℝ), 0 < ε →
    ∀ (A : Finset (Fin N → ZMod 3)) (ρ : ℝ)
      (Δ Δ' : Finset (Fin N → ZMod 3)),
      IsLargeCapSet A ε ρ →
      IsSpectrum A ρ Δ →
      IsSymmetric Δ' →
      Δ' ⊆ Δ →
      (Δ.card : ℝ) / 2 ≤ (Δ'.card : ℝ) →
      ∃ C : ℝ, 0 < C ∧
        C * ((Δ.card : ℝ) ^ 4 / (N : ℝ) ^ (5 + 5 * ε)) ≤ (E4 Δ' : ℝ)

end Audit.A3490s16
