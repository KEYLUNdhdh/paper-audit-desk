import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s4

abbrev Fxd (N m i : ℕ) : Prop := i ≤ m ∨ N - m < i
abbrev FreeP (N m i : ℕ) : Prop := m < i ∧ i ≤ N - m
def Corr (N k : ℕ) (t : ℕ → ℤ) : ℤ := ∑ i ∈ Finset.Ico 1 (N + 1 - k), t i * t (i + k)
def EnergyNat (N : ℕ) (t : ℕ → ℤ) : ℕ := ∑ k ∈ Finset.Ico 1 N, (Corr N k t).natAbs ^ 2
def FreeComp (N m : ℕ) (s t : ℕ → ℤ) : Prop := (∀ i, 1 ≤ i → i ≤ N → t i = 1 ∨ t i = -1) ∧ (∀ i, 1 ≤ i → i ≤ N → Fxd N m i → t i = s i)
def claim_1 : Prop := ∀ N m : ℕ, ∀ s : ℕ → ℤ, (∀ i, 1 ≤ i → i ≤ N → s i = 1 ∨ s i = -1) → ∃ Emin Estar : ℕ, ∃ mk : ℕ → ℕ, (∀ t, FreeComp N m s t → Emin ≤ EnergyNat N t) ∧ (∃ t, FreeComp N m s t ∧ EnergyNat N t = Emin) ∧ (∀ k, 1 ≤ k → k < N → (∀ t, FreeComp N m s t → mk k ≤ (Corr N k t).natAbs) ∧ (∃ t, FreeComp N m s t ∧ mk k = (Corr N k t).natAbs)) ∧ Estar = ∑ k ∈ Finset.Ico 1 N, mk k ^ 2 ∧ Estar ≤ Emin

end Audit.A3489s4
