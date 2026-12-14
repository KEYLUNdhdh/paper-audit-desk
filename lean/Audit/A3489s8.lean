import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s8

abbrev Fxd (N m i : ℕ) : Prop := i ≤ m ∨ N - m < i
def Corr (N k : ℕ) (t : ℕ → ℤ) : ℤ := ∑ i ∈ Finset.Ico 1 (N + 1 - k), t i * t (i + k)
def CkFix (N m k : ℕ) (s : ℕ → ℤ) : ℤ := ∑ i ∈ Finset.Ico 1 (N + 1 - k), if Fxd N m i ∧ Fxd N m (i + k) then s i * s (i + k) else 0
def FkCount (N m k : ℕ) : ℕ := ((Finset.Ico 1 (N + 1 - k)).filter (fun i => ¬(Fxd N m i ∧ Fxd N m (i + k)))).card
def FkFormula (N m k : ℕ) : ℤ := ((N : ℤ) - k) - 2 * max ((m : ℤ) - k) 0 - max ((k : ℤ) - N + 2 * m) 0
def Bk (N k : ℕ) : ℤ := ((N - k) % 2 : ℤ)
def FreeComp (N m : ℕ) (s t : ℕ → ℤ) : Prop := (∀ i, 1 ≤ i → i ≤ N → t i = 1 ∨ t i = -1) ∧ (∀ i, 1 ≤ i → i ≤ N → Fxd N m i → t i = s i)
def claim_1 : Prop := ∀ N m k : ℕ, ∀ s : ℕ → ℤ, (∀ i, 1 ≤ i → i ≤ N → s i = 1 ∨ s i = -1) → 1 ≤ k → k < N → (FkCount N m k : ℤ) = FkFormula N m k ∧ (∀ t, FreeComp N m s t → max (Bk N k) (|CkFix N m k s| - FkFormula N m k) ≤ |Corr N k t|) ∧ (∃ mk : ℕ, (∀ t, FreeComp N m s t → mk ≤ (Corr N k t).natAbs) ∧ (∃ t, FreeComp N m s t ∧ mk = (Corr N k t).natAbs) ∧ max (Bk N k) (|CkFix N m k s| - FkFormula N m k) ≤ (mk : ℤ)) ∧ (k ≥ N - m → CkFix N m k s = Corr N k s)

end Audit.A3489s8
