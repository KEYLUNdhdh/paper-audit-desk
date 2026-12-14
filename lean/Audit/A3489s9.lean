import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s9

abbrev Fxd (N m i : ℕ) : Prop := i ≤ m ∨ N - m < i
abbrev FreeP (N m i : ℕ) : Prop := m < i ∧ i ≤ N - m
def Corr (N k : ℕ) (t : ℕ → ℤ) : ℤ := ∑ i ∈ Finset.Ico 1 (N + 1 - k), t i * t (i + k)
def CkFix (N m k : ℕ) (s : ℕ → ℤ) : ℤ := ∑ i ∈ Finset.Ico 1 (N + 1 - k), if Fxd N m i ∧ Fxd N m (i + k) then s i * s (i + k) else 0
def FkCount (N m k : ℕ) : ℕ := ((Finset.Ico 1 (N + 1 - k)).filter (fun i => ¬(Fxd N m i ∧ Fxd N m (i + k)))).card
def Bk (N k : ℕ) : ℤ := ((N - k) % 2 : ℤ)
def FreeComp (N m : ℕ) (s t : ℕ → ℤ) : Prop := (∀ i, 1 ≤ i → i ≤ N → t i = 1 ∨ t i = -1) ∧ (∀ i, 1 ≤ i → i ≤ N → Fxd N m i → t i = s i)
def claim_1 : Prop := ∀ N m k i : ℕ, ∀ s : ℕ → ℤ, (∀ j, 1 ≤ j → j ≤ N → s j = 1 ∨ s j = -1) → 1 ≤ k → k ≤ i → i + k ≤ N → FreeP N m i → Fxd N m (i - k) → Fxd N m (i + k) → s (i - k) * s i + s i * s (i + k) = s i * (s (i - k) + s (i + k)) ∧ (s (i - k) ≠ s (i + k) → s (i - k) * s i + s i * s (i + k) = 0 ∧ ∃ f2 : ℤ, f2 = (FkCount N m k : ℤ) - 2) ∧ (s (i - k) = s (i + k) → s (i - k) * s i + s i * s (i + k) = 2 ∨ s (i - k) * s i + s i * s (i + k) = -2) ∧ ((∀ j, FreeP N m j → k ≤ j → j + k ≤ N → Fxd N m (j - k) → Fxd N m (j + k) → s (j - k) ≠ s (j + k) ∨ s (j - k) = s (j + k)) → Even (FkCount N m k : ℤ)) ∧ (Even (CkFix N m k s) → CkFix N m k s % 4 ≠ (FkCount N m k : ℤ) % 4 → ∀ t, FreeComp N m s t → max (2 : ℤ) (|CkFix N m k s| - (FkCount N m k : ℤ)) ≤ |Corr N k t|)

end Audit.A3489s9
