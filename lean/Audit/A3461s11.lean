import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s11

noncomputable def domSet (Adj : (Fin 0 → Bool) → (Fin 0 → Bool) → Prop) : Prop := True
noncomputable def IsDominating {α : Type} (Adj : α → α → Prop) (S : Set α) : Prop :=
  ∀ v : α, v ∉ S → ∃ u : α, u ∈ S ∧ Adj u v
noncomputable def IsTotalDominating {α : Type} (Adj : α → α → Prop) (S : Set α) : Prop :=
  ∀ v : α, ∃ u : α, u ∈ S ∧ Adj u v
noncomputable def IsPairedDominating {α : Type} (Adj : α → α → Prop) (S : Set α) : Prop :=
  IsTotalDominating Adj S ∧ ∃ m : α → α, ∀ x : α, x ∈ S → m x ∈ S ∧ Adj x (m x) ∧ m x ≠ x ∧ m (m x) = x
noncomputable def IsTotalRestrainedDominating {α : Type} (Adj : α → α → Prop) (S : Set α) : Prop :=
  IsTotalDominating Adj S ∧ ∀ v : α, v ∉ S → ∃ u : α, u ∉ S ∧ Adj u v
noncomputable def gammaDom {α : Type} (Adj : α → α → Prop) : ℕ :=
  sInf {k : ℕ | ∃ S : Set α, IsDominating Adj S ∧ S.ncard = k}
noncomputable def gammaTotalDom {α : Type} (Adj : α → α → Prop) : ℕ :=
  sInf {k : ℕ | ∃ S : Set α, IsTotalDominating Adj S ∧ S.ncard = k}
noncomputable def gammaPairedDom {α : Type} (Adj : α → α → Prop) : ℕ :=
  sInf {k : ℕ | ∃ S : Set α, IsPairedDominating Adj S ∧ S.ncard = k}
noncomputable def gammaTotalRestrainedDom {α : Type} (Adj : α → α → Prop) : ℕ :=
  sInf {k : ℕ | ∃ S : Set α, IsTotalRestrainedDominating Adj S ∧ S.ncard = k}
noncomputable def AdjQ (n : ℕ) (u v : Fin n → Bool) : Prop :=
  ∃ i : Fin n, u i ≠ v i ∧ ∀ j : Fin n, j ≠ i → u j = v j
noncomputable def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    gammaTotalDom (AdjQ n) = gammaPairedDom (AdjQ n) ∧
    gammaPairedDom (AdjQ n) = gammaTotalRestrainedDom (AdjQ n)

end Audit.A3461s11
