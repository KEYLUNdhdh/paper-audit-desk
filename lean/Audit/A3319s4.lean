import Mathlib

set_option autoImplicit false

namespace Audit.A3319s4

def fVal (k ℓ : ℕ) : ℕ :=
  Nat.choose (k + ℓ - 4) (k - 2) + 1
def TransitiveColoring {N : ℕ} (c : Fin N → Fin N → Fin N → Bool) : Prop :=
  ∀ i1 i2 i3 i4 : Fin N, i1 < i2 → i2 < i3 → i3 < i4 →
    c i1 i2 i3 = c i2 i3 i4 → c i1 i2 i4 = c i1 i2 i3 ∧ c i1 i3 i4 = c i1 i2 i3
def RedClique {N : ℕ} (c : Fin N → Fin N → Fin N → Bool) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin N), S.card = k ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, a < b → b < d → c a b d = true
def BlueClique {N : ℕ} (c : Fin N → Fin N → Fin N → Bool) (ℓ : ℕ) : Prop :=
  ∃ S : Finset (Fin N), S.card = ℓ ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, a < b → b < d → c a b d = false
def ColoringThreshold (k ℓ N : ℕ) : Prop :=
  ∀ c : Fin N → Fin N → Fin N → Bool, TransitiveColoring c → RedClique c k ∨ BlueClique c ℓ
def claim_1 : Prop :=
  ∀ k ℓ : ℕ, IsLeast {N : ℕ | ColoringThreshold k ℓ N} (fVal k ℓ) ∧ fVal k ℓ = Nat.choose (k + ℓ - 4) (k - 2) + 1

end Audit.A3319s4
