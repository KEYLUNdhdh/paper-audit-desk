import Mathlib

set_option autoImplicit false

namespace Audit.A3024s3

def ProperG {V : Type} (adj : V → V → Prop) (c : V → Fin 4) : Prop :=
  ∀ i j : V, adj i j → c i ≠ c j
def MonoIn {V : Type} (s : Finset V) (c : V → Fin 4) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, ∃ d ∈ s, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ c a = c b ∧ c b = c d
def EssEqIgn {V : Type} (black : Finset V) (c d : V → Fin 4) : Prop :=
  ∃ e : Equiv.Perm V, ∃ σ : Equiv.Perm (Fin 4),
    ∀ v : V, v ∉ black → d (e v) = σ (c v)
def claim_1 : Prop :=
  ∃ (adj : Fin 31 → Fin 31 → Prop) (copies : Fin 13 → Finset (Fin 31))
    (black : Finset (Fin 31)) (rep : Fin 6 → (Fin 31 → Fin 4)),
    (∀ k : Fin 13, (copies k).card = 7) ∧
    (∀ i : Fin 6, ProperG adj (rep i)) ∧
    (∀ i : Fin 6, ∀ k : Fin 13, ¬ MonoIn (copies k) (rep i)) ∧
    (∀ c : Fin 31 → Fin 4, ProperG adj c →
      (∀ k : Fin 13, ¬ MonoIn (copies k) c) →
      ∃ i : Fin 6, EssEqIgn black c (rep i)) ∧
    (∀ i j : Fin 6, i ≠ j → ¬ EssEqIgn black (rep i) (rep j))

end Audit.A3024s3
