import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s18

def claim_1 : Prop :=
  ∀ (n : Nat) (V : Type) [Fintype V],
    Fintype.card V = n →
    n ≥ 2 →
    Even n →
    ∀ (G : Fin (n / 2) → SimpleGraph V),
      (∀ (i : Fin (n / 2)) (v : V), n / 2 ≤ Nat.card {u // (G i).Adj v u}) →
      ∃ (E : Finset (Sym2 V)) (φ : Sym2 V → Fin (n / 2)),
        E.card = n / 2 - 1 ∧
        (∀ e₁ ∈ E, ∀ e₂ ∈ E, φ e₁ = φ e₂ → e₁ = e₂) ∧
        (∀ e ∈ E, ∃ a b : V, a ≠ b ∧ e = s(a, b) ∧ (G (φ e)).Adj a b) ∧
        (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ x : V, x ∈ e₁ → x ∉ e₂)

end Audit.A2897s18
