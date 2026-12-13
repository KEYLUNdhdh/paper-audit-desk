import Mathlib

set_option autoImplicit false

namespace Audit.A2765s5

def eCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  G.edgeFinset.card

def hasHamPath {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → Fin n, Function.Bijective f ∧
    ∀ i : Fin n, ∀ hi : i.val + 1 < n, G.Adj (f i) (f ⟨i.val + 1, hi⟩)

def hasHamCycle {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → Fin n, Function.Bijective f ∧
    (∀ i : Fin n, ∀ hi : i.val + 1 < n, G.Adj (f i) (f ⟨i.val + 1, hi⟩)) ∧
    ∀ hn : 0 < n, G.Adj (f ⟨n - 1, by omega⟩) (f ⟨0, hn⟩)

def isKn1K1 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ v : Fin n, (∀ u, u ≠ v → ¬ G.Adj v u) ∧
    ∀ u w, u ≠ v → w ≠ v → u ≠ w → G.Adj u w

def isKn1PlusE {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ a b : Fin n, a ≠ b ∧ (∀ u, u ≠ a → u ≠ b → ¬ G.Adj a u) ∧
    ∀ u w, u ≠ a → w ≠ a → u ≠ w → G.Adj u w

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), [DecidableRel G.Adj] →
    ((eCount G ≥ Nat.choose (n - 1) 2 →
      hasHamPath G ∨ isKn1K1 G) ∧
    (eCount G > Nat.choose (n - 1) 2 →
      hasHamCycle G ∨ isKn1PlusE G))

end Audit.A2765s5
