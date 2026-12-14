import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1703s1

def deg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Nat :=
  (Finset.univ.filter (fun u => G.Adj v u)).card

def IsInducedMatching {V : Type} [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, ∃ a b, e = Sym2.mk a b ∧ G.Adj a b) ∧
  (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ a b c d, e = Sym2.mk a b → f = Sym2.mk c d →
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d)

def IsMaximumInducedMatching {V : Type} [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  IsInducedMatching G M ∧ ∀ N : Finset (Sym2 V), IsInducedMatching G N → N.card ≤ M.card

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v u₁ u₂ : V),
    deg G v = 2 →
    G.Adj v u₁ →
    G.Adj v u₂ →
    G.Adj u₁ u₂ →
    ((∃ M : Finset (Sym2 V), IsMaximumInducedMatching G M ∧
      ((Sym2.mk v u₁ ∈ M ∨ Sym2.mk v u₂ ∈ M) ∨
       (∀ a b, Sym2.mk a b ∈ M → a ≠ v ∧ a ≠ u₁ ∧ a ≠ u₂ ∧ b ≠ v ∧ b ≠ u₁ ∧ b ≠ u₂))) ∧
     ((3 ≤ deg G u₁ ∨ 3 ≤ deg G u₂) →
      ∃ M : Finset (Sym2 V), IsMaximumInducedMatching G M ∧
        (Sym2.mk v u₁ ∈ M ∨ Sym2.mk v u₂ ∈ M)))

end Audit.A1703s1
