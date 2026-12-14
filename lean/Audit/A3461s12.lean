import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s12

noncomputable def IsTotalDominating {α : Type} (Adj : α → α → Prop) (S : Set α) : Prop :=
  ∀ v : α, ∃ u : α, u ∈ S ∧ Adj u v
noncomputable def gammaTotalDom {α : Type} (Adj : α → α → Prop) : ℕ :=
  sInf {k : ℕ | ∃ S : Set α, IsTotalDominating Adj S ∧ S.ncard = k}
noncomputable def prismAdj {V : Type} (Adj : V → V → Prop) (p q : V × Bool) : Prop :=
  (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.2 = q.2 ∧ Adj p.1 q.1)
noncomputable def prismColor {V : Type} (c : V → Bool) (p : V × Bool) : Bool :=
  c p.1 != p.2
noncomputable def tauHX {V : Type} (Adj : V → V → Prop) (c : V → Bool) : ℕ :=
  sInf {k : ℕ | ∃ S : Set (V × Bool),
    (∀ p : V × Bool, p ∈ S → prismColor c p = false) ∧
    (∀ w : V × Bool, prismColor c w = true → ∃ t : V × Bool, t ∈ S ∧ prismAdj Adj w t) ∧
    S.ncard = k}
noncomputable def claim_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (Adj : V → V → Prop) (c : V → Bool),
    (∀ u v : V, Adj u v → Adj v u) →
    (∀ u : V, ¬ Adj u u) →
    (∀ u v : V, Adj u v → c u ≠ c v) →
    (∀ u v : V, Relation.ReflTransGen Adj u v) →
    2 ≤ Nat.card V →
    gammaTotalDom (prismAdj Adj) = 2 * tauHX Adj c

end Audit.A3461s12
