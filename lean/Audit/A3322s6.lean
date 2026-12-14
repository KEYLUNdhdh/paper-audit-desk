import Mathlib

set_option autoImplicit false

namespace Audit.A3322s6

noncomputable def myEdgeDist {V : Type*} (G : SimpleGraph V) (v : V) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u w => min (G.dist v u) (G.dist v w), fun a b => min_comm _ _⟩ e

def IsEdgeMetricGenerator {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ e1 e2 : Sym2 V, e1 ∈ G.edgeSet → e2 ∈ G.edgeSet → e1 ≠ e2 →
    ∃ s ∈ S, myEdgeDist G s e1 ≠ myEdgeDist G s e2

noncomputable def edim {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsEdgeMetricGenerator G S}

def fanRel (n : ℕ) : Option (Fin n) → Option (Fin n) → Prop :=
  fun a b =>
    (a = none ∧ ∃ i : Fin n, b = some i) ∨
    (∃ i j : Fin n, a = some i ∧ b = some j ∧ i.val + 1 = j.val)

noncomputable def fanGraph (n : ℕ) : SimpleGraph (Option (Fin n)) :=
  SimpleGraph.fromRel (fanRel n)

def claim_1 : Prop :=
  (∀ n : ℕ, n = 1 ∨ n = 2 ∨ n = 3 → edim (fanGraph n) = n) ∧
  (∀ n : ℕ, n ≥ 4 → edim (fanGraph n) = n - 1)

end Audit.A3322s6
