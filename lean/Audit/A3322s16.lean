import Mathlib

set_option autoImplicit false

namespace Audit.A3322s16

noncomputable def edgeDist {V : Type*} (G : SimpleGraph V) (e : V × V) (v : V) : ℕ := min (G.dist e.1 v) (G.dist e.2 v)
noncomputable def IsEdgeMetricGenerator {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop := ∀ e f : {p : V × V // G.Adj p.1 p.2}, e ≠ f → ∃ s ∈ S, edgeDist G e.1 s ≠ edgeDist G f.1 s
noncomputable def edimVal {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := sInf {k | ∃ S : Finset V, S.card = k ∧ IsEdgeMetricGenerator G S}
noncomputable def Satisfiable {n : ℕ} (C : Finset (Finset (Fin n × Bool))) : Prop := ∃ assign : Fin n → Bool, ∀ c ∈ C, ∃ lit ∈ c, assign lit.1 = lit.2
noncomputable def claim_1 : Prop := ∀ (n m r : ℕ) (C : Finset (Finset (Fin n × Bool))) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.Connected → C.card = m → (∀ c ∈ C, c.card = 3) → r = 2 * m + n → edimVal G = r → Satisfiable C

end Audit.A3322s16
