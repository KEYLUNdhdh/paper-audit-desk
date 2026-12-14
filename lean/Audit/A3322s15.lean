import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s15

def IsEdgeMetricGenerator {V E : Type*} (uEndpoint wEndpoint : E → V) (d : V → V → ℕ) (S : Finset V) : Prop :=
  ∀ e1 e2 : E, e1 ≠ e2 → ∃ s, s ∈ S ∧ min (d (uEndpoint e1) s) (d (wEndpoint e1) s) ≠ min (d (uEndpoint e2) s) (d (wEndpoint e2) s)

noncomputable def edim {V E : Type*} (uEndpoint wEndpoint : E → V) (d : V → V → ℕ) : ℕ :=
  sInf {k | ∃ S : Finset V, IsEdgeMetricGenerator uEndpoint wEndpoint d S ∧ S.card = k}

def Satisfiable {n : ℕ} (C : Finset (Finset (Fin n × Bool))) : Prop :=
  ∃ a : Fin n → Bool, ∀ cl ∈ C, ∃ l ∈ cl, a l.1 = l.2

def ConstructedGraph {V E : Type*} (uEndpoint wEndpoint : E → V) (d : V → V → ℕ) (n m r : ℕ) (C : Finset (Finset (Fin n × Bool))) : Prop :=
  r = 2 * m + n ∧ m = C.card ∧ (∀ e : E, uEndpoint e ≠ wEndpoint e) ∧ (∀ x y : V, x ≠ y → 0 < d x y)

def claim_1 : Prop :=
  ∀ {V E : Type*} [Fintype V] [Fintype E] (uEndpoint wEndpoint : E → V)
    (d : V → V → ℕ) (n m r : ℕ)
    (C : Finset (Finset (Fin n × Bool))),
    ConstructedGraph uEndpoint wEndpoint d n m r C →
    Satisfiable C →
    edim uEndpoint wEndpoint d = r

end Audit.A3322s15
