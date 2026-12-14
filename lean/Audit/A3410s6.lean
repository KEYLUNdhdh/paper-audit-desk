import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3410s6

structure SubData where
  vInt : ℕ
  edgeCount : ℕ
  vertexCount : ℕ
  distinguishedCount : ℕ

def InfraredFinite (d : ℝ) (S : Set SubData) : Prop :=
  ∀ g ∈ S, 0 < g.edgeCount → (d - 2) * (g.edgeCount : ℝ) > d * (g.vInt : ℝ)

def UltravioletFinite (d : ℝ) (S : Set SubData) : Prop :=
  ∀ g ∈ S, 0 < g.edgeCount → g.distinguishedCount ≤ 1 →
    (d - 2) * (g.edgeCount : ℝ) < d * ((g.vertexCount : ℝ) - 1)

def claim_1 : Prop :=
  ∀ (d lam : ℝ) (S : Set SubData) (convergent : Prop),
    d = 2 * lam + 2 →
    0 < lam →
    (convergent ↔ InfraredFinite d S ∧ UltravioletFinite d S)

end Audit.A3410s6
