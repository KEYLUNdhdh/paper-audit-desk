import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1892s2

noncomputable def degOf {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card { w // G.Adj v w }

noncomputable def prod1c {V : Type*} [Fintype V] (G : SimpleGraph V) (c : ℝ) : ℝ :=
  ∏ v, (degOf G v : ℝ) ^ c

def IsKStar {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ u v : Fin n, u ≠ v → (G.Adj u v ↔ u.val < k ∨ v.val < k)

def claim_1 : Prop :=
  ∀ (n k : ℕ) (c : ℝ) (G : SimpleGraph (Fin n)),
    0 < k → n ≥ k + 1 → 0 < c → G.Connected → IsKStar G k →
      prod1c G c = ((n - k : ℕ) : ℝ) ^ (c * (k : ℝ)) * (k : ℝ) ^ (c * ((n - k : ℕ) : ℝ))

end Audit.A1892s2
