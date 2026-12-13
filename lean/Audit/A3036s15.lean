import Mathlib

set_option autoImplicit false

namespace Audit.A3036s15

def triCounts (N0 E0 : ℕ) : ℕ → ℕ × ℕ
  | 0 => (N0, E0)
  | n + 1 =>
      let p := triCounts N0 E0 n
      (p.1 + p.2, 3 * p.2)

def vertexCount (N0 E0 n : ℕ) : ℕ :=
  (triCounts N0 E0 n).1

def edgeCount (N0 E0 n : ℕ) : ℕ :=
  (triCounts N0 E0 n).2

def claim_1 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V), G.Connected →
    ∀ n : ℕ, 0 < n →
      vertexCount (Nat.card V) (Nat.card ↥G.edgeSet) n =
        vertexCount (Nat.card V) (Nat.card ↥G.edgeSet) (n - 1) +
          edgeCount (Nat.card V) (Nat.card ↥G.edgeSet) (n - 1)

end Audit.A3036s15
