import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s1

def lapQ {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℕ) : Matrix V V ℚ :=
  Matrix.diagonal (fun i => ∑ j, (w i j : ℚ)) - Matrix.of (fun i j => (w i j : ℚ))

def energyPair {V : Type} [Fintype V] (L : Matrix V V ℚ) (D E : V → ℤ) : ℚ :=
  ∑ i, ∑ j, (D i : ℚ) * L i j * (E j : ℚ)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (w : V → V → ℕ),
    (∀ i j, w i j = w j i) →
    (∀ i, w i i = 0) →
    (∀ i j, Relation.ReflTransGen (fun a b : V => w a b ≠ 0) i j) →
    ∀ (L : Matrix V V ℚ), lapQ w * L * lapQ w = lapQ w →
    ∀ (D : V → ℤ), (∑ v, D v) = 0 →
      0 ≤ energyPair L D D ∧ (energyPair L D D = 0 ↔ D = 0)

end Audit.A3560s1
