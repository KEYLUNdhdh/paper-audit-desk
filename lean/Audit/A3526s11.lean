import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s11

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (l t : ℕ) (ht : 2 ≤ t) (hml : l * t ≤ Fintype.card V)
    (G : Finset (Finset V))
    (hG : ∀ A ∈ G, A.card = l)
    (i j : Fin t) (hij : i ≠ j),
    let m := Fintype.card V
    let α := (G.card : ℝ) / (Nat.choose m l : ℝ)
    let Matchings :=
      {B : Fin t → Finset V //
        (∀ r : Fin t, (B r).card = l) ∧
        (∀ r q : Fin t, r ≠ q → Disjoint (B r) (B q))}
    let p_i :=
      (Fintype.card {B : Matchings // (B.1 i) ∈ G} : ℝ) /
        (Fintype.card Matchings : ℝ)
    let p_j :=
      (Fintype.card {B : Matchings // (B.1 j) ∈ G} : ℝ) /
        (Fintype.card Matchings : ℝ)
    let p_ij :=
      (Fintype.card {B : Matchings //
        (B.1 i) ∈ G ∧ (B.1 j) ∈ G} : ℝ) /
        (Fintype.card Matchings : ℝ)
    |p_ij - α * α| ≤ α * (1 - α) / ((t : ℝ) - 1)

end Audit.A3526s11
