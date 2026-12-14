import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3790s20

def EdgeConnected (n : Nat) (E : Finset (Sym2 (Fin n))) : Prop :=
  ∀ u v : Fin n, (SimpleGraph.fromEdgeSet (↑E : Set (Sym2 (Fin n)))).Reachable u v

def IsSpanningTreeSet (n : Nat) (E S : Finset (Sym2 (Fin n))) : Prop :=
  S ⊆ E ∧ (∀ u v : Fin n, (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 (Fin n)))).Reachable u v) ∧ S.card + 1 = n

def ElectricalPotential (n : Nat) (E : Finset (Sym2 (Fin n))) (w : Sym2 (Fin n) → ℝ) (a b : Fin n) (pot : Fin n → ℝ) : Prop :=
  ∀ x : Fin n, (∑ y : Fin n, if Sym2.mk x y ∈ E then w (Sym2.mk x y) * (pot x - pot y) else 0) = (if x = b then 1 else if x = a then -1 else 0)

def claim_1 : Prop :=
  ∀ (n : Nat) (E : Finset (Sym2 (Fin n))) (w : Sym2 (Fin n) → ℝ),
    (∀ e ∈ E, 0 < w e) →
    EdgeConnected n E →
    ∀ (a b : Fin n), a ≠ b → Sym2.mk a b ∈ E →
    ∀ (trees : Finset (Finset (Sym2 (Fin n)))),
      (∀ S : Finset (Sym2 (Fin n)), S ∈ trees ↔ IsSpanningTreeSet n E S) →
      trees.Nonempty →
      ∀ R : ℝ,
        (∃ pot : Fin n → ℝ, ElectricalPotential n E w a b pot ∧ R = pot b - pot a) →
        R = ((trees.filter (fun S => Sym2.mk a b ∈ S)).card : ℝ) / (trees.card : ℝ)

end Audit.A3790s20
