import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2866s3

noncomputable def nbrSet {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  @Finset.filter V (fun x => G.Adj v x) (fun x => Classical.propDecidable (G.Adj v x)) Finset.univ

noncomputable def commonNbrSet {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (W : Finset V) : Finset V :=
  @Finset.filter V (fun x => ∀ w ∈ W, G.Adj w x) (fun x => Classical.propDecidable (∀ w ∈ W, G.Adj w x)) Finset.univ

def isCliqueF {V : Type} (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y

def targetClique {V : Type} [DecidableEq V] (G : SimpleGraph V) (R P X C : Finset V) : Prop :=
  isCliqueF G C ∧ R ⊆ C ∧ C ⊆ R ∪ P ∧ Disjoint C X ∧
    ∀ w ∈ R ∪ P ∪ X, w ∉ C → ¬ ∀ v ∈ C, G.Adj v w

noncomputable def pickPivot {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (P X : Finset V) : Option V :=
  match (P ∪ X).toList with
  | [] => none
  | u :: rest =>
      some (rest.foldl (fun best v => if (P ∩ nbrSet G v).card > (P ∩ nbrSet G best).card then v else best) u)

noncomputable def bkLoop {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (step : Finset V → Finset V → Finset V → List (Finset V))
    (candidates : List V) (P R X : Finset V) : List (Finset V) :=
  match candidates with
  | [] => []
  | v :: rest =>
      step (P ∩ nbrSet G v) (insert v R) (X ∩ nbrSet G v) ++
        bkLoop G step rest (P \ {v}) R (insert v X)

noncomputable def bkPivotFuel {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Nat → Finset V → Finset V → Finset V → List (Finset V)
  | 0, _, _, _ => []
  | Nat.succ fuel, P, R, X =>
      if P ∪ X = ∅ then [R]
      else
        match pickPivot G P X with
        | none => []
        | some u => bkLoop G (bkPivotFuel G fuel) (P \ nbrSet G u).toList P R X

noncomputable def bkPivot {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (P R X : Finset V) : List (Finset V) :=
  bkPivotFuel G (P.card + 1) P R X

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (R P X : Finset V),
    Disjoint R P → Disjoint R X → Disjoint P X →
    isCliqueF G R → P ∪ X = commonNbrSet G R →
    (bkPivot G P R X).Nodup ∧
      ∀ C : Finset V, C ∈ bkPivot G P R X ↔ targetClique G R P X C

end Audit.A2866s3
