import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s3

open Classical
def Indep {V : Type} (Adj : V → V → Prop) (I : Finset V) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y
def DCAdj {V : Type} (G : SimpleGraph V) (x y : V × Fin 2) : Prop :=
  x.2 ≠ y.2 ∧ G.Adj x.1 y.1
def IndepFrom {V : Type} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b
def RegCount {V : Type} [Fintype V] [DecidableEq V] (Adj : V → V → Prop) (d : ℕ) : Prop :=
  ∀ v, (Finset.univ.filter (Adj v)).card = d
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ),
    (∀ x y : V × Fin 2, DCAdj G x y ↔ x.2 ≠ y.2 ∧ G.Adj x.1 y.1) ∧
    (∀ I : Finset (V × Fin 2), Indep (DCAdj G) I →
      IndepFrom G ((I.filter (fun x => x.2 = 0)).image Prod.fst)
        ((I.filter (fun x => x.2 = 1)).image Prod.fst)) ∧
    (∀ A B : Finset V, IndepFrom G A B →
      Indep (DCAdj G) ((A.image (fun a => (a, 0))) ∪ (B.image (fun b => (b, 1)))) ∧
      (((A.image (fun a => (a, 0))) ∪ (B.image (fun b => (b, 1)))).filter (fun x => x.2 = 0)).image Prod.fst = A ∧
      (((A.image (fun a => (a, 0))) ∪ (B.image (fun b => (b, 1)))).filter (fun x => x.2 = 1)).image Prod.fst = B) ∧
    (RegCount (fun v w => G.Adj v w) d → RegCount (DCAdj G) d)

end Audit.A3613s3
