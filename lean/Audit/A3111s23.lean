import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s23

open Classical in
noncomputable def degreeNat {n : Nat} (G : SimpleGraph (Fin n)) (i : Fin n) : Nat :=
  (Finset.univ.filter (fun j => G.Adj i j)).card

open Classical in
noncomputable def signlessLaplacian {n : Nat} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.diagonal (fun i => (degreeNat G i : ℤ)) + G.adjMatrix ℤ

open Classical in
noncomputable def edgeCount {n : Nat} (G : SimpleGraph (Fin n)) : Nat :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2)).card

def HasOddCycle {n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ v : Fin n, ∃ w : G.Walk v v,
    w.IsTrail ∧ Odd w.length ∧ 3 ≤ w.length ∧ w.support.tail.Nodup

def IsOddUnicyclic {n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ edgeCount G = n ∧ HasOddCycle G

open Classical in
noncomputable def oc {n : Nat} (G : SimpleGraph (Fin n)) : Nat :=
  (Finset.univ.filter (fun S : Finset (Sym2 (Fin n)) =>
    Odd S.card ∧ 3 ≤ S.card ∧
    (∀ x y : Fin n, Sym2.mk x y ∈ S → G.Adj x y) ∧
    (∀ v : Fin n, (S.filter (fun e => v ∈ e)).card = 0 ∨ (S.filter (fun e => v ∈ e)).card = 2) ∧
    (∃ v : Fin n, ∃ e ∈ S, v ∈ e) ∧
    (∀ a b : Fin n, (∃ e ∈ S, a ∈ e) → (∃ e ∈ S, b ∈ e) →
      Relation.ReflTransGen (fun x y => Sym2.mk x y ∈ S) a b))).card

def claim_1 : Prop :=
  ∀ (n : Nat) (G : SimpleGraph (Fin n)),
    (oc G : ℚ) ≤ ((signlessLaplacian G).det : ℚ) / 4 ∧
    (((signlessLaplacian G).det : ℚ) / 4 = (oc G : ℚ) ↔ G.Colorable 2 ∨ IsOddUnicyclic G)

end Audit.A3111s23
