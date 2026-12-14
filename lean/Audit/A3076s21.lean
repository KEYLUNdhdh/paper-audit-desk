import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s21

inductive TA : ∀ (n : Nat), (Fin n → Bool) → SimpleGraph (Fin n) → Prop where
  | base : TA 2 (fun i => i.val == 1) ⊤
  | addSecond {n : Nat} {c : Fin n → Bool} {G : SimpleGraph (Fin n)}
      (h : TA n c G) {u : Fin n} (hu : c u = false)
      {G' : SimpleGraph (Fin (n + 1))}
      (hold : ∀ i j : Fin n, G'.Adj (Fin.castSucc i) (Fin.castSucc j) ↔ G.Adj i j)
      (hnew : ∀ i : Fin n, G'.Adj (Fin.last n) (Fin.castSucc i) ↔ i = u) :
      TA (n + 1) (fun i => if hlt : i.val < n then c ⟨i.val, hlt⟩ else true) G'
  | addFirst {n : Nat} {c : Fin n → Bool} {G : SimpleGraph (Fin n)}
      (h : TA n c G) {u : Fin n} (hu : c u = false)
      {G' : SimpleGraph (Fin (n + 1))}
      (hold : ∀ i j : Fin n, G'.Adj (Fin.castSucc i) (Fin.castSucc j) ↔ G.Adj i j)
      (hsub : ∀ i : Fin n, G'.Adj (Fin.last n) (Fin.castSucc i) → G.Adj u i) :
      TA (n + 1) (fun i => if hlt : i.val < n then c ⟨i.val, hlt⟩ else false) G'

def TreeArrangeable {n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Fin n → Bool, TA n c G

def claim_1 : Prop :=
  ∀ (m : Nat) [NeZero m], Even m → 4 ≤ m →
    TreeArrangeable (SimpleGraph.cycleGraph m)

end Audit.A3076s21
