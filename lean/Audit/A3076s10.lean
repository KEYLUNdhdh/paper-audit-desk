import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s10

def indFun {V : Type} [DecidableEq V] (S : Finset V) : Finset V → ℝ :=
  fun T => if T = S then 1 else 0
def tFun {V : Type} [DecidableEq V] (A B : Finset V) : Finset V → ℝ :=
  fun T => indFun (A ∪ B) T - indFun A T - indFun B T + indFun (A ∩ B) T
inductive InQ {V : Type} [DecidableEq V] : (Finset V → ℝ) → Prop where
  | emptyGen (c : ℝ) : InQ (fun T => c * indFun ∅ T)
  | tGen (A B : Finset V) (c : ℝ) (hc : 0 ≤ c) : InQ (fun T => c * tFun A B T)
  | iGen (S : Finset V) (c : ℝ) (hc : 0 ≤ c) : InQ (fun T => c * indFun S T)
  | add {f g : Finset V → ℝ} : InQ f → InQ g → InQ (f + g)
def degCount {V : Type} [DecidableEq V] (E : Finset (Finset V)) (v : V) : ℕ :=
  (E.filter (fun e => v ∈ e)).card
def hFun {V : Type} [Fintype V] [DecidableEq V] (E : Finset (Finset V)) : Finset V → ℝ :=
  fun T => - indFun Finset.univ T
    + ∑ e ∈ E, indFun e T
    - ∑ v, ((degCount E v : ℝ) - 1) * indFun {v} T
def ForestPred {V : Type} [DecidableEq V] (E : Finset (Finset V)) : Prop :=
  ∀ S : Finset V, S.Nonempty → (E.filter (fun e => e ⊆ S)).card < S.card
def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (E : Finset (Finset V)),
    (∀ e ∈ E, e.card = 2) → ForestPred E → InQ (fun T => - hFun E T)

end Audit.A3076s10
