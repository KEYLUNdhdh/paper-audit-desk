import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s7

noncomputable def Kdd (d : Nat) : SimpleGraph (Fin d ⊕ Fin d) :=
  SimpleGraph.fromRel (fun a b => ∃ i j, a = Sum.inl i ∧ b = Sum.inr j)
noncomputable def matchSets (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Finset (Finset (Sym2 V)) := by
  classical
  exact Finset.univ.filter (fun H => ∀ e ∈ H, e ∈ G.edgeFinset ∧ ∀ f ∈ H, ∀ v, v ∈ e → v ∈ f → e = f)
noncomputable def matchPoly (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : Real) : Real :=
  ∑ H ∈ matchSets V G, lam ^ H.card
noncomputable def Fd (d : Nat) (lam : Real) (t : Nat) : Real :=
  ((t : Real) * ((d - 1 : Nat) : Real) / matchPoly (Fin d ⊕ Fin d) (Kdd d) lam) *
    ∑ l ∈ Finset.Icc (t - 1) (d - 2), (((d - 1 - t).factorial : Real) / ((l + 1 - t).factorial : Real)) * lam ^ (d - l) * matchPoly (Fin l ⊕ Fin l) (Kdd l) lam
noncomputable def claim_1 : Prop :=
  ∀ (d : Nat), 2 ≤ d → ∀ lam : Real, 0 < lam →
    StrictMonoOn (Fd d lam) (Set.Icc 1 (d - 1))

end Audit.A3234s7
