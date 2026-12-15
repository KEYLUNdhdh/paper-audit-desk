import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s6

noncomputable def matchingPoly {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ := by
  classical
  exact ∑ H ∈ Finset.powerset G.edgeFinset, if (∀ e ∈ H, ∀ f ∈ H, e ≠ f → ∀ x : V, x ∈ e → x ∉ f) then lam ^ H.card else 0

def completeBipGraph (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) :=
  SimpleGraph.fromRel fun u v => ∃ i j, u = Sum.inl i ∧ v = Sum.inr j

noncomputable def KddMatchingPoly (d : ℕ) (lam : ℝ) : ℝ :=
  matchingPoly (completeBipGraph d) lam

noncomputable def betaVal (t : ℕ) (lam : ℝ) : ℝ :=
  1 + (t : ℝ) * lam

noncomputable def alphaMK (d : ℕ) (lam : ℝ) : ℝ :=
  (1 / ((d : ℝ) * (d : ℝ))) * (lam * deriv (fun x : ℝ => KddMatchingPoly d x) lam / KddMatchingPoly d lam)

noncomputable def Fd (d t : ℕ) (lam alpha : ℝ) (L : ℕ → ℝ) : ℝ :=
  (t : ℝ) * (lam * (1 - (d : ℝ) * alpha) + L t - L (t - 1))

def claim_1 : Prop :=
  ∀ (d t : ℕ) (lam : ℝ) (L : ℕ → ℝ), 2 ≤ d → 1 ≤ t → t ≤ d - 1 → 0 < lam →
    L (d - 1) = 0 →
    L (d - 2) = 1 / ((d : ℝ) - 1) + lam - alphaMK d lam / (((d : ℝ) - 1) * lam) * betaVal d lam * betaVal (d - 1) lam →
    (∀ i : ℕ, 1 ≤ i → i ≤ d - 2 →
      alphaMK d lam * betaVal i lam * (betaVal i lam + (i : ℝ) * lam / ((d : ℝ) - 1)) -
        (i : ℝ) * lam * betaVal i lam / ((d : ℝ) - 1) +
        L (i - 1) * ((i : ℝ) ^ 2 * lam / ((d : ℝ) - 1)) -
        L i * (((d : ℝ) - 1 - (i : ℝ) + (i : ℝ) ^ 2 * lam) / ((d : ℝ) - 1)) +
        L (i + 1) * (((d : ℝ) - 1 - (i : ℝ)) / ((d : ℝ) - 1)) = 0) →
    Fd d t lam (alphaMK d lam) L =
      (t : ℝ) * ((d : ℝ) - 1) / KddMatchingPoly d lam *
        ∑ ℓ ∈ Finset.Icc (t - 1) (d - 2),
          ((Nat.factorial (d - 1 - t) : ℝ) / (Nat.factorial (ℓ + 1 - t) : ℝ)) *
            lam ^ (d - ℓ) * KddMatchingPoly ℓ lam

end Audit.A3234s6
