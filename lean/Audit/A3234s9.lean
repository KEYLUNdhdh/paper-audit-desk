import Mathlib

set_option autoImplicit false

namespace Audit.A3234s9

noncomputable def indCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  Nat.card {s : Finset (Fin n) // s.card = k ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬ G.Adj u v}

def matchingPredicate {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ s, ∃ u v, e = Sym2.mk u v ∧ G.Adj u v) ∧
  (∀ e ∈ s, ∀ f ∈ s, e ≠ f → ∀ u v x y, e = Sym2.mk u v → f = Sym2.mk x y →
    u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y)

noncomputable def matchingCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  Nat.card {s : Finset (Sym2 (Fin n)) // s.card = k ∧ matchingPredicate G s}

noncomputable def independencePolynomial {n : ℕ} (G : SimpleGraph (Fin n)) (lam : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (indCount G k : ℝ) * lam ^ k

noncomputable def matchingPolynomial {n : ℕ} (G : SimpleGraph (Fin n)) (lam : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (matchingCount G k : ℝ) * lam ^ k

def blockGraph (d n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => u.val / (2 * d) = v.val / (2 * d) ∧
    u.val % (2 * d) < d ∧ ¬ v.val % (2 * d) < d)

noncomputable def probIndependentSize {n : ℕ} (G : SimpleGraph (Fin n)) (lam : ℝ) (k : ℕ) : ℝ :=
  (indCount G k : ℝ) * lam ^ k / independencePolynomial G lam

noncomputable def probMatchingSize {n : ℕ} (G : SimpleGraph (Fin n)) (lam : ℝ) (k : ℕ) : ℝ :=
  (matchingCount G k : ℝ) * lam ^ k / matchingPolynomial G lam

def claim_1 : Prop :=
  ∀ d n k : ℕ, 2 * d ∣ n → 1 ≤ k → (k : ℝ) ≤ (n : ℝ) / 2 →
    ((∃ lam : ℝ, 0 < lam ∧
      (indCount (blockGraph d n) k : ℝ) * lam ^ k / independencePolynomial (blockGraph d n) lam =
        probIndependentSize (blockGraph d n) lam k ∧
      probIndependentSize (blockGraph d n) lam k > 1 / (2 * Real.sqrt (n : ℝ))) ∧
     (∃ lam : ℝ, 0 < lam ∧
      (matchingCount (blockGraph d n) k : ℝ) * lam ^ k / matchingPolynomial (blockGraph d n) lam =
        probMatchingSize (blockGraph d n) lam k ∧
      probMatchingSize (blockGraph d n) lam k > 1 / (2 * Real.sqrt (n : ℝ))))

end Audit.A3234s9
