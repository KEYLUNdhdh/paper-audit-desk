import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s9

def AdjH (d : ℕ) {n : ℕ} (a b : Fin n) : Prop :=
  a.val / (2 * d) = b.val / (2 * d) ∧
    ((a.val % (2 * d) < d ∧ ¬ b.val % (2 * d) < d) ∨
      (¬ a.val % (2 * d) < d ∧ b.val % (2 * d) < d))

def IsIndepH (d : ℕ) {n : ℕ} (s : Finset (Fin n)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ AdjH d a b

noncomputable def indCount (d n k : ℕ) : ℝ :=
  ↑(Nat.card {s : Finset (Fin n) // s.card = k ∧ IsIndepH d s})

noncomputable def indPoly (d n : ℕ) (lam : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), indCount d n k * lam ^ k

noncomputable def probInd (d n k : ℕ) (lam : ℝ) : ℝ :=
  indCount d n k * lam ^ k / indPoly d n lam

def IsEdgeH (d : ℕ) {n : ℕ} (e : Sym2 (Fin n)) : Prop :=
  ∃ x y : Fin n, AdjH d x y ∧ e = Sym2.mk x y

def IsMatchH (d : ℕ) {n : ℕ} (s : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ s, IsEdgeH d e) ∧
    ∀ e ∈ s, ∀ f ∈ s, e ≠ f → ∀ x y a b : Fin n,
      e = Sym2.mk x y → f = Sym2.mk a b → x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b

noncomputable def matchCount (d n k : ℕ) : ℝ :=
  ↑(Nat.card {s : Finset (Sym2 (Fin n)) // s.card = k ∧ IsMatchH d s})

noncomputable def matchPoly (d n : ℕ) (lam : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), matchCount d n k * lam ^ k

noncomputable def probMatch (d n k : ℕ) (lam : ℝ) : ℝ :=
  matchCount d n k * lam ^ k / matchPoly d n lam

def claim_1 : Prop :=
  ∀ d n k : ℕ, 2 * d ∣ n → 1 ≤ k → (k : ℝ) ≤ (n : ℝ) / 2 →
    (∃ lam : ℝ, indCount d n k * lam ^ k / indPoly d n lam = probInd d n k lam ∧
      indCount d n k * lam ^ k / indPoly d n lam > 1 / (2 * Real.sqrt n)) ∧
    (∃ lam : ℝ, matchCount d n k * lam ^ k / matchPoly d n lam = probMatch d n k lam ∧
      matchCount d n k * lam ^ k / matchPoly d n lam > 1 / (2 * Real.sqrt n))

end Audit.A3234s9
