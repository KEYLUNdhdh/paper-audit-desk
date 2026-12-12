import Mathlib

set_option autoImplicit false

namespace Audit.A2660s5

noncomputable def phiCount {n : ℕ} (r : ℕ) (x : Fin n → ℝ) : ℕ :=
  ((Finset.univ.powersetCard r).filter (fun S => 1 ≤ ∑ i ∈ S, x i)).card

noncomputable def Fval (T r n : ℕ) : ℝ :=
  sSup {y : ℝ | ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = (T : ℝ) ∧ y = (phiCount r x : ℝ)}

noncomputable def matchingNumber {n : ℕ} (H : Finset (Finset (Fin n))) : ℝ :=
  sSup {y : ℝ | ∃ M : Finset (Finset (Fin n)), M ⊆ H ∧ (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ y = (M.card : ℝ)}

noncomputable def fractionalMatchingNumber {n : ℕ} (H : Finset (Finset (Fin n))) : ℝ :=
  sSup {y : ℝ | ∃ w : Finset (Fin n) → ℝ, (∀ e ∈ H, 0 ≤ w e ∧ w e ≤ 1) ∧ (∀ v : Fin n, ∑ e ∈ H.filter (fun e => v ∈ e), w e ≤ 1) ∧ y = ∑ e ∈ H, w e}

noncomputable def fVal (T k n : ℕ) : ℝ :=
  sSup {y : ℝ | ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = k) ∧ fractionalMatchingNumber H < (T : ℝ) ∧ y = (H.card : ℝ)} + 1

noncomputable def mVal (T k n : ℕ) : ℝ :=
  sSup {y : ℝ | ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = k) ∧ matchingNumber H ≤ (T : ℝ) - 1 ∧ y = (H.card : ℝ)} + 1

noncomputable def maxTerm (T n : ℕ) : ℝ :=
  max (Nat.choose (2 * T) 2 : ℝ) ((Nat.choose n 2 : ℝ) - (Nat.choose (n - T) 2 : ℝ))

def claim_1 : Prop :=
  (∀ t : ℕ → ℕ, Filter.Eventually (fun n => 0 < t n ∧ (t n : ℝ) ≤ (n : ℝ) / 2) Filter.atTop →
    Asymptotics.IsEquivalent Filter.atTop (fun n => Fval (t n) 2 n) (fun n => fVal (t n) 2 n) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n => fVal (t n) 2 n) (fun n => mVal (t n) 2 n) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n => mVal (t n) 2 n) (fun n => maxTerm (t n) n)) ∧
  (∀ n T : ℕ, (2 : ℝ) / 5 * (n : ℝ) ≤ (T : ℝ) → (T : ℝ) ≤ (1 : ℝ) / 2 * (n : ℝ) →
    maxTerm T n = (Nat.choose (2 * T) 2 : ℝ))

end Audit.A2660s5
