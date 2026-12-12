import Mathlib

set_option autoImplicit false

namespace Audit.A2660s1

def degH {n : ℕ} (E : Finset (Finset (Fin n))) (S : Finset (Fin n)) : ℕ :=
  (E.filter fun e => S ⊆ e).card

noncomputable def deltaD {n : ℕ} (d : ℕ) (E : Finset (Finset (Fin n))) : ℕ :=
  sInf {x : ℕ | ∃ S : Finset (Fin n), S.card = d ∧ x = degH E S}

noncomputable def nuStar {n : ℕ} (E : Finset (Finset (Fin n))) : ℝ :=
  sSup {x : ℝ | ∃ w : Finset (Fin n) → ℝ,
    (∀ e ∈ E, 0 ≤ w e ∧ w e ≤ 1) ∧
    (∀ v : Fin n, (∑ e ∈ (E.filter fun e => v ∈ e), w e) ≤ 1) ∧
    (∑ e ∈ E, w e) = x}

noncomputable def fparam (d k n : ℕ) (s : ℝ) : ℕ :=
  sInf {m : ℕ | ∀ E : Finset (Finset (Fin n)),
    (∀ e ∈ E, e.card = k) → m ≤ deltaD d E → s ≤ nuStar E}

def claim_1 : Prop :=
  ∀ k d n : ℕ, 3 ≤ k → 1 ≤ d → d ≤ k - 1 → k ≤ n →
    fparam d k n ((n : ℝ) / (k : ℝ)) ≤
      fparam 0 (k - d) (n - d) ((n : ℝ) / (k : ℝ))

end Audit.A2660s1
