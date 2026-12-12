import Mathlib

set_option autoImplicit false

namespace Audit.A2660s2

def paperDelta {n : ℕ} (d : ℕ) (H : Finset (Finset (Fin n))) : ℕ :=
  match ((Finset.powersetCard d (Finset.univ : Finset (Fin n))).image
    (fun S => (H.filter (fun e => S ⊆ e)).card)).min with
  | some m => m
  | none => 0

noncomputable def paperNuStar {n : ℕ} (H : Finset (Finset (Fin n))) : ℝ :=
  sSup {t : ℝ | ∃ w : Finset (Fin n) → ℝ,
    (∀ e ∈ H, 0 ≤ w e ∧ w e ≤ 1) ∧
    (∀ v : Fin n, ∑ e ∈ H.filter (fun e => v ∈ e), w e ≤ 1) ∧
    t = ∑ e ∈ H, w e}

def paperKGraph {n : ℕ} (k : ℕ) (H : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ H, e.card = k

noncomputable def paperF {n : ℕ} (d k : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ H : Finset (Finset (Fin n)), paperKGraph k H →
    m ≤ paperDelta d H → (n : ℝ) / (k : ℝ) ≤ paperNuStar H}

def claim_1 : Prop :=
  ∀ k d : ℕ, 3 ≤ k → (k : ℤ) - 4 ≤ (d : ℤ) → (d : ℤ) ≤ (k : ℤ) - 1 →
    (0 : ℤ) ≤ (d : ℤ) →
    Asymptotics.IsEquivalent (Filter.atTop ⊓ Filter.principal {n : ℕ | k ∣ n})
      (fun n => (paperF d k (n := n) : ℝ))
      (fun n => (1 - (((k : ℝ) - 1) / (k : ℝ)) ^ (k - d)) *
        ((Nat.choose (n - d) (k - d) : ℕ) : ℝ))

end Audit.A2660s2
