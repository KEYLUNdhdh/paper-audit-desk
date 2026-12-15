import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s15

open Finset
def deg {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter fun e => i ∈ e).card
def lapEq {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i, lam * x i ^ (k - 1) = (deg E i : ℝ) * x i ^ (k - 1) -
    ∑ e ∈ E.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s
def HEigPair {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  x ≠ 0 ∧ lapEq k E lam x
def IsHyperstar {n : ℕ} (k d : ℕ) (E : Finset (Finset (Fin n))) (h : Fin n) : Prop :=
  E.card = d ∧ (∀ e ∈ E, e.card = k ∧ h ∈ e) ∧
    (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → e₁ ∩ e₂ = {h}) ∧
    (∀ v, v ≠ h → deg E v = 1) ∧ deg E h = d
def fr (k d r : ℕ) (lam : ℝ) : ℝ :=
  (lam - d) * (1 - lam) ^ (k - 1) + r
def claim_1 : Prop :=
  ∀ (k n d : ℕ) (E : Finset (Finset (Fin n))) (h : Fin n) (lam : ℝ),
    Odd k → 3 ≤ k → k ≤ n → 2 ≤ d → h.val = 0 →
    (∀ e ∈ E, e.card = k) →
    IsHyperstar k d E h →
    (lam ≠ 1 →
      (IsHEigExists k E lam ↔ ∃ r ≤ d, fr k d r lam = 0)) ∧
    (∀ r, r ≤ d → lam ≠ 1 → fr k d r lam = 0 →
      (∀ x, HEigPair k E lam x → ∃ c : ℝ, ∃ S : Finset (Finset (Fin n)),
        S ⊆ E ∧ S.card = r ∧ ∀ i, x i = c * (if i = h then 1 - lam else if ∃ e ∈ S, i ∈ e then 1 else 0)) ∧
      (∀ S : Finset (Finset (Fin n)), S ⊆ E → S.card = r →
        HEigPair k E lam (fun i => if i = h then 1 - lam else if ∃ e ∈ S, i ∈ e then 1 else 0)))
where IsHEigExists {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ lapEq k E lam x

end Audit.A2916s15
