import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s9

def deg {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter (fun e => i ∈ e)).card

def IsCored {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : Prop :=
  deg E i = 1

def IsIntersectional {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : Prop :=
  1 < deg E i

def IsHEigenvector {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  x ≠ 0 ∧ ∀ i : Fin n, lam * (x i) ^ (k - 1) =
    (deg E i : ℝ) * (x i) ^ (k - 1) -
      ∑ e ∈ E.filter (fun e => i ∈ e), ∏ s ∈ e \ {i}, x s

def IsPowerHypergraph {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∃ GU : Finset (Finset (Fin n)), ∃ fresh : Finset (Fin n) → Finset (Fin n),
    (∀ e ∈ GU, e.card = 2) ∧
    (∀ e ∈ GU, (fresh e).card = k - 2) ∧
    (∀ e ∈ GU, Disjoint e (fresh e)) ∧
    (∀ e₁ ∈ GU, ∀ e₂ ∈ GU, e₁ ≠ e₂ → Disjoint (fresh e₁) (fresh e₂)) ∧
    (∀ e ∈ GU, ∀ v ∈ fresh e, ∀ e₂ ∈ GU, v ∉ e₂) ∧
    E = GU.image (fun e => e ∪ fresh e)

def claim_1 : Prop :=
  ∀ (k n : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ),
    3 ≤ k → n ≥ k → E.Nonempty →
    (∀ e ∈ E, e.card = k) →
    IsPowerHypergraph k E →
    Odd k →
    IsHEigenvector k E lam x →
    lam ≠ 1 →
    ∀ e ∈ E,
      ((∃ i : Fin n, i ∈ e ∧ IsIntersectional E i ∧
          (∀ v : Fin n, v ∈ e → IsIntersectional E v → v = i) ∧
          ∃ s : Fin n, s ∈ e ∧ IsCored E s ∧ x s ≠ 0) →
        ∀ i : Fin n, ∀ s : Fin n, i ∈ e → IsIntersectional E i →
          (∀ v : Fin n, v ∈ e → IsIntersectional E v → v = i) →
          s ∈ e → IsCored E s → x s ≠ 0 → (1 - lam) * x s = x i) ∧
      ((∃ i j : Fin n, i ≠ j ∧ i ∈ e ∧ j ∈ e ∧
          IsIntersectional E i ∧ IsIntersectional E j ∧
          (∀ v : Fin n, v ∈ e → IsIntersectional E v → v = i ∨ v = j) ∧
          ∃ s : Fin n, s ∈ e ∧ IsCored E s ∧ x s ≠ 0) →
        ∀ i j : Fin n, ∀ s : Fin n, i ≠ j → i ∈ e → j ∈ e →
          IsIntersectional E i → IsIntersectional E j →
          (∀ v : Fin n, v ∈ e → IsIntersectional E v → v = i ∨ v = j) →
          s ∈ e → IsCored E s → x s ≠ 0 → x i * x j = (1 - lam) * (x s) ^ 2)

end Audit.A2916s9
