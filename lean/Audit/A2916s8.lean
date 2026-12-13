import Mathlib

set_option autoImplicit false

namespace Audit.A2916s8

def degAt {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter (fun e => i ∈ e)).card

def UniformHyp {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ E, e.card = k

def HEigL {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  x ≠ 0 ∧ ∀ i : Fin n, lam * x i ^ (k - 1) = (degAt E i : ℝ) * x i ^ (k - 1) - ∑ e ∈ E.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s

def IsHEigL {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, HEigL k E lam x

def IsLargestL {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (mu : ℝ) : Prop :=
  IsHEigL k E mu ∧ ∀ lam : ℝ, IsHEigL k E lam → lam ≤ mu

def IsSunflower {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∃ (_ : 0 < k), ∃ φ : (Fin (k - 1) × Fin k) ⊕ Fin 1 → Fin n, Function.Injective φ ∧ E = (Finset.univ.image (fun j : Fin (k - 1) => Finset.univ.image (fun t : Fin k => φ (Sum.inl (j, t))))) ∪ {insert (φ (Sum.inr 0)) (Finset.univ.image (fun j : Fin (k - 1) => φ (Sum.inl (j, ⟨0, by omega⟩))))}

def claim_1 : Prop :=
  ∀ (n k : ℕ), 3 ≤ k → k ≤ n → Odd k → ∀ E : Finset (Finset (Fin n)), UniformHyp k E → E.Nonempty → IsSunflower k E → ∀ mu : ℝ, IsLargestL k E mu → mu = 2

end Audit.A2916s8
