import Mathlib

set_option autoImplicit false

namespace Audit.A2916s7

def degAt {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter (fun e => i ∈ e)).card

def UniformHyp {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ E, e.card = k

def OddBipartite {n : ℕ} (E : Finset (Finset (Fin n))) : Prop :=
  E = ∅ ∨ ∃ V1 V2 : Finset (Fin n), V1 ∪ V2 = Finset.univ ∧ Disjoint V1 V2 ∧ V1.Nonempty ∧ V2.Nonempty ∧ ∀ e ∈ E, Odd (e ∩ V1).card

def HEigL {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  x ≠ 0 ∧ ∀ i : Fin n, lam * x i ^ (k - 1) = (degAt E i : ℝ) * x i ^ (k - 1) - ∑ e ∈ E.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s

def IsHEigL {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, HEigL k E lam x

def IsLargestL {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (mu : ℝ) : Prop :=
  IsHEigL k E mu ∧ ∀ lam : ℝ, IsHEigL k E lam → lam ≤ mu

def IsSunflower {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∃ (_ : 0 < k), ∃ φ : (Fin (k - 1) × Fin k) ⊕ Fin 1 → Fin n, Function.Injective φ ∧ E = (Finset.univ.image (fun j : Fin (k - 1) => Finset.univ.image (fun t : Fin k => φ (Sum.inl (j, t))))) ∪ {insert (φ (Sum.inr 0)) (Finset.univ.image (fun j : Fin (k - 1) => φ (Sum.inl (j, ⟨0, by omega⟩))))}

def claim_1 : Prop :=
  ∀ (n k : ℕ), 3 ≤ k → k ≤ n → Even k → ∀ E : Finset (Finset (Fin n)), UniformHyp k E → E.Nonempty → IsSunflower k E → OddBipartite E ∧ ∀ mu : ℝ, IsLargestL k E mu → 2 < mu ∧ mu < 4 ∧ ((mu - 2) - Real.rpow (1 / (mu - 1)) ((1 : ℝ) / ((k : ℝ) - 1)) - (1 / (mu - 1)) ^ (k - 1) = 0) ∧ ∀ mu2 : ℝ, 2 < mu2 → mu2 < 4 → ((mu2 - 2) - Real.rpow (1 / (mu2 - 1)) ((1 : ℝ) / ((k : ℝ) - 1)) - (1 / (mu2 - 1)) ^ (k - 1) = 0) → mu2 = mu

end Audit.A2916s7
