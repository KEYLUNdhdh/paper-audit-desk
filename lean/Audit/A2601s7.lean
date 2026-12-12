import Mathlib

set_option autoImplicit false

namespace Audit.A2601s7

def PsiDef (B : ℝ) : Set ℕ := {b | (Nat.totient b : ℝ) ≤ B}

def FDef (B : ℝ) : Set ℚ := {q | ∃ a b : ℕ, b ∈ PsiDef B ∧ 1 ≤ a ∧ a ≤ b ∧ Nat.Coprime a b ∧ q = (a : ℚ) / (b : ℚ)}

noncomputable def hurwitzDef (i : ℕ) (α : ℝ) : ℝ := ∑' m : ℕ, (1 : ℝ) / (((m : ℝ) + α) ^ i)

def claim_1 : Prop :=
  ∀ (rr : ℚ) (s n L : ℕ) (B : ℝ) (a : ℕ → ℕ → ℚ) (Rval : ℝ → ℝ) (rSeq : ℕ → ℚ → ℝ) (rhoi : ℕ → ℚ) (rho0 : ℚ → ℚ),
    0 < rr →
    Odd s →
    0 < s →
    0 < B →
    (∃ C : ℝ, C < (s : ℝ) ∧ C < B) →
    (s : ℝ) ≥ 10 * (2 * (rr : ℝ) + 1) * B ^ 2 →
    (∀ b p : ℕ, b ∈ PsiDef B → Nat.Prime p → p ∣ b → (p - 1) ∣ L) →
    (∀ d : ℕ, (∀ b p : ℕ, b ∈ PsiDef B → Nat.Prime p → p ∣ b → (p - 1) ∣ d) → L ∣ d) →
    0 < n →
    (∃ t : ℕ, 0 < t ∧ n = t * (2 * rr.den * L)) →
    (∀ i k : ℕ, 1 ≤ i → i ≤ s → k ≤ n → ((-1 : ℚ) ^ i) * a i k = - a i (n - k)) →
    (∀ t : ℝ, Rval t = ∑ i ∈ Finset.Icc 1 s, ∑ k ∈ Finset.range (n + 1), (a i k : ℝ) / ((t + (k : ℝ)) ^ i)) →
    (∀ θ : ℚ, θ ∈ FDef B → rSeq n θ = ∑' m : ℕ, Rval ((m : ℝ) + 1 + (θ : ℝ))) →
    (∀ i : ℕ, 3 ≤ i → i ≤ s → Odd i → rhoi i = ∑ k ∈ Finset.range (n + 1), a i k) →
    (∀ θ : ℚ, rho0 θ = - ∑ k ∈ Finset.range (n + 1), ∑ ell ∈ Finset.range (k + 1), ∑ i ∈ Finset.Icc 1 s, a i k / (((ell : ℚ) + θ) ^ i)) →
    ∀ θ : ℚ, θ ∈ FDef B →
      rSeq n θ = (rho0 θ : ℝ) + ∑ i ∈ (Finset.Icc 3 s).filter (fun i => i % 2 = 1), (rhoi i : ℝ) * hurwitzDef i (θ : ℝ)

end Audit.A2601s7
