import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s80

noncomputable def rsDist {F : Type} [Field F] (u : Polynomial F) (k : ℕ) : ℕ :=
  sInf {d | ∃ v : Polynomial F, v.degree ≤ ((k - 1 : ℕ) : WithBot ℕ) ∧ d = (u - v).natDegree}

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (p : ℕ), p.Prime → CharP F p →
    ∀ (D : Finset F) (n k m : ℕ), D.card = n → 0 < n → 1 ≤ k → k ≤ n → m ≤ n - k →
      ∀ (u : Polynomial F) (b : ℕ → F), u.Monic → u.natDegree = k + m →
        (∀ t : ℕ, 1 ≤ t → t ≤ k + m → u.coeff (k + m - t) = (-1) ^ t * b t) →
          (rsDist u k = n - (k + m) ↔
            ∃ (v : Polynomial F) (x : Fin (k + m) → F),
              v.degree ≤ ((k - 1 : ℕ) : WithBot ℕ) ∧
              (∀ i : Fin (k + m), x i ∈ D) ∧ Function.Injective x ∧
              u - v = ∏ i : Fin (k + m), (Polynomial.X - Polynomial.C (x i))) ∧
          ((∃ (v : Polynomial F) (x : Fin (k + m) → F),
              v.degree ≤ ((k - 1 : ℕ) : WithBot ℕ) ∧
              (∀ i : Fin (k + m), x i ∈ D) ∧ Function.Injective x ∧
              u - v = ∏ i : Fin (k + m), (Polynomial.X - Polynomial.C (x i))) ↔
            ∃ x : Fin (k + m) → F, (∀ i : Fin (k + m), x i ∈ D) ∧ Function.Injective x ∧
              ∀ t : ℕ, 1 ≤ t → t ≤ m →
                (∑ s ∈ Finset.powersetCard t Finset.univ, ∏ i ∈ s, x i) = b t)

end Audit.A3348s80
