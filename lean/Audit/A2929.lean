import Mathlib

set_option autoImplicit false

namespace Audit.A2929

/-- Theorem (Appendix, 'DAgger as an Online Learning Algorithm'):
Given convex loss functions l_i with l_i(pi*) <= C and 0 <= l_i, DAgger's mixture
policies pi_i = beta_i pi* + (1-beta_i) pihat_i satisfy
  avg_i l_i(pi_i) - min_pi avg_i l_i(pi) <= gamma_N + C * betaBar_N,
where gamma_N is the average regret of pihat_{1:N} and betaBar_N = avg beta_i.
Loss nonnegativity is the paper's global convention (0-1 loss or an upper bound). -/
def claim_1 : Prop :=
  ∀ (P : Type*) [AddCommGroup P] [Module ℝ P],
    ∀ (N : ℕ), 0 < N →
    ∀ (ℓ : ℕ → P → ℝ),
      (∀ i, ConvexOn ℝ Set.univ (ℓ i)) →
      (∀ i x, 0 ≤ ℓ i x) →
      ∀ (C : ℝ) (pstar : P) (phat : ℕ → P) (β : ℕ → ℝ),
        (∀ i, 0 ≤ β i ∧ β i ≤ 1) →
        (∀ i, ℓ i pstar ≤ C) →
        ∀ (pmin : P), (∀ x, (∑ i ∈ Finset.range N, ℓ i pmin) ≤ (∑ i ∈ Finset.range N, ℓ i x)) →
        let pseq := fun i => β i • pstar + (1 - β i) • phat i
        let γN := (1 / (N : ℝ)) * (∑ i ∈ Finset.range N, ℓ i (phat i)) -
                  (1 / (N : ℝ)) * (∑ i ∈ Finset.range N, ℓ i pmin)
        let betaBar := (1 / (N : ℝ)) * (∑ i ∈ Finset.range N, β i)
        (1 / (N : ℝ)) * (∑ i ∈ Finset.range N, ℓ i (pseq i)) -
            (1 / (N : ℝ)) * (∑ i ∈ Finset.range N, ℓ i pmin) ≤ γN + C * betaBar

theorem prove_claim_1 : claim_1 := by
  intro P _ _ N hN ℓ hconv hnonneg C pstar phat β hβ hC pmin hpmin
  dsimp only
  have hterm : ∀ i ∈ Finset.range N,
      ℓ i (β i • pstar + (1 - β i) • phat i) ≤ ℓ i (phat i) + C * β i := by
    intro i hi
    have hconv_i := (hconv i).2 (Set.mem_univ pstar) (Set.mem_univ (phat i))
      (hβ i).1 (sub_nonneg.mpr (hβ i).2) (by ring : β i + (1 - β i) = 1)
    have h1 : β i * ℓ i pstar + (1 - β i) * ℓ i (phat i) ≤ β i * C + ℓ i (phat i) := by
      have ha : β i * ℓ i pstar ≤ β i * C :=
        mul_le_mul_of_nonneg_left (hC i) (hβ i).1
      have hb : (1 - β i) * ℓ i (phat i) ≤ ℓ i (phat i) := by
        have hle : 1 - β i ≤ 1 := by linarith [(hβ i).1]
        exact mul_le_of_le_one_left (hnonneg i (phat i)) hle
      linarith
    have h2 : ℓ i (β i • pstar + (1 - β i) • phat i) ≤ β i * C + ℓ i (phat i) := by
      simpa [smul_eq_mul] using le_trans hconv_i h1
    linarith
  have hsum : (∑ i ∈ Finset.range N, ℓ i (β i • pstar + (1 - β i) • phat i)) ≤
      (∑ i ∈ Finset.range N, ℓ i (phat i)) + C * (∑ i ∈ Finset.range N, β i) := by
    calc
      (∑ i ∈ Finset.range N, ℓ i (β i • pstar + (1 - β i) • phat i))
          ≤ ∑ i ∈ Finset.range N, (ℓ i (phat i) + C * β i) := by
              exact Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range N, ℓ i (phat i)) + C * (∑ i ∈ Finset.range N, β i) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hinv : 0 ≤ (1 / (N : ℝ)) := by positivity
  have hmain : (1 / (N : ℝ)) * (∑ i ∈ Finset.range N, ℓ i (β i • pstar + (1 - β i) • phat i))
      ≤ (1 / (N : ℝ)) * (∑ i ∈ Finset.range N, ℓ i (phat i)) +
        C * ((1 / (N : ℝ)) * (∑ i ∈ Finset.range N, β i)) := by
    calc
      (1 / (N : ℝ)) * (∑ i ∈ Finset.range N, ℓ i (β i • pstar + (1 - β i) • phat i))
          ≤ (1 / (N : ℝ)) * ((∑ i ∈ Finset.range N, ℓ i (phat i)) + C * (∑ i ∈ Finset.range N, β i)) :=
              mul_le_mul_of_nonneg_left hsum hinv
      _ = (1 / (N : ℝ)) * (∑ i ∈ Finset.range N, ℓ i (phat i)) +
          C * ((1 / (N : ℝ)) * (∑ i ∈ Finset.range N, β i)) := by ring
  linarith

end Audit.A2929
