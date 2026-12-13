import Mathlib

set_option autoImplicit false

namespace Audit.A2787s31

noncomputable def denumB (k : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.card {x : Fin k → ℕ // ∑ i : Fin k, x i * a i.val = n}
noncomputable def weightedSumB (k : ℕ) (a : ℕ → ℕ) (p μ : ℕ) (lam : ℂ) : ℂ :=
  ∑' n : ℕ, if denumB k a n ≤ p then lam ^ n * (n : ℂ) ^ μ else 0
def claim_1 : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (a : ℕ → ℕ)
    (ha_pos : ∀ i : ℕ, i < k → 0 < a i)
    (ha_min : ∀ i : ℕ, i < k → a 0 ≤ a i)
    (hgcd : (Finset.range k).gcd a = 1)
    (p μ : ℕ) (lam : ℂ) (hlam : lam ≠ 0) (hlampow : lam ^ (a 0) ≠ 1)
    (m : ℕ → ℕ)
    (hm_mod : ∀ i : ℕ, i < a 0 → m i % (a 0) = i % (a 0))
    (hm_in : ∀ i : ℕ, i < a 0 → p < denumB k a (m i))
    (hm_out : ∀ i : ℕ, i < a 0 → ¬ p < denumB k a (m i - a 0)),
    weightedSumB k a p μ lam =
      (∑ i ∈ Finset.Icc 1 (a 0 - 1),
        ∑ j ∈ Finset.Icc 1 ((m i - i) / a 0),
          lam ^ (m i - j * a 0) * ((m i - j * a 0 : ℕ) : ℂ) ^ μ) +
      ∑ j ∈ Finset.Icc 1 ((m 0 - a 0) / a 0),
        lam ^ (m 0 - j * a 0) * ((m 0 - j * a 0 : ℕ) : ℂ) ^ μ

end Audit.A2787s31
