import Mathlib

set_option autoImplicit false

namespace Audit.A2567s7

def RepAP (a d k n : ℕ) : Prop :=
  ∃ c : Fin k → ℕ, ∑ j : Fin k, c j * (a + j.val * d) = n

def NRAP (a d k : ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ ¬ RepAP a d k n}

noncomputable def mAP (a d k i : ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ n % a = i % a ∧ RepAP a d k n}

def bernC (n : ℕ) : ℂ :=
  ((bernoulli n : ℚ) : ℂ)

def eulI (mu j : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (j + 1), (-1 : ℤ) ^ t * (Nat.choose (mu + 1) t : ℤ) * ((j : ℤ) + 1 - (t : ℤ)) ^ mu

noncomputable def weightedSylvester (lam : ℂ) (mu a d k : ℕ) : ℂ :=
  ∑' x : {n : ℕ // n ∈ NRAP a d k}, lam ^ x.1 * (x.1 : ℂ) ^ mu

def claim_1 : Prop :=
  ∀ (a d k mu : ℕ) (lam : ℂ), 0 < a → 0 < d → 0 < k → Nat.gcd a d = 1 → 2 ≤ k → k ≤ a → lam ≠ 0 → lam ≠ 1 → lam ^ a = 1 → 0 < mu →
    weightedSylvester lam mu a d k = (1 / ((mu : ℂ) + 1)) * (∑ n ∈ Finset.range (mu + 1), (Nat.choose (mu + 1) n : ℂ) * bernC n * (a : ℂ) ^ ((n : ℤ) - 1) * (∑ i ∈ Finset.Icc 1 (a - 1), ((mAP a d k i : ℂ) ^ (mu + 1 - n) - (i : ℂ) ^ (mu + 1 - n)) * lam ^ (mAP a d k i))) ∧
    weightedSylvester lam mu a d k = (1 / ((mu : ℂ) + 1)) * (∑ n ∈ Finset.range (mu + 1), (Nat.choose (mu + 1) n : ℂ) * bernC n * (a : ℂ) ^ ((n : ℤ) - 1) * (∑ i ∈ Finset.Icc 1 (a - 1), (mAP a d k i : ℂ) ^ (mu + 1 - n) * lam ^ (mAP a d k i))) + ((-1 : ℂ) ^ (mu + 1) / (lam - 1) ^ (mu + 1)) * (∑ j ∈ Finset.range mu, (eulI mu j : ℂ) * lam ^ (j + 1))

end Audit.A2567s7
