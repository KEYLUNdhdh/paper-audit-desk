import Mathlib

set_option autoImplicit false

namespace Audit.A2567s8

noncomputable def stsFun (n m : ℕ) : ℂ :=
  (∑ i ∈ Finset.range (m + 1), (-1) ^ i * (Nat.choose m i : ℂ) * ((m - i : ℕ) : ℂ) ^ n) / (Nat.factorial m : ℂ)

def eulFun (n m : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1), (-1) ^ k * (Nat.choose (n + 1) k : ℂ) * ((m - k + 1 : ℕ) : ℂ) ^ n

def nrSet (a d k : ℕ) : Set ℕ :=
  {n | 0 < n ∧ ¬ ∃ g : Fin k → ℕ, ∑ i, g i * (a + i.val * d) = n}

noncomputable def sWeighted (lam : ℂ) (μ a d k : ℕ) : ℂ :=
  ∑' x : {n // n ∈ nrSet a d k}, lam ^ x.1 * (x.1 : ℂ) ^ μ

def djFun (lam : ℂ) (d j ell : ℕ) : ℂ :=
  lam ^ (j * d) * (j : ℂ) ^ ell

noncomputable def djDeriv (lam : ℂ) (d j ell : ℕ) : ℂ :=
  ∑ h ∈ Finset.range (ell + 1), stsFun ell h * (lam ^ d) ^ h * Polynomial.eval (lam ^ d) ((Polynomial.derivative)^[h] (Polynomial.X ^ j : Polynomial ℂ))

def claim_1 : Prop :=
  ∀ a d k q r μ : ℕ, ∀ lam : ℂ,
    0 < a → 0 < d → 0 < k → Nat.gcd a d = 1 → 2 ≤ k → k ≤ a →
    a - 1 = q * (k - 1) + r → r < k - 1 →
    0 < μ → lam ≠ 0 → lam ^ a = 1 → lam ^ d ≠ 1 →
    sWeighted lam μ a d k =
      (1 / ((μ : ℂ) + 1)) * (∑ n ∈ Finset.range (μ + 1),
        (Nat.choose (μ + 1) n : ℂ) * (bernoulli n : ℂ) * (a : ℂ) ^ ((n : ℤ) - 1) *
        (∑ ell ∈ Finset.range (μ + 1 - n + 1),
          (Nat.choose (μ + 1 - n) ell : ℂ) * (d : ℂ) ^ ell *
          ((∑ s ∈ Finset.Icc 1 q, ((s : ℂ) * (a : ℂ)) ^ (μ + 1 - n - ell) *
              (∑ j ∈ Finset.Icc ((s - 1) * (k - 1) + 1) (s * (k - 1)), djFun lam d j ell)) +
           (((q : ℂ) + 1) * (a : ℂ)) ^ (μ + 1 - n - ell) *
              (∑ j ∈ Finset.Icc (q * (k - 1) + 1) (q * (k - 1) + r), djFun lam d j ell)))) +
      ((-1) ^ (μ + 1) / (lam - 1) ^ (μ + 1)) *
        (∑ j ∈ Finset.range μ, eulFun μ j * lam ^ (j + 1)) ∧
    ∀ j ell : ℕ, djFun lam d j ell = djDeriv lam d j ell

end Audit.A2567s8
