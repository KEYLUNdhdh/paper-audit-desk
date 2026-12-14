import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3787s7

noncomputable def xiVal (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / q)
def lift2 (q : ℕ) (a : ZMod 2) : ZMod q :=
  (a.val : ZMod q)
noncomputable def rho1 (L : ℕ) (A : ℕ → ℂ) (u : ℤ) : ℂ :=
  ∑ i ∈ Finset.range L,
    if 0 ≤ (i : ℤ) + u ∧ (i : ℤ) + u < (L : ℤ) then
      A ((i : ℤ) + u).toNat * star (A i)
    else 0
noncomputable def rho2 (L₁ L₂ : ℕ) (C : ℕ → ℕ → ℂ) (u₁ u₂ : ℤ) : ℂ :=
  ∑ i ∈ Finset.range L₁, ∑ g ∈ Finset.range L₂,
    if 0 ≤ (i : ℤ) + u₁ ∧ (i : ℤ) + u₁ < (L₁ : ℤ) ∧
        0 ≤ (g : ℤ) + u₂ ∧ (g : ℤ) + u₂ < (L₂ : ℤ) then
      C ((i : ℤ) + u₁).toNat ((g : ℤ) + u₂).toNat * star (C i g)
    else 0
noncomputable def seqOf (q : ℕ) (a : ℕ → ZMod q) : ℕ → ℂ :=
  fun i => xiVal q ^ (a i).val
noncomputable def arrayOf (q : ℕ) (a : ℕ → ℕ → ZMod q) : ℕ → ℕ → ℂ :=
  fun i g => xiVal q ^ (a i g).val
noncomputable def IsZCP (L Z : ℕ) (A B : ℕ → ℂ) : Prop :=
  Z ≤ L ∧ ∀ u : ℤ, |u| < (Z : ℤ) →
    rho1 L A u + rho1 L B u = if u = 0 then ((2 * L : ℕ) : ℂ) else 0
noncomputable def IsZCAP (L₁ L₂ Z₁ Z₂ : ℕ) (C D : ℕ → ℕ → ℂ) : Prop :=
  ∀ u₁ u₂ : ℤ, |u₁| < (Z₁ : ℤ) → |u₂| < (Z₂ : ℤ) →
    rho2 L₁ L₂ C u₁ u₂ + rho2 L₁ L₂ D u₁ u₂ =
      if u₁ = 0 ∧ u₂ = 0 then ((2 * L₁ * L₂ : ℕ) : ℂ) else 0
def claim_1 : Prop :=
  ∀ (q m n t' v : ℕ) (π₁ π₂ : ℕ → ℕ)
    (X Y : ℕ → ℕ → ZMod 2)
    (a b : ℕ → ZMod 2) (c d : ℕ → ZMod q)
    (p dα : ℕ → ℕ) (p₀ : ℕ) (vseq : ℕ → ZMod q),
    0 < q → v < t' → t' < m →
    (∀ k, k < m → p k = 0 ∨ p k = 1) → p₀ = 0 ∨ p₀ = 1 →
    (∀ α, dα α = 0 ∨ dα α = 1) →
    (∀ l, l < n → l ≤ n) →
    (∀ l, 1 ≤ l → l ≤ m → 1 ≤ π₁ l ∧ π₁ l ≤ m) →
    (∀ l, 1 ≤ l → l ≤ n → 1 ≤ π₂ l ∧ π₂ l ≤ n) →
    (∀ l₁ l₂, 1 ≤ l₁ → l₁ ≤ m → 1 ≤ l₂ → l₂ ≤ m → π₁ l₁ = π₁ l₂ → l₁ = l₂) →
    (∀ l₁ l₂, 1 ≤ l₁ → l₁ ≤ n → 1 ≤ l₂ → l₂ ≤ n → π₂ l₁ = π₂ l₂ → l₁ = l₂) →
    (∀ i, a i =
      (∑ k ∈ Finset.Icc 1 (t' - 1), X i (π₁ k) * X i (π₁ (k + 1))) +
      (∑ k ∈ Finset.Icc 1 m, (p k : ZMod 2) * X i k) + (p₀ : ZMod 2)) →
    (∀ i, b i = a i + X i (π₁ 1)) →
    (∀ g, c g =
      (((q / 2 : ℕ) : ZMod q) *
        (∑ l ∈ Finset.Icc 1 (n - 1), lift2 q (Y g (π₂ l)) * lift2 q (Y g (π₂ (l + 1))))) +
      (∑ l ∈ Finset.Icc 1 n, vseq l * lift2 q (Y g l)) + vseq 0) →
    (∀ g, d g = c g + (((q / 2 : ℕ) : ZMod q) * lift2 q (Y g (π₂ 1)))) →
    IsZCP (2 ^ n) (2 ^ n) (seqOf q c) (seqOf q d) →
    IsZCP (2 ^ (m - 1) +
        (∑ α ∈ Finset.Icc (t' + 1) (m - 1), dα α * 2 ^ (α - 1)) + 2 ^ v)
      (2 ^ (t' - 1) + 2 ^ v) (seqOf 2 a) (seqOf 2 b) →
    ∃ (s t : ℕ → ℕ → ZMod q) (v' : ℕ → ℕ → ZMod q) (p' : ℕ → ZMod q) (p₀' : ZMod q),
      (∀ l i, v' l i =
        (((1 - 2 * ((X i (π₁ 1)).val : ℤ)) : ZMod q) * vseq l)) ∧
      (∀ k, p' k = (((q / 2 : ℕ) : ZMod q) * (p k : ZMod q))) ∧
      p₀' = (((q / 2 : ℕ) : ZMod q) * (p₀ : ZMod q)) ∧
      (∀ g i, s g i =
        (((q / 2 : ℕ) : ZMod q) *
          (∑ l ∈ Finset.Icc 1 (n - 1), lift2 q (Y g (π₂ l)) * lift2 q (Y g (π₂ (l + 1))))) +
        (∑ l ∈ Finset.Icc 1 n, v' l i * lift2 q (Y g l)) +
        (((q / 2 : ℕ) : ZMod q) * lift2 q (Y g (π₂ n)) * lift2 q (X i (π₁ 1))) +
        (((q / 2 : ℕ) : ZMod q) *
          (∑ k ∈ Finset.Icc 1 (t' - 1), lift2 q (X i (π₁ k)) * lift2 q (X i (π₁ (k + 1))))) +
        (((((q / 2 : ℕ) : ZMod q) * (n : ZMod q) - 2 * vseq 0 -
            (∑ l ∈ Finset.Icc 1 n, vseq l)) * lift2 q (X i (π₁ 1)))) +
        (∑ k ∈ Finset.Icc 1 m, p' k * lift2 q (X i k)) + p₀') ∧
      (∀ g i, t g i = s i g + (((q / 2 : ℕ) : ZMod q) * lift2 q (Y g (π₂ 1)))) ∧
      IsZCAP (2 ^ n)
        (2 ^ (m - 1) +
          (∑ α ∈ Finset.Icc (t' + 1) (m - 1), dα α * 2 ^ (α - 1)) + 2 ^ v)
        (2 ^ n) (2 ^ (t' - 1) + 2 ^ v) (arrayOf q s) (arrayOf q t)

end Audit.A3787s7
