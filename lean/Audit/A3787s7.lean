import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3787s7

def bitOf (m i k : ℕ) : ℕ := (i / 2 ^ (m - k)) % 2
noncomputable def xi (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))
noncomputable def rho1 (A B : ℕ → ℂ) (L : ℕ) (u : ℤ) : ℂ :=
  if 0 ≤ u then ∑ i ∈ Finset.range (L - u.toNat), A (i + u.toNat) * star (B i)
  else ∑ i ∈ Finset.range (L - (-u).toNat), A i * star (B (i + (-u).toNat))
noncomputable def rho2 (A B : ℕ → ℕ → ℂ) (L₁ L₂ : ℕ) (u₁ u₂ : ℤ) : ℂ :=
  if 0 ≤ u₁ ∧ 0 ≤ u₂ then ∑ i ∈ Finset.range (L₁ - u₁.toNat), ∑ g ∈ Finset.range (L₂ - u₂.toNat), A (i + u₁.toNat) (g + u₂.toNat) * star (B i g)
  else if 0 ≤ u₁ ∧ u₂ < 0 then ∑ i ∈ Finset.range (L₁ - u₁.toNat), ∑ g ∈ Finset.range (L₂ - (-u₂).toNat), A (i + u₁.toNat) g * star (B i (g + (-u₂).toNat))
  else if u₁ < 0 ∧ 0 ≤ u₂ then ∑ i ∈ Finset.range (L₁ - (-u₁).toNat), ∑ g ∈ Finset.range (L₂ - u₂.toNat), A i (g + u₂.toNat) * star (B (i + (-u₁).toNat) g)
  else if u₁ < 0 ∧ u₂ < 0 then ∑ i ∈ Finset.range (L₁ - (-u₁).toNat), ∑ g ∈ Finset.range (L₂ - (-u₂).toNat), A i g * star (B (i + (-u₁).toNat) (g + (-u₂).toNat))
  else 0
def IsZCP (A B : ℕ → ℂ) (L Z : ℕ) : Prop :=
  Z ≤ L ∧ ∀ u : ℤ, -(Z : ℤ) < u → u < (Z : ℤ) →
    rho1 A A L u + rho1 B B L u = if u = 0 then 2 * (L : ℂ) else 0
def IsZCAP (C D : ℕ → ℕ → ℂ) (L₁ L₂ Z₁ Z₂ : ℕ) : Prop :=
  Z₁ ≤ L₁ ∧ Z₂ ≤ L₂ ∧ ∀ u₁ u₂ : ℤ, |u₁| < (Z₁ : ℤ) → |u₂| < (Z₂ : ℤ) →
    rho2 C C L₁ L₂ u₁ u₂ + rho2 D D L₁ L₂ u₁ u₂ =
      if u₁ = 0 ∧ u₂ = 0 then 2 * (L₁ : ℂ) * (L₂ : ℂ) else 0
def GDJPair (q n : ℕ) (π₂ : ℕ → ℕ) (v : ℕ → ZMod q) (c d : ℕ → ZMod q) : Prop :=
  (∀ g : ℕ, c g = (((q / 2 : ℕ) : ZMod q) *
      ∑ l ∈ Finset.Icc 1 (n - 1), (↑(bitOf n g (π₂ l)) : ZMod q) * (↑(bitOf n g (π₂ (l + 1))) : ZMod q) +
      ∑ l ∈ Finset.Icc 1 n, v l * (↑(bitOf n g l) : ZMod q) + v 0) ∧
    ∀ g : ℕ, d g = c g + (((q / 2 : ℕ) : ZMod q) * (↑(bitOf n g (π₂ 1)) : ZMod q)))
def claim_1 : Prop :=
  ∀ (q m n tp v : ℕ) (dα : ℕ → ZMod 2) (π₁ π₂ : ℕ → ℕ)
    (p : ℕ → ZMod 2) (vl : ℕ → ZMod q) (vp : ℕ → ℕ → ZMod q) (pp : ℕ → ZMod q)
    (a b : ℕ → ZMod 2) (c d : ℕ → ZMod q) (s t : ℕ → ℕ → ZMod q),
    0 < q → v < tp → tp < m →
    (∀ k : ℕ, 1 ≤ k → k ≤ m → 1 ≤ π₁ k ∧ π₁ k ≤ m) →
    (∀ k₁ k₂ : ℕ, 1 ≤ k₁ → k₁ ≤ m → 1 ≤ k₂ → k₂ ≤ m → π₁ k₁ = π₁ k₂ → k₁ = k₂) →
    (∀ l : ℕ, 1 ≤ l → l ≤ n → 1 ≤ π₂ l ∧ π₂ l ≤ n) →
    (∀ l₁ l₂ : ℕ, 1 ≤ l₁ → l₁ ≤ n → 1 ≤ l₂ → l₂ ≤ n → π₂ l₁ = π₂ l₂ → l₁ = l₂) →
    IsZCP (fun i => xi 2 ^ (a i).val) (fun i => xi 2 ^ (b i).val)
      (2 ^ (m - 1) + ∑ α ∈ Finset.Icc (tp + 1) (m - 1), (dα α).val * 2 ^ (α - 1) + 2 ^ v)
      (2 ^ (tp - 1) + 2 ^ v) →
    GDJPair q n π₂ vl c d →
    (∀ i : ℕ, a i =
      ∑ k ∈ Finset.Icc 1 (tp - 1), (↑(bitOf m i (π₁ k)) : ZMod 2) * (↑(bitOf m i (π₁ (k + 1))) : ZMod 2) +
      ∑ k ∈ Finset.Icc 1 m, p k * (↑(bitOf m i k) : ZMod 2) + p 0) →
    (∀ i : ℕ, b i = a i + (↑(bitOf m i (π₁ 1)) : ZMod 2)) →
    (∀ g : ℕ, c g = (((q / 2 : ℕ) : ZMod q) *
      ∑ l ∈ Finset.Icc 1 (n - 1), (↑(bitOf n g (π₂ l)) : ZMod q) * (↑(bitOf n g (π₂ (l + 1))) : ZMod q) +
      ∑ l ∈ Finset.Icc 1 n, vl l * (↑(bitOf n g l) : ZMod q) + vl 0)) →
    (∀ g : ℕ, d g = c g + (((q / 2 : ℕ) : ZMod q) * (↑(bitOf n g (π₂ 1)) : ZMod q))) →
    (∀ k : ℕ, 0 ≤ k → k < m → pp k = (((q / 2 : ℕ) : ZMod q) * ((p k).val : ZMod q))) →
    pp 0 = (((q / 2 : ℕ) : ZMod q) * ((p 0).val : ZMod q)) →
    (∀ (i l : ℕ), 0 ≤ l → l < n →
      vp i l = (1 - 2 * (↑(bitOf m i (π₁ 1)) : ZMod q)) * vl l) →
    (∀ g i : ℕ, s g i = (((q / 2 : ℕ) : ZMod q) *
      ∑ l ∈ Finset.Icc 1 (n - 1), (↑(bitOf n g (π₂ l)) : ZMod q) * (↑(bitOf n g (π₂ (l + 1))) : ZMod q) +
      ∑ l ∈ Finset.Icc 1 n, vp i l * (↑(bitOf n g l) : ZMod q) +
      (((q / 2 : ℕ) : ZMod q) * (↑(bitOf n g (π₂ n)) : ZMod q) * (↑(bitOf m i (π₁ 1)) : ZMod q)) +
      (((q / 2 : ℕ) : ZMod q) *
        ∑ k ∈ Finset.Icc 1 (tp - 1), (↑(bitOf m i (π₁ k)) : ZMod q) * (↑(bitOf m i (π₁ (k + 1))) : ZMod q)) +
      ((((q / 2 : ℕ) : ZMod q) * (n : ZMod q) - 2 * vl 0 -
        ∑ l ∈ Finset.Icc 1 n, vl l) * (↑(bitOf m i (π₁ 1)) : ZMod q)) +
      ∑ k ∈ Finset.Icc 1 m, pp k * (↑(bitOf m i k) : ZMod q) + pp 0) ∧
    (∀ g i : ℕ, t g i = s i g + (((q / 2 : ℕ) : ZMod q) * (↑(bitOf n g (π₂ 1)) : ZMod q))) ∧
    IsZCAP (fun g i => xi q ^ (s g i).val) (fun g i => xi q ^ (t g i).val)
      (2 ^ n) (2 ^ (m - 1) + ∑ α ∈ Finset.Icc (tp + 1) (m - 1), (dα α).val * 2 ^ (α - 1) + 2 ^ v)
      (2 ^ n) (2 ^ (tp - 1) + 2 ^ v))

end Audit.A3787s7
