import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3787s9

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
noncomputable def arrayOf (q : ℕ) (a : ℕ → ℕ → ZMod q) : ℕ → ℕ → ℂ :=
  fun i g => xiVal q ^ (a i g).val
noncomputable def flatSeq (L₂ : ℕ) (C : ℕ → ℕ → ℂ) : ℕ → ℂ :=
  fun k => C (k / L₂) (k % L₂)
noncomputable def IsZCP (L Z : ℕ) (A B : ℕ → ℂ) : Prop :=
  Z ≤ L ∧ ∀ u : ℤ, |u| < (Z : ℤ) →
    rho1 L A u + rho1 L B u = if u = 0 then ((2 * L : ℕ) : ℂ) else 0
noncomputable def IsZCAP (L₁ L₂ Z₁ Z₂ : ℕ) (C D : ℕ → ℕ → ℂ) : Prop :=
  ∀ u₁ u₂ : ℤ, |u₁| < (Z₁ : ℤ) → |u₂| < (Z₂ : ℤ) →
    rho2 L₁ L₂ C u₁ u₂ + rho2 L₁ L₂ D u₁ u₂ =
      if u₁ = 0 ∧ u₂ = 0 then ((2 * L₁ * L₂ : ℕ) : ℂ) else 0
def claim_1 : Prop :=
  ∀ (q m n : ℕ) (π : ℕ → ℕ)
    (X Y : ℕ → ℕ → ZMod 2)
    (f : ℕ → ℕ → ZMod q) (vseq : ℕ → ZMod q),
    0 < q → 0 ≤ n → n ≤ m →
    (∀ l, l ≤ m → vseq l = vseq l) →
    (∀ k, 1 ≤ k → k ≤ 4 → k ≤ 4) →
    (∀ l, 1 ≤ l → l ≤ m → 1 ≤ π l ∧ π l ≤ m) →
    (∀ l₁ l₂, 1 ≤ l₁ → l₁ ≤ m → 1 ≤ l₂ → l₂ ≤ m → π l₁ = π l₂ → l₁ = l₂) →
    (∀ i g, f i g =
      (((q / 2 : ℕ) : ZMod q) *
        (∑ l ∈ Finset.Icc 1 (m - 1), lift2 q (Y g (π l)) * lift2 q (Y g (π (l + 1))))) +
      (∑ l ∈ Finset.Icc 1 m, vseq l * lift2 q (Y g l)) + vseq 0 +
      (((q / 2 : ℕ) : ZMod q) *
        (lift2 q (X i 1) + lift2 q (X i 2) +
          lift2 q (X i 1) * lift2 q (X i 2) +
          lift2 q (X i 1) * lift2 q (X i 3) +
          lift2 q (X i 2) * lift2 q (X i 4) +
          lift2 q (X i 1) * lift2 q (X i 2) * lift2 q (X i 4))) +
      (((q / 2 : ℕ) : ZMod q) * (m : ZMod q) +
          (((q / 2 : ℕ) : ZMod q) * lift2 q (Y g (π m))) -
          2 * (∑ l ∈ Finset.Icc 1 m, vseq l * lift2 q (Y g l)) -
          (∑ l ∈ Finset.Icc 1 m, vseq l) - 2 * vseq 0) *
        (lift2 q (X i 1) + lift2 q (X i 4) +
          lift2 q (X i 1) * lift2 q (X i 2) +
          lift2 q (X i 2) * lift2 q (X i 3) +
          lift2 q (X i 2) * lift2 q (X i 4) +
          lift2 q (X i 3) * lift2 q (X i 4) +
          lift2 q (X i 1) * lift2 q (X i 4) +
          lift2 q (X i 1) * lift2 q (X i 2) * lift2 q (X i 3) +
          lift2 q (X i 1) * lift2 q (X i 3) * lift2 q (X i 4))) →
    ∃ (s t : ℕ → ℕ → ZMod q) (L₁ L₂ Z₁ Z₂ N : ℕ),
      s = f ∧
      (∀ i g, t i g = f i g + (((q / 2 : ℕ) : ZMod q) * lift2 q (Y g (π 1)))) ∧
      L₁ * L₂ = 14 * 2 ^ m ∧
      Z₁ * Z₂ = 12 * 2 ^ m ∧
      N = L₁ * L₂ ∧
      N = 14 * 2 ^ m ∧
      ((Z₁ * Z₂ : ℕ) : ℚ) / ((L₁ * L₂ : ℕ) : ℚ) = 6 / 7 ∧
      L₂ = Z₂ ∧
      L₁ = 14 * 2 ^ n ∧ L₂ = 2 ^ (m - n) ∧
      Z₁ = 12 * 2 ^ n ∧ Z₂ = 2 ^ (m - n) ∧
      0 ≤ n ∧ n ≤ m ∧
      IsZCAP L₁ L₂ Z₁ Z₂ (arrayOf q s) (arrayOf q t) ∧
      (n = m → IsZCP (14 * 2 ^ m) (12 * 2 ^ m)
        (flatSeq L₂ (arrayOf q s)) (flatSeq L₂ (arrayOf q t)))

end Audit.A3787s9
