import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s9

noncomputable def intervalFinset5 (x w : ℝ) : Finset ℕ :=
  (Finset.range (Nat.ceil x + 1)).filter (fun n => x / w < (n : ℝ) ∧ (n : ℝ) ≤ x ∧ 0 < n)
noncomputable def gInt5 (g : ℕ → ℂ) (z : ℤ) : ℂ :=
  if 0 ≤ z then g z.toNat else 0
noncomputable def multFun5 (g : ℕ → ℂ) : Prop :=
  ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → Nat.Coprime m n → g (m * n) = g m * g n
noncomputable def nonpret5 (g1 : ℕ → ℂ) (A x : ℝ) : Prop :=
  ∀ (chi : ℕ → ℂ) (q : ℕ), q ≤ Nat.ceil A →
    (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → Nat.Coprime m n → chi (m * n) = chi m * chi n) →
    (∀ n : ℕ, chi (n + q) = chi n) →
    ∀ t : ℝ, |t| ≤ A * x →
      A ≤ ∑ p ∈ (Finset.range (Nat.ceil x + 1)).filter Nat.Prime,
        (1 - (g1 p * starRingEnd ℂ (chi p) *
          Complex.exp (-(t : ℂ) * Complex.I * Real.log (p : ℝ))).re) / (p : ℝ)
noncomputable def bound5 (a1 a2 : ℕ) (b1 b2 : ℤ) (eps x w : ℝ) (g1 g2 : ℕ → ℂ) : Prop :=
  ‖∑ n ∈ intervalFinset5 x w,
      gInt5 g1 ((a1 : ℤ) * (n : ℤ) + b1) * gInt5 g2 ((a2 : ℤ) * (n : ℤ) + b2) / (n : ℂ)‖ ≤
    eps * Real.log w
noncomputable def unitCase5 (a1 a2 : ℕ) (b1 b2 : ℤ) (eps : ℝ) : Prop :=
  ∃ A0 : ℝ, ∀ A x w : ℝ, A0 ≤ A → w ≤ x → A ≤ w →
    ∀ g1 g2 : ℕ → ℂ, multFun5 g1 → multFun5 g2 →
      (∀ n : ℕ, ‖g1 n‖ = 1) → (∀ n : ℕ, ‖g2 n‖ = 1) →
      nonpret5 g1 A x → bound5 a1 a2 b1 b2 eps x w g1 g2
noncomputable def generalCase5 (a1 a2 : ℕ) (b1 b2 : ℤ) (eps : ℝ) : Prop :=
  ∃ A0 : ℝ, ∀ A x w : ℝ, A0 ≤ A → w ≤ x → A ≤ w →
    ∀ g1 g2 : ℕ → ℂ, multFun5 g1 → multFun5 g2 →
      (∀ n : ℕ, ‖g1 n‖ ≤ 1) → (∀ n : ℕ, ‖g2 n‖ ≤ 1) →
      nonpret5 g1 A x → bound5 a1 a2 b1 b2 eps x w g1 g2
noncomputable def claim_1 : Prop :=
  ∀ (a1 a2 : ℕ) (b1 b2 : ℤ) (eps : ℝ),
    0 < eps → (a1 : ℤ) * b2 - (a2 : ℤ) * b1 ≠ 0 →
    unitCase5 a1 a2 b1 b2 eps → generalCase5 a1 a2 b1 b2 eps

end Audit.A3478s9
