import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s2

noncomputable def intervalFinset (x ω : ℝ) : Finset ℕ :=
  Finset.filter (fun n => x / ω < (n : ℝ) ∧ (n : ℝ) ≤ x) (Finset.range (⌊x⌋₊ + 1))
noncomputable def wsum (x ω : ℝ) : ℝ :=
  ∑ n ∈ intervalFinset x ω, (1 : ℝ) / (n : ℝ)
noncomputable def wProb {β : Type*} [DecidableEq β] (x ω : ℝ) (F : ℕ → β) (v : β) : ℝ :=
  (∑ n ∈ intervalFinset x ω, if F n = v then (1 : ℝ) / (n : ℝ) else 0) / wsum x ω
noncomputable def entropyOf {β : Type*} (x ω : ℝ) (F : ℕ → β) : ℝ := by
  letI : DecidableEq β := Classical.decEq β
  exact ∑ v ∈ Finset.image F (intervalFinset x ω),
    wProb x ω F v * Real.log (1 / wProb x ω F v)
noncomputable def mutualInfo {β γ : Type*} (x ω : ℝ) (F : ℕ → β) (G : ℕ → γ) : ℝ :=
  entropyOf x ω F + entropyOf x ω G - entropyOf x ω (fun n => (F n, G n))
def IsCompleteMult (f : ℕ → ℂ) : Prop :=
  ∀ a b : ℕ, f (a * b) = f a * f b
def IsDirChar (q : ℕ) (χ : ℕ → ℂ) : Prop :=
  (∀ n : ℕ, χ (n + q) = χ n) ∧ (∀ a b : ℕ, χ (a * b) = χ a * χ b) ∧
  χ 1 = 1 ∧ (∀ n : ℕ, ¬ Nat.Coprime n q → χ n = 0)
noncomputable def primesLe (x : ℝ) : Finset ℕ :=
  Finset.filter (fun p => p.Prime ∧ (p : ℝ) ≤ x) (Finset.range (⌊x⌋₊ + 1))
noncomputable def pretSum (g1 : ℕ → ℂ) (χ : ℕ → ℂ) (t x : ℝ) : ℝ :=
  ∑ p ∈ primesLe x,
    (1 - (g1 p * star (χ p) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ)
def Nonpret (g1 : ℕ → ℂ) (A x : ℝ) : Prop :=
  ∀ (q : ℕ) (χ : ℕ → ℂ) (t : ℝ),
    1 ≤ q → (q : ℝ) ≤ A → IsDirChar q χ → |t| ≤ A * x → A ≤ pretSum g1 χ t x
noncomputable def PHFinset (ε : ℝ) (H : ℕ) : Finset ℕ :=
  Finset.filter (fun p => p.Prime ∧ ε ^ 2 / 2 * (H : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ ε ^ 2 * (H : ℝ))
    (Finset.range (⌊ε ^ 2 * (H : ℝ)⌋₊ + 1))
noncomputable def PHprod (ε : ℝ) (H : ℕ) : ℕ :=
  ∏ p ∈ PHFinset ε H, p
noncomputable def Xfun (gd : ℕ → ℕ → ℂ) (a H : ℕ) (n : ℕ) : ℕ → ℂ :=
  fun idx => gd (idx / max H 1) (a * n + (idx % max H 1 + 1))
noncomputable def Yfun (ε : ℝ) (H : ℕ) (n : ℕ) : ZMod (PHprod ε H) :=
  (n : ZMod (PHprod ε H))
def claim_1 : Prop :=
  ∀ (ε : ℝ) (a : ℕ) (b h : ℤ) (Hm Hp : ℕ) (A x ω : ℝ),
    ∀ g1 g2 : ℕ → ℂ, ∀ gd : ℕ → ℕ → ℂ,
      0 < ε → 1 ≤ a → h ≠ 0 → Hm ≤ Hp → 1 ≤ Hm →
      A ≤ ω → ω ≤ x → ω ≤ x / Real.log x →
      (∀ n : ℕ, ‖g1 n‖ = 1) → (∀ n : ℕ, ‖g2 n‖ = 1) →
      IsCompleteMult g1 → IsCompleteMult g2 → Nonpret g1 A x →
      (∀ m : ℕ, ‖gd 0 m - g1 m‖ ≤ ε ^ 2) → (∀ m : ℕ, ‖gd 1 m - g2 m‖ ≤ ε ^ 2) →
      ∃ H : ℕ, Hm ≤ H ∧ H ≤ Hp ∧ a ∣ H ∧
        mutualInfo x ω (Xfun gd a H) (Yfun ε H) ≤
          (H : ℝ) / (Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ))))

end Audit.A3478s2
