import Mathlib

set_option autoImplicit false

namespace Audit.A2568s11

noncomputable def largestRoot (p : Polynomial ℝ) : ℝ :=
  sSup {x | Polynomial.eval x p = 0}
def RealRootedDegree (n : ℕ) (p : Polynomial ℝ) : Prop :=
  ∃ a : ℝ, ∃ r : ℕ → ℝ, 0 < a ∧ Monotone r ∧
    p = Polynomial.C a * ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (r i))
def Interlaces (g f : Polynomial ℝ) : Prop :=
  ∃ n : ℕ, ∃ a b : ℝ, ∃ α β : ℕ → ℝ,
    a ≠ 0 ∧ b ≠ 0 ∧ Monotone α ∧ Monotone β ∧
    g = Polynomial.C a * ∏ i ∈ Finset.range (n - 1), (Polynomial.X - Polynomial.C (α i)) ∧
    f = Polynomial.C b * ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (β i)) ∧
    ∀ i : ℕ, i + 1 < n → β i ≤ α i ∧ α i ≤ β (i + 1)
def HasCommonInterlacing {τ : Type} (F : τ → Polynomial ℝ) : Prop :=
  ∃ g : Polynomial ℝ, ∀ t : τ, Interlaces g (F t)
noncomputable def prefixSum {m : ℕ} {S : Fin m → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (f : (∀ i, S i) → Polynomial ℝ) (k : ℕ) (hk : k ≤ m)
    (p : ∀ i : Fin k, S (Fin.castLE hk i)) : Polynomial ℝ := by
  classical
  exact ∑ s ∈ Finset.univ.filter (fun s => ∀ i : Fin k, s (Fin.castLE hk i) = p i), f s
def extendPrefix {m : ℕ} {S : Fin m → Type} {k : ℕ} (hk : k < m)
    (p : ∀ i : Fin k, S (Fin.castLE (Nat.le_of_lt hk) i)) (t : S ⟨k, hk⟩) :
    ∀ i : Fin (k + 1), S (Fin.castLE (Nat.succ_le_of_lt hk) i) :=
  Fin.lastCases t p
def IsInterlacingFamily {m : ℕ} {S : Fin m → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (f : (∀ i, S i) → Polynomial ℝ) : Prop :=
  (∃ n : ℕ, ∀ s : ∀ i, S i, RealRootedDegree n (f s) ∧ 0 < (f s).leadingCoeff) ∧
  ∀ k : ℕ, ∀ hk : k < m,
    ∀ p : ∀ i : Fin k, S (Fin.castLE (Nat.le_of_lt hk) i),
      HasCommonInterlacing (fun t : S ⟨k, hk⟩ =>
        prefixSum f (k + 1) (Nat.succ_le_of_lt hk) (extendPrefix hk p t))
def claim_1 : Prop :=
  ∀ (m : ℕ) (S : Fin m → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (f : (∀ i, S i) → Polynomial ℝ),
    IsInterlacingFamily f →
    ∃ s : ∀ i, S i, largestRoot (f s) ≤ largestRoot (∑ t : ∀ i, S i, f t)

end Audit.A2568s11
