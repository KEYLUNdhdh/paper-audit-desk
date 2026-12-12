import Mathlib

set_option autoImplicit false

namespace Audit.A2678s11

def IsRealRooted (p : Polynomial ℝ) : Prop :=
  ∃ (n : ℕ) (a0 : ℝ) (a : ℕ → ℝ),
    a0 ≠ 0 ∧
    p = Polynomial.C a0 * ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (a i))

def Interlaces (g f : Polynomial ℝ) : Prop :=
  ∃ (n : ℕ) (α0 β0 : ℝ) (α β : ℕ → ℝ),
    α0 ≠ 0 ∧ β0 ≠ 0 ∧
    g = Polynomial.C α0 * ∏ i ∈ Finset.range (n - 1), (Polynomial.X - Polynomial.C (α i)) ∧
    f = Polynomial.C β0 * ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (β i)) ∧
    ∀ i : ℕ, i < n - 1 → β i ≤ α i ∧ α i ≤ β (i + 1)

def HasCommonInterlacing {ι : Type} (F : ι → Polynomial ℝ) : Prop :=
  ∃ g : Polynomial ℝ, ∀ t : ι, Interlaces g (F t)

noncomputable def MarginalPoly {m : ℕ} {S : Fin m → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (f : (∀ i, S i) → Polynomial ℝ) {k : ℕ} (hk : k ≤ m)
    (s : ∀ i : Fin k, S ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) : Polynomial ℝ :=
  ∑ u ∈ Finset.univ.filter
    (fun u => ∀ i : Fin k, u ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ = s i), f u

def extendAssignment {m : ℕ} {S : Fin m → Type} {k : ℕ} (hk : k < m)
    (s : ∀ i : Fin k, S ⟨i.1, Nat.lt_trans i.2 hk⟩) (t : S ⟨k, hk⟩) :
    ∀ i : Fin (k + 1), S ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ :=
  Fin.lastCases t s

def IsInterlacingFamily {m : ℕ} {S : Fin m → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (f : (∀ i, S i) → Polynomial ℝ) : Prop :=
  ∃ n : ℕ,
    (∀ s, (f s).natDegree = n ∧ 0 < (f s).leadingCoeff ∧ IsRealRooted (f s)) ∧
    ∀ k : ℕ, ∀ hk : k < m, ∀ s : ∀ i : Fin k, S ⟨i.1, Nat.lt_trans i.2 hk⟩,
      HasCommonInterlacing
        (fun t : S ⟨k, hk⟩ => MarginalPoly f hk (extendAssignment hk s t))

def IsLargestRoot (p : Polynomial ℝ) (r : ℝ) : Prop :=
  p.eval r = 0 ∧ ∀ x : ℝ, p.eval x = 0 → x ≤ r

def claim_1 : Prop :=
  ∀ (m : ℕ) (S : Fin m → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (f : (∀ i, S i) → Polynomial ℝ), IsInterlacingFamily f →
    ∃ s : ∀ i, S i, ∃ r1 : ℝ, ∃ r0 : ℝ,
      IsLargestRoot (f s) r1 ∧ IsLargestRoot (∑ t, f t) r0 ∧ r1 ≤ r0

end Audit.A2678s11
