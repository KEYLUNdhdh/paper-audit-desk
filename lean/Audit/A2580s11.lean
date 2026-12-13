import Mathlib

set_option autoImplicit false

namespace Audit.A2580s11

def RealRootedPoly (p : Polynomial ℝ) : Prop :=
  p ≠ 0 ∧ Multiset.card p.roots = p.natDegree

def InterlacesPoly (g f : Polynomial ℝ) : Prop :=
  ∃ (k : ℕ) (a0 b0 : ℝ) (a : Fin k → ℝ) (b : Fin (k + 1) → ℝ),
    a0 ≠ 0 ∧ b0 ≠ 0 ∧
    (∀ i : Fin k, b (Fin.castSucc i) ≤ a i ∧ a i ≤ b i.succ) ∧
    g = Polynomial.C a0 * ∏ i : Fin k, (Polynomial.X - Polynomial.C (a i)) ∧
    f = Polynomial.C b0 * ∏ i : Fin (k + 1), (Polynomial.X - Polynomial.C (b i))

def HasCommonInterlacingPoly {ι : Type} (f : ι → Polynomial ℝ) : Prop :=
  ∃ g : Polynomial ℝ, ∀ i : ι, InterlacesPoly g (f i)

def IsLargestRootPoly (p : Polynomial ℝ) (r : ℝ) : Prop :=
  Polynomial.eval r p = 0 ∧ ∀ s : ℝ, Polynomial.eval s p = 0 → s ≤ r

noncomputable def PrefixSumPoly {m : ℕ} {S : Fin m → Type} [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] (f : (∀ i, S i) → Polynomial ℝ) (k : ℕ)
    (s : ∀ i, S i) : Polynomial ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : ∀ i, S i => ∀ i : Fin m, i.val < k → t i = s i), f t

noncomputable def EmptySumPoly {m : ℕ} {S : Fin m → Type} [∀ i, Fintype (S i)]
    (f : (∀ i, S i) → Polynomial ℝ) : Polynomial ℝ :=
  ∑ t : ∀ i, S i, f t

def IsInterlacingFamilyPoly {m n : ℕ} {S : Fin m → Type} [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] (f : (∀ i, S i) → Polynomial ℝ) : Prop :=
  (∀ s : ∀ i, S i, RealRootedPoly (f s) ∧ (f s).natDegree = n ∧
    0 < (f s).leadingCoeff) ∧
  ∀ (k : ℕ) (hk : k < m) (s : ∀ i, S i),
    HasCommonInterlacingPoly
      (fun t : S ⟨k, hk⟩ => PrefixSumPoly f (k + 1) (Function.update s ⟨k, hk⟩ t))

def claim_1 : Prop :=
  ∀ (m n : ℕ) (S : Fin m → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (f : (∀ i, S i) → Polynomial ℝ),
    IsInterlacingFamilyPoly (n := n) f →
    ∃ s : ∀ i, S i, ∃ a b : ℝ,
      IsLargestRootPoly (f s) a ∧ IsLargestRootPoly (EmptySumPoly f) b ∧ a ≤ b

end Audit.A2580s11
