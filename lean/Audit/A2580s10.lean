import Mathlib

set_option autoImplicit false

namespace Audit.A2580s10

def IsRealRooted (p : Polynomial ℝ) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, Polynomial.eval z (Polynomial.map (algebraMap ℝ ℂ) p) = 0 → ∃ r : ℝ, (r : ℂ) = z

def Interlaces (g f : Polynomial ℝ) : Prop :=
  ∃ (n : ℕ) (b0 a0 : ℝ) (b a : ℕ → ℝ),
    0 < n ∧ b0 ≠ 0 ∧ a0 ≠ 0 ∧
    f = Polynomial.C b0 * Finset.prod (Finset.range n) (fun i => Polynomial.X - Polynomial.C (b i)) ∧
    g = Polynomial.C a0 * Finset.prod (Finset.range (n - 1)) (fun i => Polynomial.X - Polynomial.C (a i)) ∧
    IsRealRooted g ∧ IsRealRooted f ∧
    ∀ i : ℕ, i < n - 1 → b i ≤ a i ∧ a i ≤ b (i + 1)

def CommonInterlacing {k : ℕ} (f : Fin k → Polynomial ℝ) : Prop :=
  ∃ g : Polynomial ℝ, ∀ i : Fin k, Interlaces g (f i)

def LargestRootLE (p q : Polynomial ℝ) : Prop :=
  sSup {x : ℝ | Polynomial.IsRoot p x} ≤ sSup {x : ℝ | Polynomial.IsRoot q x}

def claim_1 : Prop :=
  ∀ (k : ℕ) (f : Fin k → Polynomial ℝ),
    0 < k →
    (∀ i j : Fin k, (f i).natDegree = (f j).natDegree) →
    (∀ i : Fin k, IsRealRooted (f i)) →
    (∀ i : Fin k, 0 < (f i).leadingCoeff) →
    CommonInterlacing f →
    ∃ i : Fin k, LargestRootLE (f i) (Finset.sum Finset.univ f)

end Audit.A2580s10
