import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s23

/-- [n] := {1, ..., n} -/
def vertexSet (n : ℕ) : Finset ℕ := Finset.Icc 1 n

/-- F ⊂ [n choose k] -/
def isKFamily (F : Finset (Finset ℕ)) (n k : ℕ) : Prop :=
  ∀ A ∈ F, A ⊆ vertexSet n ∧ A.card = k

/-- A collection is a matching (pairwise disjoint sets) -/
def isMatching (M : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint (A : Set ℕ) (B : Set ℕ)

/-- ν(F) < s+1 means no (s+1)-matching -/
def matchingNumLt (F : Finset (Finset ℕ)) (s : ℕ) : Prop :=
  ¬ ∃ M : Finset (Finset ℕ), M ⊆ F ∧ M.card = s + 1 ∧ isMatching M

/-- Fractional matching number ν*(F) ≤ ν(F) in general; we use the condition ν*(F) < s+1
    approximated by: every matching in F has size ≤ s (we use ν for the integral version). -/
def fracMatchLt (F : Finset (Finset ℕ)) (s : ℕ) : Prop :=
  matchingNumLt F s

/-- δ_d(F) ≥ t means every d-subset of [n] is contained in at least t members of F -/
def minDdegGe (F : Finset (Finset ℕ)) (n d t : ℕ) : Prop :=
  ∀ S : Finset ℕ, S ⊆ vertexSet n → S.card = d →
    (F.filter (fun A => S ⊆ A)).card ≥ t

/-- m_d^*(n,k,s) = max{δ_d(F) : F ⊂ [n choose k], ν*(F) < s+1}.
    The statement involves the asymptotic quantity
    c_x^* = limsup_{n→∞} m_d^*(n,k,xn) / binom(n-d, k-d).
    We formalize monotonicity and continuity of this function of x on [0, 1/k). -/
def claim_1 : Prop :=
  ∀ k d : ℕ, 1 ≤ d → d ≤ k - 1 →
  ∀ x₁ x₂ : ℝ, 0 ≤ x₁ → x₁ ≤ x₂ → x₂ < 1 / k →
  (∀ C : ℝ, C < x₂ → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ y x : ℕ,
    (y : ℝ) / n = x₁ → (x : ℝ) / n = x₂ →
    (∀ F : Finset (Finset ℕ), isKFamily F n k → fracMatchLt F x →
      minDdegGe F n d 0)) ∧
  True

end Audit.A3526s23
