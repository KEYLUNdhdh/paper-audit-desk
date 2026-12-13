import Mathlib

set_option autoImplicit false

namespace Audit.A2948s8

noncomputable def wordNorm {G : Type*} [Group G] (S : Set G) (g : G) : ℕ :=
  sInf {n : ℕ | ∃ l : List G, l.length = n ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod = g}

def wordBall {G : Type*} [Group G] (S : Set G) (R : ℝ) : Set G :=
  {g : G | (wordNorm S g : ℝ) ≤ R}

def symmetricSet {G : Type*} [Group G] (S : Set G) : Prop :=
  ∀ x ∈ S, x⁻¹ ∈ S

def claim_1 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (G : Type*) [Group G] (H : Subgroup G) [H.Normal] [IsCyclic (G ⧸ H)]
      (R0 d : ℝ) (S S_H : Set G) (e : G),
      1 ≤ R0 → 1 ≤ d → C ^ d ≤ R0 →
      S.Finite → S.Nonempty → symmetricSet S →
      Subgroup.closure S = ⊤ →
      ((wordBall S R0).ncard : ℝ) ≤ R0 ^ d →
      S = S_H ∪ {e, e⁻¹} →
      (∀ x ∈ S_H, x ∈ H) →
      symmetricSet S_H →
      Subgroup.closure S_H = H →
      (∀ x : G ⧸ H, ∃ k : ℤ, (QuotientGroup.mk e) ^ k = x) →
      ∃ St : Set G,
        symmetricSet St ∧
        St ⊆ wordBall S (R0 ^ (1 / 10 : ℝ)) ∩ {g : G | g ∈ H} ∧
        Subgroup.closure St = H ∧
        ∀ (n : ℤ) (h : G), h ∈ H →
          (wordNorm St (e ^ n * h * (e ^ n)⁻¹) : ℝ) ≤
            K * Real.exp ((|n| : ℝ) / R0 ^ (0.01 : ℝ)) *
              (wordNorm St h : ℝ)

end Audit.A2948s8
