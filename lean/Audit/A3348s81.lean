import Mathlib

set_option autoImplicit false

namespace Audit.A3348s81

def esymm (F : Type) [Field F] [Fintype F] [DecidableEq F] (t : ℕ) (x : Fin (t + 1) → F) : F := 0
def elemSymm (F : Type) [Field F] [DecidableEq F] {N : ℕ} (t : ℕ) (x : Fin N → F) : F :=
  ∑ s ∈ Finset.univ.powersetCard t, ∏ i ∈ s, x i
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p q n k m : ℕ) [CharP F p] [Fact p.Prime],
    q = Fintype.card F → p = ringChar F → 0 < n → 1 ≤ k → k ≤ n → 1 ≤ m → m ≤ k →
    ∀ (D : Finset F), D.card = n →
    ∀ (u : Polynomial F) (bseq : ℕ → F),
      u.Monic → u.natDegree = k + m → 0 ≤ m → m ≤ n - k →
      u = Polynomial.X ^ (k + m) +
        ∑ j : Fin (k + m), Polynomial.C ((-1 : F) ^ (j.val + 1) * bseq (j.val + 1)) *
          Polynomial.X ^ (k + m - (j.val + 1)) →
      ((∃ (v : Polynomial F) (x : Fin (k + m) → F),
          (v.natDegree ≤ k - 1 ∨ v = 0) ∧ Function.Injective x ∧
          (∀ i, x i ∈ D) ∧ u - v = ∏ i, (Polynomial.X - Polynomial.C (x i))) ↔
       (∃ x : Fin (k + m) → F, Function.Injective x ∧ (∀ i, x i ∈ D) ∧
          ∀ t, 1 ≤ t → t ≤ m → elemSymm F t x = bseq t))

end Audit.A3348s81
