import Mathlib

set_option autoImplicit false

namespace Audit.A3348s64

def Ncount (F : Type*) [Field F] [DecidableEq F] [Fintype F] (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  ((D.powersetCard k).filter (fun s => ∑ x ∈ s, x = b)).card

def R1 (j : ℕ) : ℤ :=
  -(-1 : ℤ) ^ (j / 2) * (Nat.choose 63 (j / 2) : ℤ)

def Rc : ℕ → ℕ → ℤ
  | 0, _ => 0
  | 1, k => R1 k
  | c + 2, k => ∑ j ∈ Finset.range (k + 1), Rc (c + 1) j

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [DecidableEq F] [Fintype F],
    Fintype.card F = 128 →
    CharP F 2 →
    ∀ ω : F,
      (∀ x : F, x ≠ 0 → ∃ n : ℕ, ω ^ n = x) →
      LinearIndependent (⊥ : Subfield F) ![1, ω, ω ^ 2, ω ^ 3] →
      Rc 4 5 = -6840 ∧
      Ncount F (Finset.univ \ {0, ω, ω ^ 2, ω ^ 3}) 5 1 = 1759038

end Audit.A3348s64
