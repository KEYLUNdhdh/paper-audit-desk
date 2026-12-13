import Mathlib

set_option autoImplicit false

namespace Audit.A2862s2

structure Matroid (n : Nat) where
  rankFunction : Finset (Fin (n + 1)) → Nat
  r : Nat
  rankFunction_empty : rankFunction ∅ = 0
  rankFunction_le : ∀ F, rankFunction F ≤ r + 1
  rankFunction_top : ∃ F, rankFunction F = r + 1
  simple : Prop

structure ChowClass where
  value : Int

def oneClass : ChowClass := ⟨1⟩

def cup (a b : ChowClass) : ChowClass :=
  ⟨a.value * b.value⟩

structure IntersectionTheory (n : Nat) where
  alpha : ChowClass
  delta : Matroid n → ChowClass
  trunc : Nat → Matroid n → ChowClass

def claim_1 : Prop :=
  ∀ (n : Nat) (T : IntersectionTheory n) (M : Matroid n),
    M.simple → 1 ≤ M.r →
      cup T.alpha (T.delta M) = T.trunc (M.r - 1) M

end Audit.A2862s2
