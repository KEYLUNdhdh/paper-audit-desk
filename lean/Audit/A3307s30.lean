import Mathlib

set_option autoImplicit false

namespace Audit.A3307s30

open Filter

def boundedFun (a : ℕ → ℂ) : Prop := ∃ C : ℝ, ∀ n, ‖a n‖ ≤ C

def claim_1 : Prop :=
  ∀ (J : Type), (Finite J ∨ (Countable J ∧ Infinite J)) →
  ∀ (a : J → ℕ → ℂ), (∀ i, boundedFun (a i)) →
  ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X)
    (S : X → X) (_ : Continuous S)
    (F : J → X → ℂ) (_ : ∀ i, Continuous (F i))
    (x : X), DenseRange (fun n : ℕ => S^[n] x) ∧
    ∀ (i : J) (n : ℕ), a i n = F i (S^[n] x)

end Audit.A3307s30
