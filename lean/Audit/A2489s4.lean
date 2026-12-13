import Mathlib

set_option autoImplicit false

namespace Audit.A2489s4

def trMap (m : ℕ) {K : Type*} [Field K] (x : K) : K :=
  ∑ i ∈ Finset.range m, x ^ (2 ^ i)

def claim_1 : Prop :=
  ∀ (m : ℕ), 0 < m →
    ∀ (K : Type*) [Field K] [Fintype K], Fintype.card K = 2 ^ m →
      ∀ (u v : K), u ≠ 0 →
        ((∃ x : K, x ^ 2 + u * x + v = 0) ↔ trMap m (v / u ^ 2) = 0)

end Audit.A2489s4
