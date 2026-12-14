import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s2

def cDeltaLe2 (K : Type) [Field K] [Fintype K] (F : K → K) (c : K) : Prop :=
  ∀ a b : K, {x : K | F (x + a) - c * F x = b}.ncard ≤ 2

def inD0 (K : Type) [Field K] (ω : K) (l : ℕ) (y : K) : Prop :=
  ∃ j : ℕ, y = ω ^ (l * j)

def primitiveElt (K : Type) [Field K] (ω : K) : Prop :=
  ∀ y : K, y ≠ 0 → ∃ j : ℕ, y = ω ^ j

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p m l : ℕ) (ω u c : K),
    p.Prime →
    0 < m →
    Fintype.card K = p ^ m →
    CharP K p →
    1 < l →
    l ∣ (Fintype.card K - 1) →
    primitiveElt K ω →
    u ≠ 1 →
    u ≠ 1 - (l : K) →
    c ≠ 1 →
    ((inD0 K ω l (1 - (l : K) / ((1 - c) * (u + (l : K) - 1))) ∧
      inD0 K ω l (1 + (l : K) / ((1 - c) * (u - 1)))) ∨
     (inD0 K ω l (1 + c * (l : K) / ((1 - c) * (u + (l : K) - 1))) ∧
      inD0 K ω l (1 - c * (l : K) / ((1 - c) * (u - 1))))) →
    cDeltaLe2 K (fun x : K => x * ((∑ i ∈ Finset.Icc 1 (l - 1), x ^ ((Fintype.card K - 1) / l * i)) + u)) c

end Audit.A3475s2
