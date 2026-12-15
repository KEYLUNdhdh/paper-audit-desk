import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s11

def SymPart {n : ℕ} (p : Nat.Partition n) : ℚ :=
  ∏ i ∈ Finset.Icc 1 n,
    (i : ℚ) ^ (Multiset.count i p.parts) *
      ((Multiset.count i p.parts).factorial : ℚ)

def Znoncol (d n : ℕ) : ℚ :=
  ∑ p : Nat.Partition n,
    (∏ i ∈ Finset.Icc 1 n,
      (i : ℚ) ^ (d * Multiset.count i p.parts) *
        ((d * Multiset.count i p.parts).factorial : ℚ)) /
      (SymPart p) ^ 2

def claim_1 : Prop :=
  ∀ d n : ℕ, 2 ≤ d →
    Znoncol d n =
      ∑ p : Nat.Partition n,
        ∏ i ∈ Finset.Icc 1 n,
          (i : ℚ) ^ ((d - 2) * Multiset.count i p.parts) *
            ((d * Multiset.count i p.parts).factorial : ℚ) /
            ((Multiset.count i p.parts).factorial : ℚ) ^ 2

end Audit.A3132s11
