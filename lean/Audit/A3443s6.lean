import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s6

def cycloClass {K : Type*} [Field K] [DecidableEq K] (alpha : K) (r e i : Nat) : Finset K :=
  (Finset.range r).image fun k => alpha ^ i * (alpha ^ e) ^ k

def gcdValue (p s m e1 : Nat) : Nat :=
  Nat.gcd (((p ^ s) ^ m - 1) / (p ^ s - 1)) e1

def claim_1 : Prop :=
  ∀ (p s m : Nat) [Fact p.Prime] (K Fq : Type) [Field K] [Field Fq] [Fintype K] [Fintype Fq]
    [DecidableEq K] [DecidableEq Fq] (f : Fq →+* K) (alpha : K) (e1 i : Nat),
    Nat.Prime p →
    0 < s →
    0 < m →
    Fintype.card K = (p ^ s) ^ m →
    Fintype.card Fq = p ^ s →
    0 < e1 →
    e1 ∣ ((p ^ s) ^ m - 1) →
    alpha ≠ 0 →
    (∀ x : K, x ≠ 0 → ∃ k : Nat, x = alpha ^ k) →
    i < e1 →
    (((Finset.univ.filter fun y : Fq => y ≠ 0).image f ×ˢ
      cycloClass alpha ((p ^ s) ^ m) e1 i).val.map fun xy => xy.1 * xy.2) =
      (((p ^ s - 1) * gcdValue p s m e1) / e1) •
        (cycloClass alpha ((p ^ s) ^ m) (gcdValue p s m e1) i).val

end Audit.A3443s6
