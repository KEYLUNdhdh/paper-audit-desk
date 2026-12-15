import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3075s1

def claim_1 : Prop :=
  ∀ (p m s n d : ℕ) (Fq Fs Fn Fsn : Type) [Field Fq] [Field Fs] [Field Fn] [Field Fsn]
    [Algebra Fq Fs] [Algebra Fq Fn] [Algebra Fq Fsn] [Algebra Fs Fsn] [Algebra Fn Fsn]
    [IsScalarTower Fq Fs Fsn] [IsScalarTower Fq Fn Fsn]
    [Finite Fq] [Finite Fs] [Finite Fn] [Finite Fsn],
    Nat.Prime p → 0 < m → 0 < s → 0 < n → 0 < d →
    Nat.gcd n s = 1 → d < n →
    Nat.card Fq = p ^ m → Nat.card Fs = (p ^ m) ^ s →
    Nat.card Fn = (p ^ m) ^ n → Nat.card Fsn = (p ^ m) ^ (s * n) →
    ∀ U : Submodule Fs Fsn, Module.finrank Fs ↥U = d →
      Module.finrank Fq ↥((U.restrictScalars Fq).comap ((Algebra.linearMap Fn Fsn).restrictScalars Fq)) ≤ d

end Audit.A3075s1
