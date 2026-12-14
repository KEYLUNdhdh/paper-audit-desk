import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3381s2

def StrictLogConcaveSeq (e : ℕ → ℤ) (n : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i < n → e (i - 1) * e (i + 1) < e i * e i

def NoInternalZerosSeq (e : ℕ → ℤ) (n : ℕ) : Prop :=
  ¬ ∃ i j k : ℕ, i < j ∧ j < k ∧ k ≤ n ∧ e i ≠ 0 ∧ e j = 0 ∧ e k ≠ 0

def NonnegativeSeq (e : ℕ → ℤ) (n : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ n → 0 ≤ e i

structure MatroidCharZeroData where
  groundType : Type
  matroidType : Type
  representableCharZero : Prop
  dim : ℕ
  fMatroidComplex : ℕ → ℤ
  fBrokenCircuitComplex : ℕ → ℤ

def claim_1 : Prop :=
  ∀ D : MatroidCharZeroData,
    D.representableCharZero →
    (NonnegativeSeq D.fMatroidComplex (D.dim + 1) ∧
      StrictLogConcaveSeq D.fMatroidComplex (D.dim + 1) ∧
      NoInternalZerosSeq D.fMatroidComplex (D.dim + 1)) ∧
    (NonnegativeSeq D.fBrokenCircuitComplex (D.dim + 1) ∧
      StrictLogConcaveSeq D.fBrokenCircuitComplex (D.dim + 1) ∧
      NoInternalZerosSeq D.fBrokenCircuitComplex (D.dim + 1))

end Audit.A3381s2
