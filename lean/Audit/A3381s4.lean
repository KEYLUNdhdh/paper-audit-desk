import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3381s4

def StrictLogConcaveSeq (e : ℕ → ℤ) (n : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i < n → e (i - 1) * e (i + 1) < e i * e i

def NoInternalZerosSeq (e : ℕ → ℤ) (n : ℕ) : Prop :=
  ¬ ∃ i j k : ℕ, i < j ∧ j < k ∧ k ≤ n ∧ e i ≠ 0 ∧ e j = 0 ∧ e k ≠ 0

def SignAlternatingSeq (e : ℕ → ℤ) (n : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ n → 0 ≤ (-1 : ℤ) ^ i * e i

structure ChromaticGraphData where
  vertexType : Type
  graph : SimpleGraph vertexType
  bound : ℕ
  coeff : ℕ → ℤ

def claim_1 : Prop :=
  ∀ D : ChromaticGraphData,
    SignAlternatingSeq D.coeff D.bound ∧
    StrictLogConcaveSeq D.coeff D.bound ∧
    NoInternalZerosSeq D.coeff D.bound

end Audit.A3381s4
