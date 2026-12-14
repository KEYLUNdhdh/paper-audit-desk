import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s3

def Seq (N : ℕ) := Nat → Int

def binarySeq (N : ℕ) (s : Seq N) : Prop :=
  ∀ i, i < N → s i = 1 ∨ s i = -1

def correlation (N : ℕ) (s : Seq N) (k : ℕ) : Int :=
  ∑ i ∈ Finset.range (N - k), s i * s (i + k)

def skewsymmetric (N n : ℕ) (s : Seq N) : Prop :=
  N = 2 * n - 1 ∧
  ∀ ℓ ∈ Finset.Icc 1 (n - 1),
    s (n + ℓ) = if ℓ % 2 = 0 then s (n - ℓ) else -s (n - ℓ)

def claim_1 : Prop :=
  ∀ (N n : ℕ) (s : Seq N),
    binarySeq N s →
    skewsymmetric N n s →
    ∀ k, k < N → k % 2 = 1 →
      correlation N s k = 0

end Audit.A3489s3
