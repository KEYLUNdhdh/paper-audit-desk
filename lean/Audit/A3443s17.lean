import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s17

structure HammingCode where
  q : Nat
  m : Nat
  r : Nat
  N : Nat
  length : Nat
  dimension : Nat
  minimumDistance : ℝ
  weightEnumerator : ℝ → ℝ

def C (q m r N : Nat) : HammingCode where
  q := q
  m := m
  r := r
  N := N
  length := (q ^ m - 1) / N
  dimension := m
  minimumDistance := 0
  weightEnumerator := fun _ => 0

def IsConstantWeightCode (c : HammingCode) : Prop :=
  ∃ w : ℝ,
    c.length = (c.q ^ c.m - 1) / c.N ∧
    c.dimension = c.m ∧
    c.minimumDistance = w ∧
    c.weightEnumerator 0 = 1 ∧
    c.weightEnumerator w = c.r - 1 ∧
    ∀ i : ℝ, i ≠ w → c.weightEnumerator i = 0

def claim_1 : Prop :=
  ∀ p s m N : Nat,
    p.Prime →
    0 < s →
    0 < m →
    0 < N →
    N ∣ p ^ s ^ m - 1 →
    let q := p ^ s
    let r := q ^ m
    gcd ((r - 1) / (q - 1)) N = 1 ↔
      IsConstantWeightCode (C q m r N)

end Audit.A3443s17
