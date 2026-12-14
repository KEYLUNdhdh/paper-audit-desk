import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s18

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

def IsTwoWeightCode (c : HammingCode) (lowerWeight upperWeight : ℝ) : Prop :=
  lowerWeight < upperWeight ∧
  c.length = (c.q ^ c.m - 1) / c.N ∧
  c.dimension = c.m ∧
  c.minimumDistance = lowerWeight ∧
  c.weightEnumerator 0 = 1 ∧
  c.weightEnumerator lowerWeight = (c.r - 1) / 2 ∧
  c.weightEnumerator upperWeight = (c.r - 1) / 2 ∧
  ∀ i : ℝ, i ≠ lowerWeight → i ≠ upperWeight → c.weightEnumerator i = 0

def claim_1 : Prop :=
  ∀ p s m N : Nat,
    p.Prime →
    0 < s →
    0 < m →
    0 < N →
    N ∣ p ^ s ^ m - 1 →
    let q := p ^ s
    let r := q ^ m
    gcd ((r - 1) / (q - 1)) N = 2 →
      IsTwoWeightCode
        (C q m r N)
        ((q - 1) * (r - Real.sqrt r) / (q * N))
        ((q - 1) * (r + Real.sqrt r) / (q * N))

end Audit.A3443s18
