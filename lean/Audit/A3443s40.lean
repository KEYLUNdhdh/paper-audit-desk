import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s40

def ord_q_mod (q t : ℕ) : ℕ := Nat.findGreatest (fun k => k ≤ t ∧ q ^ k % t = 1) t

def claim_1 : Prop :=
  let p : ℕ := 2
  let s : ℕ := 2
  let q : ℕ := p ^ s
  let t : ℕ := 3
  let ell : ℕ := 3
  let m : ℕ := t ^ 2
  let r : ℕ := q ^ m
  let N : ℕ := (r - 1) / t ^ 2
  let n : ℕ := (r - 1) / N
  q = 4 ∧
  t.Prime ∧
  n = 9 ∧
  (∀ j : ℕ, 0 < j → j < m → q ^ j % (t ^ ell) ≠ 1) ∧
  q ^ m % (t ^ ell) = 1 ∧
  1 + 9 + 27 + 27 = q ^ 3

end Audit.A3443s40
