import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s8

def ord2 (x : ℤ) : ℕ := (Int.natAbs x).factorization 2

def pstCondX (n c s : ℕ) : Prop :=
  let delta : ℤ := (n : ℤ) - 2 * (c : ℤ) - 2
  let lam0 : ℤ := (n : ℤ) - 1
  let lam1 : ℤ := (delta + (s : ℤ)) / 2
  let lam3 : ℤ := (delta - (s : ℤ)) / 2
  let d1 := lam0 - lam1
  let d2 := (n : ℤ)
  let d3 := lam0 - lam3
  let alpha := Nat.gcd (Nat.gcd (Int.natAbs d1) (Int.natAbs d2)) (Int.natAbs d3)
  alpha > 0 ∧
  ord2 d2 > ord2 (alpha : ℤ) ∧
  ord2 d1 = ord2 (alpha : ℤ) ∧
  ord2 d3 = ord2 (alpha : ℤ)

def pstCondX2 (n c s : ℕ) : Prop :=
  let delta : ℤ := (n : ℤ) - 2 * (c : ℤ) - 2
  let lam0 : ℤ := (n : ℤ) - 1
  let lam1p : ℤ := (-delta + (s : ℤ)) / 2
  let lam3p : ℤ := (-delta - (s : ℤ)) / 2
  let d1 := lam0 - lam1p
  let d2 := (n : ℤ)
  let d3 := lam0 - lam3p
  let alpha := Nat.gcd (Nat.gcd (Int.natAbs d1) (Int.natAbs d2)) (Int.natAbs d3)
  alpha > 0 ∧
  ord2 d2 > ord2 (alpha : ℤ) ∧
  ord2 d1 = ord2 (alpha : ℤ) ∧
  ord2 d3 = ord2 (alpha : ℤ)

def claim_1 : Prop :=
  ∀ (n c : ℕ) (s : ℕ),
  let delta : ℤ := (n : ℤ) - 2 * (c : ℤ) - 2
  delta ∉ ({0, -2, 2} : Set ℤ) →
  (s : ℤ)^2 = delta^2 + 4 * ((n : ℤ) - 1) →
  ((delta ≡ 2 [ZMOD 4]) →
    (pstCondX n c s ∨ pstCondX2 n c s) ∧
    (∃ a : ℕ, a % 2 = 1 ∧ a > 0)) ∧
  ((¬(delta ≡ 0 [ZMOD 2]) ∨ delta ≡ 0 [ZMOD 4]) →
    ¬ pstCondX n c s ∧ ¬ pstCondX2 n c s)

end Audit.A3528s8
