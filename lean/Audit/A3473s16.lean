import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s16

structure Conventions where
  p : Nat
  m : Nat
  k : Nat
  e : Nat
  q : Nat
  F : Type
  field : Field F
  finite : Fintype F
  pi : F
  lambda : F
  p_prime : Nat.Prime p
  p_odd : p % 2 = 1
  m_pos : 0 < m
  k_pos : 0 < k
  e_pos : 0 < e
  e_gcd : e = Nat.gcd m k
  s_odd : (m / e) % 2 = 1
  s_ge : 3 ≤ m / e
  q_eq : q = p ^ e
  nonsquare : ∀ x : F, x * x ≠ lambda
  primitive : ∀ x : F, x ≠ 0 → ∃ n : Nat, x = pi ^ n

structure Code where
  n : Nat
  k : Nat
  d : Nat
  enumerator : Nat → Nat
  cyclic : Prop

def claim_1 : Prop :=
  ∃ (D : Conventions),
    D.p = 3 ∧ D.m = 9 ∧ D.k = 3 ∧
    ∃ (C : Code),
      C.n = 19682 ∧ C.k = 18 ∧ C.d = 12879 ∧ C.cyclic ∧
      C.enumerator = (fun i =>
        if i = 0 then 1
        else if i = 12636 then 7439796
        else if i = 13122 then 373072310
        else if i = 13608 then 6908382
        else 0)

end Audit.A3473s16
