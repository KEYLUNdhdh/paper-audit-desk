import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s11

structure SingerExponentModel where
  q : Nat
  n : Nat
  F : Type
  finiteF : Fintype F
  mul : F → F → F
  one : F
  alpha : F
  pow : ZMod (q ^ n - 1) → F
  pow_zero : pow 0 = one
  pow_add : ∀ i j : ZMod (q ^ n - 1), pow (i + j) = mul (pow i) (pow j)
  pow_one : pow 1 = alpha
  pow_surjective : ∀ x : F, ∃ i : ZMod (q ^ n - 1), pow i = x
  pow_injective : Function.Injective pow

def C_alpha (M : SingerExponentModel) : Set M.F :=
  Set.range M.pow

def claim_1 : Prop :=
  ∀ M : SingerExponentModel,
    M.n ≥ 1 ∧ Nat.Prime M.q →
    Set.ncard (C_alpha M) = M.q ^ M.n - 1 ∧
    (∀ i : ZMod (M.q ^ M.n - 1), M.pow i ∈ C_alpha M) ∧
    (∀ x ∈ C_alpha M, ∃ i : ZMod (M.q ^ M.n - 1), M.pow i = x)

end Audit.A2706s11
