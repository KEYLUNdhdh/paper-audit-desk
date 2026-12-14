import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s10

noncomputable def F3 (K : Type) [Field K] [Fintype K] [DecidableEq K] (t : K) (x : K) : K :=
  if x = t then 0 else if x = 0 then t ^ (Nat.card K - 2) else x ^ (Nat.card K - 2)
noncomputable def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2] (m : ℕ),
    Nat.card K = 2 ^ m →
    ∀ (t : K), t ≠ 0 →
    ∀ (c : K), c ≠ 0 → c ≠ 1 →
    ∀ (tr : K → ZMod 2), tr c = 1 → tr c⁻¹ = 1 →
    ∀ a b : K, Nat.card {x // F3 K t (x + a) - c * F3 K t x = b} ≤ 3

end Audit.A3475s10
