import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s18

def IsPcN {K : Type} [Field K] (F : K → K) (c : K) : Prop :=
  ∀ a b : K, {x : K | F (x + a) - c * F x = b}.ncard = 1

def IsAPcN {K : Type} [Field K] (F : K → K) (c : K) : Prop :=
  (∀ a b : K, {x : K | F (x + a) - c * F x = b}.ncard ≤ 2) ∧
    ∃ a b : K, {x : K | F (x + a) - c * F x = b}.ncard = 2

def InD0 {K : Type} [Field K] (ω a : K) : Prop :=
  ∃ k : ℕ, a = ω ^ (3 * k)

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = 256 →
    ∀ ω : K, orderOf ω = 255 →
      ∀ c : K, c ≠ 1 →
        ((InD0 ω (1 - 3 / ((1 - c) * (ω + 3 - 1))) ∧
          InD0 ω (1 + 3 / ((1 - c) * (ω - 1)))) ∨
         (InD0 ω (1 + c * 3 / ((1 - c) * (ω + 3 - 1))) ∧
          InD0 ω (1 - c * 3 / ((1 - c) * (ω - 1))))) →
        (c = 0 → IsPcN (fun x : K => x * (x ^ 85 + x ^ 170 + ω)) c) ∧
        (c ≠ 0 → IsAPcN (fun x : K => x * (x ^ 85 + x ^ 170 + ω)) c)

end Audit.A3475s18
