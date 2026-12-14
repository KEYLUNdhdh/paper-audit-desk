import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s7

def exponent (p n : Nat) : Nat :=
  ((List.range (n + 1)).filter
    fun e => p ^ (e + 1) ∣ n).length

def v (n : Nat) : Nat :=
  ((List.range (n + 1)).foldl
    fun s p =>
      if p.Prime ∧ p ∣ n then
        s + p + (exponent p n - 1)
      else
        s) 0

def claim_1 : Prop :=
  ∀ (p α : Nat),
    p.Prime →
    (α = 0 ∨ α = 1 → v (p ^ α) ≤ p ^ α ∧ p ^ α ≤ p + α) ∧
    (1 < α → v (p ^ α) = p + α ∧ p + α ≤ p ^ α)

end Audit.A3538s7
