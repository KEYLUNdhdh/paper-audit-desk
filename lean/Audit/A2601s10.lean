import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2601s10

def d_n (n : ℕ) : ℕ :=
  (List.range (n + 1)).foldl (fun a b => Nat.lcm a b) 0

def claim_1 : Prop :=
  ∀ (s n i : ℕ) (B : ℝ) (r : ℚ) (P : ℕ) (ρ_i : ℚ),
    0 < s →
    s % 2 = 1 →
    0 < r →
    0 < P →
    P ∣ n →
    (s : ℝ) ≥ 10 * (2 * (r : ℝ) + 1) * B ^ 2 →
    3 ≤ i →
    i ≤ s →
    i % 2 = 1 →
    ∃ z : ℤ,
      (d_n n : ℚ) ^ (s + 1 - i) * ρ_i = z

end Audit.A2601s10
