import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1743s1

def op21 (n k : ℕ) : ℕ := 0

noncomputable def pochhammerInf (a q : ℂ) : ℂ := ∏' i : ℕ, (1 - a * q ^ i)

def claim_1 : Prop :=
  ∀ (q : ℂ) (k : ℕ), 1 ≤ k → ‖q‖ < 1 →
    ((∑' n : ℕ, if 1 ≤ n then (op21 n (k + 1) : ℂ) else 0)
      = (pochhammerInf (-q) q
          * (∑' j : ℕ, q ^ (∑ t ∈ Finset.range (k + 2 * j + 1), (2 * t + 1))
              * (1 - q ^ (2 * k + 4 * j + 3))))
        / pochhammerInf q q
      ∧ (∑' n : ℕ, if 1 ≤ n then (op21 n (k + 1) : ℂ) else 0)
      = (pochhammerInf (-q) q / pochhammerInf q q)
        * (∑' j : ℕ, q ^ ((k + 2 * j + 1) ^ 2)
            * (1 - q ^ (2 * k + 4 * j + 3))))

end Audit.A1743s1
