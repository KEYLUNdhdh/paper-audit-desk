import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s12

def wt124 (c : Fin 124 → ZMod 5) : ℕ :=
  (Finset.univ.filter (fun i => c i ≠ 0)).card

noncomputable def enum124 (C : Submodule (ZMod 5) (Fin 124 → ZMod 5)) : Polynomial ℤ := by
  classical
  exact ∑ c ∈ Finset.univ.filter (fun c => c ∈ C), (Polynomial.X : Polynomial ℤ) ^ wt124 c

def claim_1 : Prop :=
  Nat.Prime 5 ∧ Odd 5 ∧ Nat.gcd 3 2 = 1 ∧ Odd (3 / Nat.gcd 3 2) ∧
    3 ≤ 3 / Nat.gcd 3 2 ∧ 124 = 5 ^ 3 - 1 ∧ Even 2 ∧
    ∃ C : Submodule (ZMod 5) (Fin 124 → ZMod 5),
      Module.finrank (ZMod 5) C = 6 ∧
      (∀ c ∈ C, c ≠ 0 → 90 ≤ wt124 c) ∧
      (∃ c ∈ C, c ≠ 0 ∧ wt124 c = 90) ∧
      enum124 C =
        1 + (3720 : Polynomial ℤ) ^ 90 + 9424 * Polynomial.X ^ 100 +
          2480 * Polynomial.X ^ 110

end Audit.A3473s12
