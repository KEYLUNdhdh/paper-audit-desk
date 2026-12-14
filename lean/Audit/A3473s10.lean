import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s10

noncomputable def cw (π : GaloisField 3 3) (a b : GaloisField 3 3) : Fin 26 → ZMod 3 :=
  fun t => Algebra.trace (ZMod 3) (GaloisField 3 3)
    (a * (-π) ^ (t : ℕ) + b * π ^ (5 * (t : ℕ)))

def wt (c : Fin 26 → ZMod 3) : ℕ :=
  (Finset.univ.filter fun t => c t ≠ 0).card

noncomputable def enumPoly (C : Submodule (ZMod 3) (Fin 26 → ZMod 3)) : Polynomial ℤ := by
  classical
  exact ∑ i ∈ Finset.range 27, Polynomial.C
    (((Finset.univ.filter fun c => c ∈ C ∧ wt c = i).card : ℤ)) * Polynomial.X ^ i

def claim_1 : Prop :=
  Nat.Prime 3 ∧ Odd 3 ∧ 0 < 3 ∧ 0 < 2 ∧ Nat.gcd 3 2 = 1 ∧
  Odd (3 / Nat.gcd 3 2) ∧ 3 / Nat.gcd 3 2 ≥ 3 ∧ Even 2 ∧ Odd (Nat.gcd 3 2) ∧
  ∃ π : GaloisField 3 3, orderOf π = 26 ∧
    ∃ C : Submodule (ZMod 3) (Fin 26 → ZMod 3),
      (∀ c, c ∈ C ↔ ∃ a b : GaloisField 3 3, c = cw π a b) ∧
      Module.finrank (ZMod 3) C = 6 ∧
      (∀ c ∈ C, c ≠ 0 → 15 ≤ wt c) ∧
      (∃ c ∈ C, c ≠ 0 ∧ wt c = 15) ∧
      enumPoly C =
        (1 : Polynomial ℤ) + 312 ^ 15 + 260 * Polynomial.X ^ 18 + 156 * Polynomial.X ^ 21 ∧
      (∀ D : Submodule (ZMod 3) (Fin 26 → ZMod 3),
        Module.finrank (ZMod 3) D = 6 →
        ∃ c ∈ D, c ≠ 0 ∧ wt c ≤ 15)

end Audit.A3473s10
