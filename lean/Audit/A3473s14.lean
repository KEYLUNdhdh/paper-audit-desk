import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s14

def wt728 (v : Fin 728 → ZMod 3) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

noncomputable def weightEnum (C : Submodule (ZMod 3) (Fin 728 → ZMod 3)) : Polynomial ℤ :=
  ∑ i ∈ Finset.range 729,
    Polynomial.C ((Nat.card {v // v ∈ C ∧ wt728 v = i} : ℤ)) * Polynomial.X ^ i

def claim_1 : Prop :=
  ∀ (p m k e s : ℕ),
    p = 3 →
    m = 6 →
    k = 2 →
    e = Nat.gcd m k →
    s = m / e →
    Odd s →
    3 ≤ s →
    Nat.Prime p →
    Odd p →
    ∃ C : Submodule (ZMod 3) (Fin 728 → ZMod 3),
      Module.finrank (ZMod 3) C = 12 ∧
      (∀ v : Fin 728 → ZMod 3, v ∈ C → v ≠ 0 → 432 ≤ wt728 v) ∧
      (∃ v : Fin 728 → ZMod 3, v ∈ C ∧ wt728 v = 432) ∧
      weightEnum C =
        1 + (32760 : Polynomial ℤ) ^ 432 +
          Polynomial.C (472472 : ℤ) * Polynomial.X ^ 486 +
          Polynomial.C (26208 : ℤ) * Polynomial.X ^ 540

end Audit.A3473s14
