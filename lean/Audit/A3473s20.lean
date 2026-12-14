import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s20

noncomputable def genPoly2186 : Polynomial (ZMod 3) :=
  Polynomial.X ^ 14 + Polynomial.C 2 * Polynomial.X ^ 13 + Polynomial.X ^ 11 +
    Polynomial.C 2 * Polynomial.X ^ 10 + Polynomial.X ^ 6 + Polynomial.X ^ 5 +
    Polynomial.C 2

noncomputable def polyOf2186 (v : Fin 2186 → ZMod 3) : Polynomial (ZMod 3) :=
  ∑ i : Fin 2186, Polynomial.C (v i) * Polynomial.X ^ i.val

def wt2186 (v : Fin 2186 → ZMod 3) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

def IsCyclic2186 (D : Submodule (ZMod 3) (Fin 2186 → ZMod 3)) : Prop :=
  ∀ v ∈ D, (fun i => v (finRotate 2186 i)) ∈ D

def IsDual2186 (D C : Submodule (ZMod 3) (Fin 2186 → ZMod 3)) : Prop :=
  ∀ v : Fin 2186 → ZMod 3,
    v ∈ D ↔ ∀ u ∈ C, ∑ i : Fin 2186, u i * v i = 0

def claim_1 : Prop :=
  0 < 7 ∧ 0 < 6 ∧ Nat.gcd 7 6 = 1 ∧ Odd (7 / Nat.gcd 7 6) ∧
    3 ≤ 7 / Nat.gcd 7 6 ∧ Nat.Prime 3 ∧ Odd 3 ∧ 3 ^ Nat.gcd 7 6 = 3 ∧
    genPoly2186 =
      Polynomial.X ^ 14 + Polynomial.C 2 * Polynomial.X ^ 13 + Polynomial.X ^ 11 +
        Polynomial.C 2 * Polynomial.X ^ 10 + Polynomial.X ^ 6 + Polynomial.X ^ 5 +
        Polynomial.C 2 ∧
    ∃ C D : Submodule (ZMod 3) (Fin 2186 → ZMod 3),
      IsDual2186 D C ∧ IsCyclic2186 D ∧
      Module.finrank (ZMod 3) D = 14 ∧
      (∀ v ∈ D, v ≠ 0 → 4 ≤ wt2186 v) ∧
      (∃ v ∈ D, v ≠ 0 ∧ wt2186 v = 4) ∧
      (∀ v ∈ D, genPoly2186 ∣ polyOf2186 v) ∧
      ∀ E : Submodule (ZMod 3) (Fin 2186 → ZMod 3),
        Module.finrank (ZMod 3) E = 14 →
        ¬ ∀ v ∈ E, v ≠ 0 → 5 ≤ wt2186 v

end Audit.A3473s20
