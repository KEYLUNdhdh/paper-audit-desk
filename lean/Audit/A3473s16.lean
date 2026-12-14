import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s16

noncomputable def wt2 (c : Fin 19682 → ZMod 3) : ℕ :=
  (Finset.univ.filter (fun t => c t ≠ 0)).card
noncomputable def cw2 (π : GaloisField 3 9) (ab : GaloisField 3 9 × GaloisField 3 9) :
    Fin 19682 → ZMod 3 :=
  fun t => Algebra.trace (ZMod 3) (GaloisField 3 9)
    (ab.1 * (-π) ^ (t : ℕ) + ab.2 * π ^ (14 * (t : ℕ)))
noncomputable def code2 (π : GaloisField 3 9) : Set (Fin 19682 → ZMod 3) :=
  Set.range (cw2 π)
noncomputable def enum2 (π : GaloisField 3 9) : Polynomial ℤ :=
  ∑ w ∈ Finset.range 19683,
    (Nat.card {c : Fin 19682 → ZMod 3 // c ∈ code2 π ∧ wt2 c = w} : ℤ) • Polynomial.X ^ w
noncomputable def claim_1 : Prop :=
  ∀ π : GaloisField 3 9,
    π ≠ 0 →
    (∀ x : GaloisField 3 9, x ≠ 0 → ∃ i < 19682, x = π ^ i) →
    Nat.card (code2 π) = 3 ^ 18 ∧
    (∀ c ∈ code2 π, c ≠ 0 → 12879 ≤ wt2 c) ∧
    (∃ c ∈ code2 π, wt2 c = 12879) ∧
    enum2 π =
      1 + (7439796 : Polynomial ℤ) ^ 12636 +
        373072310 * Polynomial.X ^ 13122 + 6908382 * Polynomial.X ^ 13608

end Audit.A3473s16
