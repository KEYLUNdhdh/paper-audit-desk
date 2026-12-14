import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s11

def wtOf {n : ℕ} {α : Type*} [Zero α] [DecidableEq α] (c : Fin n → α) : ℕ :=
  (Finset.univ.filter fun i => c i ≠ 0).card

noncomputable def weightEnumerator {p n : ℕ} [NeZero p] (C : Submodule (ZMod p) (Fin n → ZMod p)) : Polynomial ℤ := by
  classical
  exact ∑ c : Fin n → ZMod p, if c ∈ C then Polynomial.monomial (wtOf c) (1 : ℤ) else 0

def claim_1 : Prop :=
  ∀ (p m k e s : ℕ) [NeZero p],
    p = 3 →
    m = 5 →
    k = 4 →
    e = Nat.gcd m k →
    s = m / e →
    Nat.Prime p →
    Odd p →
    0 < m →
    0 < k →
    Odd s →
    3 ≤ s →
    ∃ C : Submodule (ZMod p) (Fin (p ^ m - 1) → ZMod p),
      p ^ m - 1 = 242 ∧
      Module.finrank (ZMod p) ↥C = 6 ∧
      (∀ c : Fin (p ^ m - 1) → ZMod p, c ∈ C → c ≠ 0 → 153 ≤ wtOf c) ∧
      (∃ c : Fin (p ^ m - 1) → ZMod p, c ∈ C ∧ c ≠ 0 ∧ wtOf c = 153) ∧
      weightEnumerator C =
        1 + (21780 : Polynomial ℤ) ^ 153 +
          (19844 : Polynomial ℤ) * Polynomial.X ^ 162 +
          (17424 : Polynomial ℤ) * Polynomial.X ^ 171

end Audit.A3473s11
