import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s4

def QuadBentForm {p m : ℕ} [Fact p.Prime] (Q : GaloisField p m → ZMod p) : Prop :=
  (∀ x (a : ZMod p), Q (Algebra.algebraMap (ZMod p) (GaloisField p m) a * x) = a ^ 2 * Q x) ∧
  (∀ x y z, Q (x + y + z) - Q (x + y) - Q z =
    (Q (x + z) - Q x - Q z) + (Q (y + z) - Q y - Q z)) ∧
  (∀ y, (∀ x, Q (x + y) - Q x - Q y = 0) → y = 0)

noncomputable def Nb {p m : ℕ} [Fact p.Prime] (Q : GaloisField p m → ZMod p)
    (b : GaloisField p m) : ℕ :=
  Nat.card {x : GaloisField p m // x ≠ 0 ∧ Q x = 0 ∧
    Algebra.trace (ZMod p) (GaloisField p m) (b * x) = 0}

noncomputable def CountNb {p m : ℕ} [Fact p.Prime] (Q : GaloisField p m → ZMod p) (v : ℤ) : ℕ :=
  Nat.card {b : GaloisField p m // (Nb Q b : ℤ) = v}

def claim_1 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], Nat.Prime p → Odd p → 0 < m →
    ∀ Q : GaloisField p m → ZMod p, QuadBentForm Q →
      (Even m →
        ∃ eps : ℤ, (eps = 1 ∨ eps = -1) ∧
          (CountNb Q ((p : ℤ) ^ (m - 1) +
              eps * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1) : ℤ) = 1 ∧
          (CountNb Q ((p : ℤ) ^ (m - 2) - 1) : ℤ) =
            ((p : ℤ) - 1) * ((p : ℤ) ^ (m - 1) -
              eps * (p : ℤ) ^ ((m - 2) / 2)) ∧
          (CountNb Q ((p : ℤ) ^ (m - 2) +
              eps * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1) : ℤ) =
            (p : ℤ) ^ (m - 1) +
              eps * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1) ∧
      (Odd m →
          (CountNb Q ((p : ℤ) ^ (m - 1) - 1) : ℤ) = 1 ∧
          (CountNb Q ((p : ℤ) ^ (m - 2) - 1) : ℤ) =
            (p : ℤ) ^ (m - 1) - 1 ∧
          (CountNb Q ((p : ℤ) ^ (m - 2) +
              ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 3) / 2) - 1) : ℤ) =
            (((p : ℤ) - 1) / 2) * ((p : ℤ) ^ (m - 1) +
              (p : ℤ) ^ ((m - 1) / 2)) ∧
          (CountNb Q ((p : ℤ) ^ (m - 2) -
              ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 3) / 2) - 1) : ℤ) =
            (((p : ℤ) - 1) / 2) * ((p : ℤ) ^ (m - 1) -
              (p : ℤ) ^ ((m - 1) / 2)))

end Audit.A3140s4
