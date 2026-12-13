import Mathlib

set_option autoImplicit false

namespace Audit.A3140s4

def getCoord {p m : ℕ} (x : Fin m → ZMod p) (i : ℕ) : ZMod p :=
  if h : i < m then x ⟨i, h⟩ else 0

def Bform {p m : ℕ} (j : ℕ) (x : Fin m → ZMod p) : ZMod p :=
  ∑ i ∈ Finset.range j, getCoord x (2 * i) * getCoord x (2 * i + 1)

def IsQuadFormVec {p m : ℕ} (Q : (Fin m → ZMod p) → ZMod p) : Prop :=
  ∃ a : Fin m → Fin m → ZMod p,
    ∀ x : Fin m → ZMod p,
      Q x = ∑ i : Fin m, ∑ j : Fin m, a i j * x i * x j

def IsTypeI {p m : ℕ} (Q : (Fin m → ZMod p) → ZMod p) (r : ℕ) : Prop :=
  Even r ∧
    ∃ e : (Fin m → ZMod p) ≃ₗ[ZMod p] (Fin m → ZMod p),
      ∀ x : Fin m → ZMod p, Q x = Bform (r / 2) (e x)

def IsTypeIII {p m : ℕ} (Q : (Fin m → ZMod p) → ZMod p) (r : ℕ)
    (ς : ZMod p) : Prop :=
  Even r ∧
    ∃ e : (Fin m → ZMod p) ≃ₗ[ZMod p] (Fin m → ZMod p),
      ∀ x : Fin m → ZMod p,
        Q x = Bform ((r - 2) / 2) (e x)
          + (getCoord (e x) (r - 2)) ^ 2
          - ς * (getCoord (e x) (r - 1)) ^ 2

noncomputable def Nb {p m : ℕ} [Fact p.Prime]
    (Q : GaloisField p m → ZMod p) (b : GaloisField p m) : ℕ :=
  Nat.card {x : GaloisField p m //
    x ≠ 0 ∧ Q x = 0 ∧ Algebra.trace (ZMod p) (GaloisField p m) (b * x) = 0}

def claim_1 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime],
    Odd p → 0 < m →
    ∀ Q : GaloisField p m → ZMod p,
      (∃ e : GaloisField p m ≃ₗ[ZMod p] (Fin m → ZMod p),
        IsQuadFormVec (fun v : Fin m → ZMod p => Q (e.symm v)) ∧
        (∀ y : GaloisField p m,
          (∀ x : GaloisField p m, Q (x + y) - Q x - Q y = 0) → y = 0) ∧
        ∀ ς : ZMod p, ¬ IsSquare ς →
          (Even m →
            ∃ ε : ℤ,
              ((ε = 1 ∧ IsTypeI (fun v : Fin m → ZMod p => Q (e.symm v)) m)
                ∨ (ε = -1 ∧ IsTypeIII (fun v : Fin m → ZMod p => Q (e.symm v)) m ς)) ∧
              (Nat.card {b : GaloisField p m //
                  (Nb Q b : ℤ)
                    = (p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1} : ℤ)
                = 1 ∧
              (Nat.card {b : GaloisField p m //
                  (Nb Q b : ℤ) = (p : ℤ) ^ (m - 2) - 1} : ℤ)
                = ((p : ℤ) - 1) * ((p : ℤ) ^ (m - 1) - ε * (p : ℤ) ^ ((m - 2) / 2)) ∧
              (Nat.card {b : GaloisField p m //
                  (Nb Q b : ℤ)
                    = (p : ℤ) ^ (m - 2) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1} : ℤ)
                = (p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1) ∧
          (Odd m →
            (Nat.card {b : GaloisField p m //
                (Nb Q b : ℤ) = (p : ℤ) ^ (m - 1) - 1} : ℤ) = 1 ∧
            (Nat.card {b : GaloisField p m //
                (Nb Q b : ℤ) = (p : ℤ) ^ (m - 2) - 1} : ℤ)
              = (p : ℤ) ^ (m - 1) - 1 ∧
            (Nat.card {b : GaloisField p m //
                (Nb Q b : ℤ)
                  = (p : ℤ) ^ (m - 2) + ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 3) / 2) - 1} : ℤ)
              = (((p : ℤ) - 1) / 2) * ((p : ℤ) ^ (m - 1) + (p : ℤ) ^ ((m - 1) / 2)) ∧
            (Nat.card {b : GaloisField p m //
                (Nb Q b : ℤ)
                  = (p : ℤ) ^ (m - 2) - ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 3) / 2) - 1} : ℤ)
              = (((p : ℤ) - 1) / 2) * ((p : ℤ) ^ (m - 1) - (p : ℤ) ^ ((m - 1) / 2))))

end Audit.A3140s4
