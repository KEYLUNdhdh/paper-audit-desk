import Mathlib

set_option autoImplicit false

namespace Audit.A3140s1

def extVec {p m : ℕ} (x : Fin m → ZMod p) : ℕ → ZMod p :=
  fun n => if h : n < m then x ⟨n, h⟩ else 0

def Bform {p : ℕ} (k : ℕ) (x : ℕ → ZMod p) : ZMod p :=
  ∑ i ∈ Finset.range (k / 2), x (2 * i) * x (2 * i + 1)

def nuZ (p : ℕ) (ζ : ZMod p) : ℤ :=
  if ζ = 0 then (p : ℤ) - 1 else -1

def etaZ (p : ℕ) [NeZero p] (a : ZMod p) : ℤ :=
  if a = 0 then 0
  else if (∑ b : ZMod p, if b * b = a then (1 : ℤ) else 0) = 2 then 1
  else -1

def IsQuadFormFp (p m : ℕ) (Q : (Fin m → ZMod p) → ZMod p) : Prop :=
  ∃ a : Fin m → Fin m → ZMod p,
    ∀ x : Fin m → ZMod p,
      Q x = ∑ i : Fin m, ∑ j : Fin m, if i ≤ j then a i j * x i * x j else 0

def stdI {p m : ℕ} (r : ℕ) (x : Fin m → ZMod p) : ZMod p :=
  Bform r (extVec x)

def stdII {p m : ℕ} (r : ℕ) (μ : ZMod p) (x : Fin m → ZMod p) : ZMod p :=
  Bform (r - 1) (extVec x) + μ * (extVec x (m - 1)) ^ 2

def stdIII {p m : ℕ} (r : ℕ) (ς : ZMod p) (x : Fin m → ZMod p) : ZMod p :=
  Bform (r - 2) (extVec x) + (extVec x (r - 2)) ^ 2 - ς * (extVec x (r - 1)) ^ 2

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p], p % 2 = 1 →
  ∀ (m : ℕ), 0 < m →
  ∀ (Q : (Fin m → ZMod p) → ZMod p), IsQuadFormFp p m Q →
  ∀ (r : ℕ), r ≤ m →
    Nat.card { y : Fin m → ZMod p // ∀ x : Fin m → ZMod p, Q (x + y) - Q x - Q y = 0 } = p ^ (m - r) →
    ∃ ς : ZMod p, ς ≠ 0 ∧ (¬ ∃ s : ZMod p, s * s = ς) ∧
      ((Even r ∧
        (∃ e : (Fin m → ZMod p) ≃ₗ[ZMod p] (Fin m → ZMod p), ∀ x, Q (e x) = stdI r x) ∧
        ∀ ζ : ZMod p,
          (Nat.card { x : Fin m → ZMod p // Q x = ζ } : ℤ)
            = (p : ℤ) ^ (m - 1) + nuZ p ζ * (p : ℤ) ^ (m - r / 2 - 1)) ∨
       (Odd r ∧
        ∃ μ : ZMod p, (μ = 1 ∨ μ = ς) ∧
        (∃ e : (Fin m → ZMod p) ≃ₗ[ZMod p] (Fin m → ZMod p), ∀ x, Q (e x) = stdII r μ x) ∧
        ∀ ζ : ZMod p,
          (Nat.card { x : Fin m → ZMod p // Q x = ζ } : ℤ)
            = (p : ℤ) ^ (m - 1) + etaZ p (μ * ζ) * (p : ℤ) ^ (m - (r + 1) / 2)) ∨
       (Even r ∧
        (∃ e : (Fin m → ZMod p) ≃ₗ[ZMod p] (Fin m → ZMod p), ∀ x, Q (e x) = stdIII r ς x) ∧
        ∀ ζ : ZMod p,
          (Nat.card { x : Fin m → ZMod p // Q x = ζ } : ℤ)
            = (p : ℤ) ^ (m - 1) - nuZ p ζ * (p : ℤ) ^ (m - r / 2 - 1)))

end Audit.A3140s1
