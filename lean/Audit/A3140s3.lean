import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s3

def extCoord {m p : ℕ} [NeZero p] (x : Fin m → ZMod p) (i : ℕ) : ZMod p :=
  if h : i < m then x ⟨i, h⟩ else 0
def Bform {m p : ℕ} [NeZero p] (s : ℕ) (x : Fin m → ZMod p) : ZMod p :=
  ∑ i ∈ Finset.range (s / 2), extCoord x (2 * i) * extCoord x (2 * i + 1)
def IsQuadK {p : ℕ} [NeZero p] {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod p) K] (Q : K → ZMod p) : Prop :=
  ∃ c : K → K → ZMod p,
    (∀ x y z, c (x + y) z = c x z + c y z) ∧
    (∀ x y z, c x (y + z) = c x y + c x z) ∧
    (∀ (a : ZMod p) x y, c (a • x) y = a * c x y) ∧
    (∀ (a : ZMod p) x y, c x (a • y) = a * c x y) ∧
    (∀ x y, c x y = c y x) ∧
    (∀ x, Q x = c x x)
def FullRankK {p : ℕ} [NeZero p] {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K] (Q : K → ZMod p) : Prop :=
  (Finset.univ.filter (fun y => ∀ x, Q (x + y) = Q x + Q y)).card = 1
def IsTypeIQ (m p : ℕ) [NeZero p] (K : Type) [Field K] [DecidableEq K] [Algebra (ZMod p) K] (Q : K → ZMod p) : Prop :=
  ∃ e : K ≃ₗ[ZMod p] (Fin m → ZMod p), ∀ x, Q x = Bform m (e x)
def IsTypeIIIQ (m p : ℕ) [NeZero p] (K : Type) [Field K] [DecidableEq K] [Algebra (ZMod p) K] (ς : ZMod p) (Q : K → ZMod p) : Prop :=
  ∃ e : K ≃ₗ[ZMod p] (Fin m → ZMod p), ∀ x, Q x = Bform (m - 2) (e x) + (extCoord (e x) (m - 2)) ^ 2 - ς * (extCoord (e x) (m - 1)) ^ 2
def claim_1 : Prop :=
  ∀ (p m : ℕ), p.Prime → Odd p → ∀ [NeZero p], 0 < m →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K],
    Fintype.card K = p ^ m →
    ∀ (ς : ZMod p), (¬ ∃ a : ZMod p, a * a = ς) →
    ∀ (Q : K → ZMod p), IsQuadK Q → FullRankK Q →
    (Odd m → ((Finset.univ.filter (fun x => x ≠ 0 ∧ Q x = 0)).card : ℤ) = (p : ℤ) ^ (m - 1) - 1) ∧
    (Even m → ∀ ε : ℤ, ((ε = 1 ∧ IsTypeIQ m p K Q) ∨ (ε = - 1 ∧ IsTypeIIIQ m p K ς Q)) →
      ((Finset.univ.filter (fun x => x ≠ 0 ∧ Q x = 0)).card : ℤ) = (p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1)

end Audit.A3140s3
