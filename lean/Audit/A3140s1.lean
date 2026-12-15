import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s1

def extCoord {m p : ℕ} [NeZero p] (x : Fin m → ZMod p) (i : ℕ) : ZMod p :=
  if h : i < m then x ⟨i, h⟩ else 0
def Bform {m p : ℕ} [NeZero p] (s : ℕ) (x : Fin m → ZMod p) : ZMod p :=
  ∑ i ∈ Finset.range (s / 2), extCoord x (2 * i) * extCoord x (2 * i + 1)
def nuDef (p : ℕ) [NeZero p] (z : ZMod p) : ℤ :=
  if z = 0 then (p : ℤ) - 1 else -1
def etaDef (p : ℕ) [NeZero p] (z : ZMod p) : ℤ :=
  if z = 0 then 0 else if ∃ a : ZMod p, a * a = z then 1 else -1
def IsQuadVec {m p : ℕ} [NeZero p] (Q : (Fin m → ZMod p) → ZMod p) : Prop :=
  ∃ c : Fin m → Fin m → ZMod p, ∀ x, Q x = ∑ i, ∑ j, c i j * x i * x j
def IsTypeIStand {m p : ℕ} [NeZero p] (r : ℕ) (Q : (Fin m → ZMod p) → ZMod p) : Prop :=
  ∃ e : (Fin m → ZMod p) ≃ₗ[ZMod p] (Fin m → ZMod p), ∀ x, Q (e x) = Bform r x
def IsTypeIIStand {m p : ℕ} [NeZero p] (r : ℕ) (μ : ZMod p) (Q : (Fin m → ZMod p) → ZMod p) : Prop :=
  ∃ e : (Fin m → ZMod p) ≃ₗ[ZMod p] (Fin m → ZMod p), ∀ x, Q (e x) = Bform (r - 1) x + μ * (extCoord x (m - 1)) ^ 2
def IsTypeIIIStand {m p : ℕ} [NeZero p] (r : ℕ) (ς : ZMod p) (Q : (Fin m → ZMod p) → ZMod p) : Prop :=
  ∃ e : (Fin m → ZMod p) ≃ₗ[ZMod p] (Fin m → ZMod p), ∀ x, Q (e x) = Bform (r - 2) x + (extCoord x (r - 2)) ^ 2 - ς * (extCoord x (r - 1)) ^ 2
def solCount {m p : ℕ} [NeZero p] (Q : (Fin m → ZMod p) → ZMod p) (ζ : ZMod p) : ℕ :=
  (Finset.univ.filter (fun x => Q x = ζ)).card
def claim_1 : Prop :=
  ∀ (p m r : ℕ), p.Prime → Odd p → ∀ [NeZero p], 0 < m → r ≤ m →
    ∀ (ς : ZMod p), (¬ ∃ a : ZMod p, a * a = ς) →
    ∀ (μ : ZMod p), (μ = 1 ∨ μ = ς) →
    ∀ (Q : (Fin m → ZMod p) → ZMod p), IsQuadVec Q →
    (Finset.univ.filter (fun y => ∀ x, Q (x + y) = Q x + Q y)).card = p ^ (m - r) →
    ∀ ζ : ZMod p,
      (IsTypeIStand r Q ∧ Even r ∧ (solCount Q ζ : ℤ) = (p : ℤ) ^ (m - 1) + nuDef p ζ * (p : ℤ) ^ (m - r / 2 - 1)) ∨
      (IsTypeIIStand r μ Q ∧ Odd r ∧ (solCount Q ζ : ℤ) = (p : ℤ) ^ (m - 1) + etaDef p (μ * ζ) * (p : ℤ) ^ (m - (r + 1) / 2)) ∨
      (IsTypeIIIStand r ς Q ∧ Even r ∧ (solCount Q ζ : ℤ) = (p : ℤ) ^ (m - 1) - nuDef p ζ * (p : ℤ) ^ (m - r / 2 - 1))

end Audit.A3140s1
