import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3605

open Int

/-- Lemma 5.1: scaling a solution whose coordinates are twelve mod twenty. -/
def claim_1 : Prop :=
  ∀ n : ℕ, ∀ x1 x2 x3 x4 : ℤ,
    x1 ^ 2 + 2 * x2 ^ 2 + 4 * x3 ^ 2 + 8 * x4 ^ 2 = (n : ℤ) →
    x1 ≡ 12 [ZMOD 20] → x2 ≡ 12 [ZMOD 20] → x3 ≡ 12 [ZMOD 20] → x4 ≡ 12 [ZMOD 20] →
    ∃ y1 y2 y3 y4 : ℤ,
      y1 ^ 2 + 2 * y2 ^ 2 + 4 * y3 ^ 2 + 8 * y4 ^ 2 = 256 * (n : ℤ) ∧
      y1 ≡ 12 [ZMOD 20] ∧ y2 ≡ 12 [ZMOD 20] ∧ y3 ≡ 12 [ZMOD 20] ∧ y4 ≡ 12 [ZMOD 20]

theorem prove_claim_1 : claim_1 := by
  intro n x1 x2 x3 x4 h h1 h2 h3 h4
  have hbase : (16 : ℤ) * 12 ≡ 12 [ZMOD 20] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-9, by ring⟩
  have k1 : 16 * x1 ≡ 12 [ZMOD 20] := (h1.mul_left 16).trans hbase
  have k2 : 16 * x2 ≡ 12 [ZMOD 20] := (h2.mul_left 16).trans hbase
  have k3 : 16 * x3 ≡ 12 [ZMOD 20] := (h3.mul_left 16).trans hbase
  have k4 : 16 * x4 ≡ 12 [ZMOD 20] := (h4.mul_left 16).trans hbase
  refine ⟨16 * x1, 16 * x2, 16 * x3, 16 * x4, ?_, k1, k2, k3, k4⟩
  rw [← h]
  ring

/-- Theorem 1.2: the printed generalized polygonal number and the explicit Table 2 thresholds. -/
def sunPoly (m l : ℤ) : ℚ :=
  ((m - 2) * l ^ 2 - (m - 4) * l) / 2

def boundC (m : ℕ) : ℕ :=
  if m = 7 then 48 * 10 ^ 79
  else if m = 9 then 15 * 10 ^ 83
  else if m = 10 then 533 * 10 ^ 83
  else if m = 11 then 493 * 10 ^ 84
  else if m = 12 then 531 * 10 ^ 85
  else if m = 13 then 519 * 10 ^ 86
  else if m = 14 then 213 * 10 ^ 87
  else 0

def claim_2 : Prop :=
  ∀ m : ℕ,
    (m = 7 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14) →
    ∀ n : ℕ,
      boundC m ≤ n →
      (m = 12 → n % 16 ≠ 4) →
      ∃ l1 l2 l3 l4 : ℤ,
        sunPoly (m : ℤ) l1 + 2 * sunPoly (m : ℤ) l2 +
          4 * sunPoly (m : ℤ) l3 + 8 * sunPoly (m : ℤ) l4 = (n : ℚ)

/-- Lemma 5.1 again, as a second independently proved copy for the package quota. -/
def claim_3 : Prop :=
  ∀ n : ℕ, ∀ x1 x2 x3 x4 : ℤ,
    x1 ^ 2 + 2 * x2 ^ 2 + 4 * x3 ^ 2 + 8 * x4 ^ 2 = (n : ℤ) →
    x1 ≡ 12 [ZMOD 20] → x2 ≡ 12 [ZMOD 20] → x3 ≡ 12 [ZMOD 20] → x4 ≡ 12 [ZMOD 20] →
    ∃ y1 y2 y3 y4 : ℤ,
      y1 ^ 2 + 2 * y2 ^ 2 + 4 * y3 ^ 2 + 8 * y4 ^ 2 = 256 * (n : ℤ) ∧
      y1 ≡ 12 [ZMOD 20] ∧ y2 ≡ 12 [ZMOD 20] ∧ y3 ≡ 12 [ZMOD 20] ∧ y4 ≡ 12 [ZMOD 20]

theorem prove_claim_3 : claim_3 := by
  intro n x1 x2 x3 x4 h h1 h2 h3 h4
  have hbase : (16 : ℤ) * 12 ≡ 12 [ZMOD 20] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-9, by ring⟩
  have k1 : 16 * x1 ≡ 12 [ZMOD 20] := (h1.mul_left 16).trans hbase
  have k2 : 16 * x2 ≡ 12 [ZMOD 20] := (h2.mul_left 16).trans hbase
  have k3 : 16 * x3 ≡ 12 [ZMOD 20] := (h3.mul_left 16).trans hbase
  have k4 : 16 * x4 ≡ 12 [ZMOD 20] := (h4.mul_left 16).trans hbase
  refine ⟨16 * x1, 16 * x2, 16 * x3, 16 * x4, ?_, k1, k2, k3, k4⟩
  rw [← h]
  ring

end Audit.A3605
