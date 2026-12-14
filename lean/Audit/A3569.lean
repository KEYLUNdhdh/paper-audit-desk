import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3569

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

end Audit.A3569
