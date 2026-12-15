import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s25

noncomputable def qbin (q s t : ℕ) : ℚ :=
  if t > s then 0 else ∏ i ∈ Finset.range t, (((q : ℚ) ^ (s - i) - 1) / ((q : ℚ) ^ (i + 1) - 1))

def hTrace (F : Type) [Field F] (k m h : ℕ) (M : Matrix (Fin k) (Fin m) F) : F :=
  ∑ i ∈ Finset.range h,
    if hi : i < k ∧ i < m then M ⟨i, hi.1⟩ ⟨i, hi.2⟩ else 0

noncomputable def cntHTrace (F : Type) [Field F] (k m r h : ℕ) : ℕ :=
  Nat.card { M : Matrix (Fin k) (Fin m) F // Matrix.rank M = r ∧ hTrace F k m h M = 0 }

noncomputable def claim_1 : Prop :=
  ∀ (q k m h r : ℕ) (F : Type) [Field F] [Fintype F],
    Fintype.card F = q → IsPrimePow q → 1 ≤ k → k ≤ m → 1 ≤ h → h ≤ k → r ≤ k →
    ((r = 0 → (cntHTrace F k m r h : ℚ) = 1) ∧
    ((1 ≤ r ∧ r ≤ k - h) →
      (cntHTrace F k m r h : ℚ) =
        (q : ℚ) ^ (m * r - 1) * (qbin q k r + ((q : ℚ) - 1) * qbin q (k - h) r) -
          ∑ j ∈ Finset.range r, (cntHTrace F k m j h : ℚ) * qbin q (k - j) (r - j)) ∧
    ((k - h + 1 ≤ r ∧ r ≤ k) →
      (cntHTrace F k m r h : ℚ) =
        (q : ℚ) ^ (m * r - 1) * qbin q k r -
          ∑ j ∈ Finset.range r, (cntHTrace F k m j h : ℚ) * qbin q (k - j) (r - j)))

end Audit.A2823s25
