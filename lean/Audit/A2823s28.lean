import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s28

noncomputable def qbin (q s t : ℕ) : ℚ :=
  if t > s then 0 else ∏ i ∈ Finset.range t, (((q : ℚ) ^ (s - i) - 1) / ((q : ℚ) ^ (i + 1) - 1))

def hTrace (F : Type) [Field F] (k m h : ℕ) (M : Matrix (Fin k) (Fin m) F) : F :=
  ∑ i ∈ Finset.range h,
    if hi : i < k ∧ i < m then M ⟨i, hi.1⟩ ⟨i, hi.2⟩ else 0

noncomputable def cntHTrace (F : Type) [Field F] (k m r h : ℕ) : ℕ :=
  Nat.card { M : Matrix (Fin k) (Fin m) F // Matrix.rank M = r ∧ hTrace F k m h M = 0 }

def expFactor (q m r s : ℕ) : ℚ :=
  (-1 : ℚ) ^ (((r : ℤ) - (s : ℤ)).natAbs) *
    (q : ℚ) ^ (m * s) *
    (q : ℚ) ^ ((((r : ℤ) - (s : ℤ)) * ((r : ℤ) - (s : ℤ) - 1) / 2).natAbs)

noncomputable def claim_1 : Prop :=
  ∀ (q k m h r : ℕ) (F : Type) [Field F] [Fintype F],
    Fintype.card F = q → IsPrimePow q → 1 ≤ k → k ≤ m → 1 ≤ h → h ≤ k → r ≤ k →
      (cntHTrace F k m r h : ℚ) =
        (1 / (q : ℚ)) *
          ∑ s ∈ Finset.range (k + 1),
            expFactor q m r s * qbin q (k - s) (k - r) *
              (qbin q k s + ((q : ℚ) - 1) * qbin q (k - h) s)

end Audit.A2823s28
