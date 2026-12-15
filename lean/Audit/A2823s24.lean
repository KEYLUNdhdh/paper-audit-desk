import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s24

noncomputable def qbin (q s t : ℕ) : ℚ :=
  if t > s then 0 else ∏ i ∈ Finset.range t, (((q : ℚ) ^ (s - i) - 1) / ((q : ℚ) ^ (i + 1) - 1))

noncomputable def cntRank (F : Type) [Field F] (k m r : ℕ) : ℕ :=
  Nat.card { M : Matrix (Fin k) (Fin m) F // Matrix.rank M = r }

noncomputable def claim_1 : Prop :=
  ∀ (q k m r : ℕ) (F : Type) [Field F] [Fintype F],
    Fintype.card F = q → IsPrimePow q → 0 < k → k ≤ m → r ≤ k →
    (cntRank F k m r : ℚ) =
      qbin q m r * ∏ i ∈ Finset.range r, ((q : ℚ) ^ k - (q : ℚ) ^ i)

end Audit.A2823s24
