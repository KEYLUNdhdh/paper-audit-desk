import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s12

noncomputable def etaQuad {K : Type} [Field K] [DecidableEq K] (a : K) : ℤ := by
  classical
  exact if a = 0 then 0 else if IsSquare a then 1 else -1

noncomputable def omegaVal {K : Type} [Field K] (p n : ℕ) (c : K) (i : ℕ) : ℕ :=
  Nat.card {b : K // Nat.card {x : K // (x + 1) ^ ((p ^ n + 1) / 2) - c * x ^ ((p ^ n + 1) / 2) = b} = i}

noncomputable def curveTrace {K : Type} [Field K] (p n : ℕ) (c : K) : ℤ :=
  (Nat.card {xy : K × K // xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2)} : ℤ) - (((p ^ n : ℕ) : ℤ) + 1)

def claim_1 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [DecidableEq K] [Fintype K] [CharP K p],
    p.Prime → Odd p → 1 ≤ n → Fintype.card K = p ^ n →
    ∀ c : K, c ≠ 0 → c ≠ 1 → c ≠ -1 →
      etaQuad (-1 : K) = -1 → etaQuad (1 - c) = -1 → etaQuad (1 + c) = 1 →
      (omegaVal p n c 0 : ℚ) = (1 / 8) * (3 * (p ^ n : ℚ) + (curveTrace p n c : ℚ) + 3 + 4 * (etaQuad (2 : K) : ℚ)) ∧
      (omegaVal p n c 1 : ℚ) = (1 / 4) * ((p ^ n : ℚ) - (curveTrace p n c : ℚ) + 1) ∧
      (omegaVal p n c 2 : ℚ) = (1 / 8) * (3 * (p ^ n : ℚ) + (curveTrace p n c : ℚ) - 5 - 4 * (etaQuad (2 : K) : ℚ))

end Audit.A3774s12
