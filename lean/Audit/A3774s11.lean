import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s11

noncomputable def etaZ {K : Type*} [Field K] (a : K) : ℤ := by
  classical
  exact if a = 0 then 0 else if IsSquare a then 1 else -1

noncomputable def cDeltaCount {K : Type*} [Field K] [Fintype K] (d : ℕ) (c b : K) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : K => (x + 1) ^ d - c * x ^ d = b).card

noncomputable def cOmega {K : Type*} [Field K] [Fintype K] (d : ℕ) (c : K) (i : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun b : K => cDeltaCount d c b = i).card

noncomputable def aTrace {K : Type*} [Field K] [Fintype K] (p n : ℕ) (c : K) : ℤ := by
  classical
  exact ((Finset.univ.filter fun xy : K × K => xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2)).card : ℤ) + 1 - ((p ^ n : ℤ) + 1)

def claim_1 : Prop :=
  ∀ (p n : ℕ) (K : Type*) [Field K] [Fintype K],
    Nat.Prime p → Odd p → 1 ≤ n →
    CharP K p → Fintype.card K = p ^ n →
    ∀ c : K, c ≠ 0 → c ≠ 1 → c ≠ -1 →
      etaZ (-1 : K) = -1 →
      etaZ (1 - c : K) = 1 → etaZ (1 + c : K) = -1 →
      let d : ℕ := (p ^ n + 1) / 2
      let a : ℤ := aTrace p n c
      ((cOmega d c 0 : ℚ) = (1 / 8) * (3 * (p ^ n : ℚ) + (a : ℚ) - 21)) ∧
      ((cOmega d c 1 : ℚ) = (1 / 4) * ((p ^ n : ℚ) - (a : ℚ) + 1)) ∧
      ((cOmega d c 2 : ℚ) = (1 / 8) * (3 * (p ^ n : ℚ) + (a : ℚ) + 19))

end Audit.A3774s11
