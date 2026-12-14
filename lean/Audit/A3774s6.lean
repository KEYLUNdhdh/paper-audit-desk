import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s6

noncomputable def etaQ {K : Type*} [Field K] [DecidableEq K] [Fintype K] (a : K) : ℤ :=
  if a = 0 then 0 else if a ^ ((Fintype.card K - 1) / 2) = 1 then 1 else -1

noncomputable def aTrace {K : Type*} [Field K] [DecidableEq K] [Fintype K]
    (p n : ℕ) (c : K) : ℤ :=
  ((Finset.univ.filter (fun xy : K × K =>
    xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2))).card : ℤ) - (p ^ n : ℤ)

noncomputable def solCount {K : Type*} [Field K] [DecidableEq K] [Fintype K]
    (p n : ℕ) (c b : K) : ℕ :=
  (Finset.univ.filter (fun x : K =>
    (x + 1) ^ ((p ^ n + 1) / 2) - c * x ^ ((p ^ n + 1) / 2) = b)).card

noncomputable def cw {K : Type*} [Field K] [DecidableEq K] [Fintype K]
    (p n : ℕ) (c : K) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun b : K => solCount p n c b = i)).card

noncomputable def extra1 {K : Type*} [Field K] [DecidableEq K] [Fintype K]
    (c : K) : ℚ :=
  if etaQ (2 : K) = 1 ∧ etaQ c = 1 then 0
  else if etaQ c = -1 then 1
  else if etaQ (2 : K) = -1 ∧ etaQ c = 1 then 2
  else 0

noncomputable def extra3 {K : Type*} [Field K] [DecidableEq K] [Fintype K]
    (c : K) : ℚ :=
  if etaQ (2 : K) = 1 ∧ etaQ c = 1 then 2
  else if etaQ c = -1 then 1
  else if etaQ (2 : K) = -1 ∧ etaQ c = 1 then 0
  else 0

def claim_1 : Prop :=
  ∀ (p n : ℕ) {K : Type*} [Field K] [DecidableEq K] [Fintype K],
    p.Prime → Odd p → 1 ≤ n → CharP K p → Fintype.card K = p ^ n →
    ∀ c : K, c ≠ 0 → c ≠ 1 → c ≠ -1 →
      etaQ (-1 : K) = 1 → etaQ (1 - c) = -1 → etaQ (1 + c) = 1 →
      (cw p n c 1 : ℚ) =
        (1 / 4) * ((p ^ n : ℚ) + (aTrace p n c : ℚ) + 1) + extra1 c ∧
      (cw p n c 2 : ℚ) =
        (1 / 4) * ((p ^ n : ℚ) - (aTrace p n c : ℚ) - 7) ∧
      (cw p n c 3 : ℚ) = extra3 c ∧
      (cw p n c 4 : ℚ) =
        (1 / 16) * ((p ^ n : ℚ) + (aTrace p n c : ℚ) - 3 +
          4 * (etaQ (2 : K) : ℚ) * (1 + (etaQ c : ℚ))) ∧
      (cw p n c 0 : ℚ) =
        (p ^ n : ℚ) - ((cw p n c 1 : ℚ) + (cw p n c 2 : ℚ) +
          (cw p n c 3 : ℚ) + (cw p n c 4 : ℚ))

end Audit.A3774s6
