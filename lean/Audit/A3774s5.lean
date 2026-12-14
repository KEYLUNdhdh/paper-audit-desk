import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s5

noncomputable def etaVal {K : Type} [Field K] (a : K) : ℤ := by
  classical
  exact if a = 0 then 0 else if IsSquare a then 1 else -1

def dExp (p n : ℕ) : ℕ := (p ^ n + 1) / 2

def aVal {K : Type} [Field K] [Fintype K] [DecidableEq K] (c : K) : ℤ :=
  ((Finset.univ.filter fun xy : K × K => xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2)).card : ℤ)
    - (Fintype.card K : ℤ)

def cSolCard {K : Type} [Field K] [Fintype K] [DecidableEq K] (p n : ℕ) (c b : K) : ℕ :=
  (Finset.univ.filter fun x : K => (x + 1) ^ (dExp p n) - c * x ^ (dExp p n) = b).card

def omegaVal {K : Type} [Field K] [Fintype K] [DecidableEq K] (p n : ℕ) (c : K) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun b : K => cSolCard p n c b = i).card

noncomputable def extra1Val {K : Type} [Field K] (c : K) : ℤ :=
  if etaVal (2 : K) = 1 ∧ etaVal c = 1 then 2
  else if etaVal c = -1 then 1
  else if etaVal (2 : K) = -1 ∧ etaVal c = 1 then 0
  else 0

noncomputable def extra3Val {K : Type} [Field K] (c : K) : ℤ :=
  if etaVal c = -1 then 1
  else if etaVal c = 1 then 0
  else 0

def claim_1 : Prop :=
  ∀ (p n : ℕ), p.Prime → Odd p → 1 ≤ n →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K = p ^ n →
      ∀ c : K, c ≠ 0 → c ≠ 1 → c ≠ -1 →
        etaVal (-1 : K) = 1 → etaVal (1 - c) = 1 → etaVal (1 + c) = -1 →
        (omegaVal p n c 1 : ℚ)
            = (1 / 4) * ((p ^ n : ℚ) + (aVal c : ℚ) + 1) + (extra1Val c : ℚ)
          ∧ (omegaVal p n c 2 : ℚ)
            = (1 / 4) * ((p ^ n : ℚ) - (aVal c : ℚ) - 7)
          ∧ (omegaVal p n c 3 : ℚ) = (extra3Val c : ℚ)
          ∧ (omegaVal p n c 4 : ℚ)
            = (1 / 16) * ((p ^ n : ℚ) + (aVal c : ℚ) - 3
                - 4 * (etaVal (2 : K) : ℚ) * (1 + (etaVal c : ℚ)))
          ∧ (omegaVal p n c 0 : ℚ)
            = (p ^ n : ℚ)
              - ((omegaVal p n c 1 : ℚ) + (omegaVal p n c 2 : ℚ)
                  + (omegaVal p n c 3 : ℚ) + (omegaVal p n c 4 : ℚ))

end Audit.A3774s5
