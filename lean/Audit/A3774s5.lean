import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s5

noncomputable def quadChar {K : Type*} [Field K] (a : K) : ℤ := by
  classical
  exact if a = 0 then 0 else if IsSquare a then 1 else -1

def countSol {K : Type*} [Field K] [Fintype K] [DecidableEq K] (c : K) (d : ℕ) (b : K) : ℕ :=
  Finset.card (Finset.univ.filter (fun x : K => (x + 1) ^ d - c * x ^ d = b))

def omegaC {K : Type*} [Field K] [Fintype K] [DecidableEq K] (c : K) (d i : ℕ) : ℕ :=
  Finset.card (Finset.univ.filter (fun b : K => countSol c d b = i))

def frobTrace {K : Type*} [Field K] [Fintype K] [DecidableEq K] (c : K) : ℤ :=
  (Finset.card (Finset.univ.filter (fun xy : K × K => xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2))) : ℤ) - ((Fintype.card K : ℤ) + 1)

def claim_1 : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → Odd p → 1 ≤ n →
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], Fintype.card K = p ^ n →
  ∀ c : K, c ≠ 0 → c ≠ 1 → c ≠ -1 → quadChar (-1 : K) = 1 →
  quadChar (1 - c) = 1 → quadChar (1 + c) = -1 →
  let d := (p ^ n + 1) / 2
  let apn := frobTrace c
  ((omegaC c d 1 : ℚ) = 1 / 4 * ((p ^ n : ℚ) + (apn : ℚ) + 1) +
      (if quadChar (2 : K) = 1 ∧ quadChar c = 1 then 2 else if quadChar c = -1 then 1 else if quadChar (2 : K) = -1 ∧ quadChar c = 1 then 0 else 0)) ∧
  ((omegaC c d 2 : ℚ) = 1 / 4 * ((p ^ n : ℚ) - (apn : ℚ) - 7)) ∧
  ((omegaC c d 3 : ℚ) = (if quadChar c = -1 then 1 else if quadChar c = 1 then 0 else 0)) ∧
  ((omegaC c d 4 : ℚ) = 1 / 16 * ((p ^ n : ℚ) + (apn : ℚ) - 3 - 4 * (quadChar (2 : K) : ℚ) * (1 + (quadChar c : ℚ)))) ∧
  ((omegaC c d 0 : ℚ) = (p ^ n : ℚ) - ((omegaC c d 1 : ℚ) + (omegaC c d 2 : ℚ) + (omegaC c d 3 : ℚ) + (omegaC c d 4 : ℚ)))

end Audit.A3774s5
