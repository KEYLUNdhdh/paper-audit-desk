import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s2

def etaInt (F : Type) [Field F] [Fintype F] [DecidableEq F] (a : F) : ℤ :=
  if a = 0 then 0 else if ∃ r : F, a = r * r then 1 else -1
def cOmega (F : Type) [Field F] [Fintype F] [DecidableEq F] (c : F) (d i : ℕ) : ℕ :=
  (Finset.univ.filter (fun b : F => (Finset.univ.filter (fun x : F => (x + 1) ^ d - c * x ^ d = b)).card = i)).card
def claim_1 : Prop :=
  ∀ (p n : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Nat.Prime p → Odd p → 1 ≤ n → Fintype.card F = p ^ n →
    let d : ℕ := (p ^ n + 1) / 2
    let c : F := -1
    (etaInt F (-1) = 1 →
      (cOmega F c d 0 : ℚ) = ((p ^ n : ℚ) - 1) / 2 ∧
      (cOmega F c d 1 : ℚ) = ((p ^ n : ℚ) - 3) / 2 ∧
      (cOmega F c d ((p ^ n + 3) / 4) : ℚ) = 2) ∧
    (etaInt F (-1) = -1 →
      (cOmega F c d 0 : ℚ) = (3 * (p ^ n : ℚ) - 5) / 4 ∧
      (cOmega F c d 2 : ℚ) = ((p ^ n : ℚ) - 3) / 4 ∧
      (cOmega F c d ((p ^ n + 1) / 4) : ℚ) = 1 ∧
      (cOmega F c d ((p ^ n + 5) / 4) : ℚ) = 1)

end Audit.A3774s2
