import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s7

def etaInt (F : Type) [Field F] [Fintype F] [DecidableEq F] (a : F) : ℤ :=
  if a = 0 then 0 else if ∃ r : F, a = r * r then 1 else -1
def cOmega (F : Type) [Field F] [Fintype F] [DecidableEq F] (c : F) (d i : ℕ) : ℕ :=
  (Finset.univ.filter (fun b : F => (Finset.univ.filter (fun x : F => (x + 1) ^ d - c * x ^ d = b)).card = i)).card
def claim_1 : Prop :=
  ∀ (p n : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] (c : F),
    Nat.Prime p → Fintype.card F = p ^ n →
    (p % 4 = 1 ∨ (p % 4 = 3 ∧ Even n)) →
    c * c = -1 →
    Even n → (p % 8 = 3 ∨ p % 8 = 7) →
    let d : ℕ := (p ^ n + 1) / 2
    (cOmega F c d 0 : ℚ) = (1 / 8) * ((p ^ n : ℚ) + 2 * ((- (p : ℚ)) ^ (n / 2)) + 5) ∧
    (cOmega F c d 1 : ℚ) = (1 / 4) * (3 * (p ^ n : ℚ) - 2 * ((- (p : ℚ)) ^ (n / 2)) - 5) ∧
    (cOmega F c d 2 : ℚ) = (1 / 8) * ((p ^ n : ℚ) + 2 * ((- (p : ℚ)) ^ (n / 2)) + 5)

end Audit.A3774s7
