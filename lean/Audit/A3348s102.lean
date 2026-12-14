import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s102

def countN2 {F : Type*} [DecidableEq F] [AddCommMonoid F]
    (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  ((D.powersetCard k).filter (fun s => (∑ x ∈ s, x) = b)).card

def fallingRat (x : ℚ) (k : ℕ) : ℚ :=
  ∏ i ∈ Finset.range k, (x - (i : ℚ))

def binomRat (x : ℚ) (k : ℕ) : ℚ :=
  fallingRat x k / (k.factorial : ℚ)

def vRat {F : Type*} [Zero F] [DecidableEq F] (q : ℕ) (b : F) : ℚ :=
  if b = 0 then (q : ℚ) - 1 else -1

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p : ℕ),
    Nat.Prime p → CharP F p →
    ∀ (k : ℕ) (b : F), 1 ≤ k → k ≤ Fintype.card F - 1 →
      (countN2 (Finset.univ.erase (0 : F)) k b : ℚ) =
        (1 / (Fintype.card F : ℚ)) * binomRat ((Fintype.card F : ℚ) - 1) k +
        (-1 : ℚ) ^ (k + k / p) * (vRat (Fintype.card F) b / (Fintype.card F : ℚ)) *
          binomRat ((Fintype.card F : ℚ) / (p : ℚ) - 1) (k / p)

end Audit.A3348s102
