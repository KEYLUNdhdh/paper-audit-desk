import Mathlib

set_option autoImplicit false

namespace Audit.A3348s9

def fallingQ (x : ℚ) (k : ℕ) : ℚ :=
  ∏ i ∈ Finset.range k, (x - (i : ℚ))

def gchooseQ (x : ℚ) (k : ℕ) : ℚ :=
  fallingQ x k / (Nat.factorial k : ℚ)

def vfun {F : Type} [Zero F] [DecidableEq F] (q : ℕ) (b : F) : ℚ :=
  if b = 0 then (q : ℚ) - 1 else -1

def dfun (p q k : ℕ) : ℚ :=
  - ((-1 : ℚ) ^ (k + k / p)) * (Nat.factorial k : ℚ) *
    gchooseQ ((q : ℚ) / (p : ℚ) - 1) (k / p)

def Mfun {F : Type} [DecidableEq F] [Fintype F] [AddCommMonoid F]
    (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  (Finset.univ.filter (fun x : Fin k → F =>
    Function.Injective x ∧ (∀ i, x i ∈ D) ∧ ∑ i, x i = b)).card

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p q : ℕ),
    p.Prime → CharP F p → q = Fintype.card F →
    ∀ (k : ℕ) (b : F), 1 ≤ k → k ≤ q - 1 →
      (Mfun (Finset.univ.filter (fun x : F => x ≠ 0)) k b : ℚ) =
        (fallingQ ((q : ℚ) - 1) k - vfun q b * dfun p q k) / (q : ℚ) ∧
      (Mfun Finset.univ k b : ℚ) =
        (fallingQ (q : ℚ) k -
          vfun q b * (dfun p q k + (k : ℚ) * dfun p q (k - 1))) / (q : ℚ)

end Audit.A3348s9
