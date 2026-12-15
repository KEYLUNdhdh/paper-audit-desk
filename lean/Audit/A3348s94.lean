import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s94

def descFactR : ℚ → ℕ → ℚ
  | _, 0 => 1
  | x, t + 1 => descFactR x t * (x - t)
def binomR (x : ℚ) (t : ℕ) : ℚ :=
  descFactR x t / (t.factorial : ℚ)
def mCount (F : Type) [Field F] [Fintype F] [DecidableEq F] (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  (Finset.univ.filter (fun f : Fin k → F => (∀ i, f i ∈ D) ∧ Function.Injective f ∧ ∑ i, f i = b)).card
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p q k : ℕ) [CharP F p] [Fact p.Prime],
    q = Fintype.card F → p = ringChar F →
    ∀ (Dstar : Finset F), Dstar = Finset.univ \ {0} →
    let d : ℚ := (mCount F Dstar k 1 : ℚ) - (mCount F Dstar k 0 : ℚ)
    d = -(-1 : ℚ) ^ (k + k / p) * (k.factorial : ℚ) * binomR ((q / p : ℚ) - 1) (k / p)

end Audit.A3348s94
