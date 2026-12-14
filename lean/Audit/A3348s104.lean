import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s104

open Finset
def Ncount {F : Type} [Field F] [Fintype F] [DecidableEq F] (k : ℕ) (b : F) (D : Finset F) : ℕ :=
  ((Finset.powersetCard k D).filter (fun s => ∑ x ∈ s, x = b)).card
def Ddel {F : Type} [Field F] [Fintype F] [DecidableEq F] (a : ℕ → F) (c : ℕ) : Finset F :=
  Finset.univ \ (Finset.image a (Finset.range c))
def claim_1 : Prop :=
  ∀ (p q c k : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p],
    Nat.Prime p → p ∣ q → Fintype.card F = q → 3 ≤ c →
    ∀ (a : ℕ → F) (b : F), Function.Injective a → a 0 = 0 → a 1 = 1 →
      (Ncount k b (Ddel a c) : ℤ) =
        (Ncount k b (Ddel a (c - 1)) : ℤ) -
          (Ncount (k - 1) (b - a (c - 1)) (Ddel a (c - 1)) : ℤ)

end Audit.A3348s104
