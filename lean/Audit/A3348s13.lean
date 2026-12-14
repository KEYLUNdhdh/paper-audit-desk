import Mathlib

set_option autoImplicit false

namespace Audit.A3348s13

open Finset
def Ncount {F : Type} [Field F] [Fintype F] [DecidableEq F] (k : ℕ) (b : F) (D : Finset F) : ℕ :=
  ((Finset.powersetCard k D).filter (fun s => ∑ x ∈ s, x = b)).card
def UnimodalOn (a : ℕ → ℕ) (lo hi : ℕ) : Prop :=
  ∃ t : ℕ, lo ≤ t ∧ t ≤ hi ∧
    (∀ i : ℕ, lo ≤ i → i < t → a i ≤ a (i + 1)) ∧
    (∀ i : ℕ, t ≤ i → i < hi → a (i + 1) ≤ a i)
def SymmetricOn (a : ℕ → ℕ) (lo hi : ℕ) : Prop :=
  ∀ i : ℕ, lo ≤ i → i ≤ hi → a i = a (lo + hi - i)
def claim_1 : Prop :=
  ∀ (p q : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p],
    Nat.Prime p → p ∣ q → Fintype.card F = q →
    ∀ b : F,
      (UnimodalOn (fun k => Ncount k b Finset.univ) 1 q ∧
        SymmetricOn (fun k => Ncount k b Finset.univ) 1 q) ∧
      (UnimodalOn (fun k => Ncount k b (Finset.univ \ {0})) 1 (q - 1) ∧
        SymmetricOn (fun k => Ncount k b (Finset.univ \ {0})) 1 (q - 1))

end Audit.A3348s13
