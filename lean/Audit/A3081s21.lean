import Mathlib

set_option autoImplicit false

namespace Audit.A3081s21

def intervalNs (n : ℕ) : Finset ℕ := Finset.Icc 1 n
def binomFam (n r : ℕ) : Finset (Finset ℕ) := (intervalNs n).powersetCard r
def shiftSet (i j : ℕ) (A : Finset ℕ) : Finset ℕ := if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A
def shiftFam (i j : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.image (fun A => if shiftSet i j A ∈ F then A else shiftSet i j A)
def shiftedFam (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ i ∈ intervalNs n, ∀ j ∈ intervalNs n, j < i → shiftFam i j F = F
def famIso (n : ℕ) (F G : Finset (Finset ℕ)) : Prop :=
  ∃ e : ℕ ≃ ℕ, (∀ x : ℕ, x ∈ intervalNs n ↔ e x ∈ intervalNs n) ∧
    G = F.image (fun A => A.image e)
def kFam (n : ℕ) : Finset (Finset ℕ) :=
  (binomFam n 3).filter (fun K => 2 ≤ (K ∩ intervalNs 3).card)
def claim_1 : Prop :=
  ∀ n : ℕ, ∀ F : Finset (Finset ℕ), F ⊆ binomFam n 3 → famIso n F (kFam n) →
    ∀ i ∈ intervalNs n, ∀ j ∈ intervalNs n,
      famIso n (shiftFam i j F) (kFam n) ∧
      ∃ Fp : Finset (Finset ℕ), shiftedFam n Fp ∧ Fp = kFam n ∧
        ∃ phiPrime : Finset ℕ → Finset ℕ, (kFam n).image phiPrime = kFam n

end Audit.A3081s21
