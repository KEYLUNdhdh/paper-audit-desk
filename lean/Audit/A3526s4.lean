import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s4

def Precedes (A B : Finset ℕ) : Prop :=
  A ≠ B ∧ A.card = B.card ∧ ∀ i : ℕ, i < A.card →
    (A.sort (· ≤ ·)).getD i 0 ≤ (B.sort (· ≤ ·)).getD i 0

def IsInitial (Fam : Finset (Finset ℕ)) (m k : ℕ) : Prop :=
  ∀ G ∈ (Finset.Icc 1 m).powersetCard k, ∀ F ∈ Fam, Precedes G F → G ∈ Fam

def matchingNumber (F : Finset (Finset ℕ)) : ℕ :=
  ((F.powerset.filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)).image Finset.card).sup id

def specialSet (k s : ℕ) : Finset ℕ :=
  (Finset.Icc 1 k).image (fun j => j * (s + 1))

def claim_1 : Prop :=
  ∀ m k s : ℕ, 0 < m → 0 < k → 0 < s →
    ∀ F : Finset (Finset ℕ), F ⊆ (Finset.Icc 1 m).powersetCard k →
      IsInitial F m k → matchingNumber F ≤ s →
        specialSet k s ∉ F ∧
          ∀ A ∈ F, ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧
            i ≤ (A ∩ Finset.Icc 1 (i * (s + 1) - 1)).card

end Audit.A3526s4
