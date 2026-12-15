import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s3

def Precedes (A B : Finset ℕ) : Prop :=
  A ≠ B ∧ A.card = B.card ∧ ∀ i : ℕ, i < A.card →
    (A.sort (· ≤ ·)).getD i 0 ≤ (B.sort (· ≤ ·)).getD i 0

def IsInitial (Fam : Finset (Finset ℕ)) (m k : ℕ) : Prop :=
  ∀ G ∈ (Finset.Icc 1 m).powersetCard k, ∀ F ∈ Fam, Precedes G F → G ∈ Fam

def matchingNumber (F : Finset (Finset ℕ)) : ℕ :=
  ((F.powerset.filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)).image Finset.card).sup id

def claim_1 : Prop :=
  ∀ m k : ℕ, 0 < m → 0 < k →
    ∀ Ftilde : Finset (Finset ℕ), Ftilde ⊆ (Finset.Icc 1 m).powersetCard k →
      ∃ F : Finset (Finset ℕ), F ⊆ (Finset.Icc 1 m).powersetCard k ∧
        F.card = Ftilde.card ∧ matchingNumber F ≤ matchingNumber Ftilde ∧ IsInitial F m k

end Audit.A3526s3
