import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s3

def kSets (m k : ℕ) : Finset (Finset ℕ) :=
  Finset.powersetCard k (Finset.Icc 1 m)

def elemAt (A : Finset ℕ) (i : ℕ) : ℕ :=
  (A.sort (· ≤ ·)).getD i 0

def precedes (A B : Finset ℕ) : Prop :=
  A.card = B.card ∧ A ≠ B ∧ ∀ i : ℕ, i < A.card → elemAt A i ≤ elemAt B i

def isInitial (m k : ℕ) (ff : Finset (Finset ℕ)) : Prop :=
  ∀ F ∈ ff, ∀ G ∈ kSets m k, precedes G F → G ∈ ff

def nu (ff : Finset (Finset ℕ)) : ℕ :=
  (ff.powerset.filter (fun B => ∀ F ∈ B, ∀ G ∈ B, F ≠ G → Disjoint F G)).sup
    (fun B => B.card)

def claim_1 : Prop :=
  ∀ m k : ℕ,
    ∀ ffTilde : Finset (Finset ℕ), ffTilde ⊆ kSets m k →
      ∃ ff : Finset (Finset ℕ), ff ⊆ kSets m k ∧ isInitial m k ff ∧
        ff.card = ffTilde.card ∧ nu ff ≤ nu ffTilde

end Audit.A3526s3
