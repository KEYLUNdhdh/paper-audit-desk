import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s7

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

def shadow (G : Finset (Finset ℕ)) (k : ℕ) : Finset (Finset ℕ) :=
  G.biUnion (fun F => F.powersetCard (k - 1))

def claim_1 : Prop :=
  ∀ m k s : ℕ, 0 < m → 1 < k → 0 < s →
    ∀ G : Finset (Finset ℕ), G ⊆ kSets m k → isInitial m k G →
      nu (shadow G k) ≤ s →
      ∀ F ∈ G, ∃ i : ℕ, 1 ≤ i ∧ i < k ∧
        i + 1 ≤ (F ∩ Finset.Icc 1 (i * (s + 1) - 1)).card

end Audit.A3526s7
