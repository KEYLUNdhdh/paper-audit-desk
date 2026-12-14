import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s5

def Precedes (A B : Finset ℕ) : Prop :=
  A.card = B.card ∧ A ≠ B ∧
    ∀ t : ℕ, (B.filter (fun x => x ≤ t)).card ≤ (A.filter (fun x => x ≤ t)).card

def InitialFam (n k : ℕ) (ff : Finset (Finset ℕ)) : Prop :=
  ∀ G F : Finset ℕ, G ∈ (Finset.Icc 1 n).powersetCard k → F ∈ ff → Precedes G F → G ∈ ff

def MatchingLe (ff : Finset (Finset ℕ)) (s : ℕ) : Prop :=
  ∀ M : Finset (Finset ℕ), M ⊆ ff →
    (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) → M.card ≤ s

def FamEmpty (s : ℕ) (ff : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  ff.filter (fun F => F ∩ Finset.Icc 1 (s + 1) = ∅)

def ShadowFam (G : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  G.biUnion (fun F => F.powersetCard (F.card - 1))

def claim_1 : Prop :=
  ∀ (n k s : ℕ) (ff : Finset (Finset ℕ)),
    0 < n → 0 < k → 0 < s → n ≥ k * (s + 1) →
    ff ⊆ (Finset.Icc 1 n).powersetCard k →
    InitialFam n k ff → MatchingLe ff s →
    (FamEmpty s ff).card ≤ s * (ShadowFam (FamEmpty s ff)).card

end Audit.A3526s5
