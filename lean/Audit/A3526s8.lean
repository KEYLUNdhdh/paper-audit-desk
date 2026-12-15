import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s8

def Icc_set (n : ℕ) : Finset ℕ := Finset.Icc 1 n

def initial (G : Finset (Finset ℕ)) : Prop :=
  ∀ F ∈ G, ∀ F' : Finset ℕ, F'.card = F.card → F' ≠ F →
    (∀ i : ℕ, i < F.card → (F'.sort (· ≤ ·)).getD i 0 ≤ (F.sort (· ≤ ·)).getD i 0) → F' ∈ G

def matchingNumber (G : Finset (Finset ℕ)) : ℕ :=
  Finset.sup (Finset.powerset G) (fun M => if (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) then M.card else 0)

def shadow (G : Finset (Finset ℕ)) (k : ℕ) : Finset (Finset ℕ) :=
  G.biUnion (fun F => (Finset.powerset F).filter (fun H => H.card = k - 1))

def validIs (F : Finset ℕ) (s k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (k - 1)).filter (fun i => (F ∩ Icc_set (i * (s + 1) - 1)).card ≥ i + 1)

def iF (F : Finset ℕ) (s k : ℕ) : ℕ := (validIs F s k).sup id

def tail (F : Finset ℕ) (s k : ℕ) : Finset ℕ := F \ Icc_set (iF F s k * (s + 1) - 1)

def resShadow (G : Finset (Finset ℕ)) (s k : ℕ) : Finset (Finset ℕ) :=
  (shadow G k).filter (fun H => ∃ F ∈ G, tail F s k ⊆ H ∧ H ⊆ F)

def subFamily (G : Finset (Finset ℕ)) (s k i : ℕ) : Finset (Finset ℕ) :=
  G.filter (fun F => iF F s k = i)

def claim_1 : Prop :=
  ∀ (m k s : ℕ), ∀ (G : Finset (Finset ℕ)),
    (∀ F ∈ G, F ⊆ Icc_set m) →
    (∀ F ∈ G, F.card = k) →
    initial G →
    matchingNumber (shadow G k) ≤ s →
    ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 →
      (s * i : ℕ) * (resShadow (subFamily G s k i) s k).card ≥ (i + 1) * (subFamily G s k i).card ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 → i ≠ j →
        Disjoint (resShadow (subFamily G s k i) s k) (resShadow (subFamily G s k j) s k)

end Audit.A3526s8
