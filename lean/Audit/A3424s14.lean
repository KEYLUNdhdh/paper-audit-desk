import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s14

structure LinearCode (F : Type) [Field F] [Fintype F] (n : ℕ) where
  words : Set (Fin n → F)
  zero_mem : (0 : Fin n → F) ∈ words
  add_closed : ∀ v w : Fin n → F, v ∈ words → w ∈ words → v + w ∈ words
  smul_closed : ∀ a : F, ∀ v : Fin n → F, v ∈ words → (fun i => a * v i) ∈ words
  nonzeroWeights : Finset ℕ
  nonzeroWeights_nonempty : nonzeroWeights.Nonempty
  minWeight : ℕ
  maxWeight : ℕ
  minWeight_pos : 0 < minWeight
  minWeight_mem : minWeight ∈ nonzeroWeights
  maxWeight_mem : maxWeight ∈ nonzeroWeights
  minWeight_le : ∀ w ∈ nonzeroWeights, minWeight ≤ w
  maxWeight_ge : ∀ w ∈ nonzeroWeights, w ≤ maxWeight
  minWeight_le_maxWeight : minWeight ≤ maxWeight

inductive BCHFamily where
  | delta2
  | delta3

structure PrimitiveBCHCode (F : Type) [Field F] [Fintype F] (q m : ℕ) where
  code : LinearCode F (q ^ m - 1)
  family : BCHFamily
  designDistance : ℕ

def secretSharingRatio {F : Type} [Field F] [Fintype F] {q m : ℕ}
    (C : PrimitiveBCHCode F q m) : ℚ :=
  (C.code.minWeight : ℚ) / C.code.maxWeight

def delta2 (q m : ℕ) : ℕ :=
  (q - 1) * q ^ (m - 1) - 1 - q ^ ((m - 1) / 2)

def delta3 (q m : ℕ) : ℕ :=
  (q - 1) * q ^ (m - 1) - 1 - q ^ ((m + 1) / 2)

def claim_1 : Prop :=
  ∀ (q m : ℕ) (F : Type) [Field F] [Fintype F]
      (C2 C3 : PrimitiveBCHCode F q m),
    (∃ p k : ℕ, p.Prime ∧ k ≥ 1 ∧ q = p ^ k) ∧
    Fintype.card F = q ∧
    m ≥ 5 ∧
    C2.family = BCHFamily.delta2 ∧
    C3.family = BCHFamily.delta3 ∧
    C2.designDistance = delta2 q m ∧
    C3.designDistance = delta3 q m ∧
    secretSharingRatio C2 > (q - 1 : ℚ) / q ∧
    secretSharingRatio C3 > (q - 1 : ℚ) / q

end Audit.A3424s14
