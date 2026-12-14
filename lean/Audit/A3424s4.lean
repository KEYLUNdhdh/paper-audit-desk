import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s4

/-- The q-cyclotomic coset modulo n containing i. -/
def qCyclotomicCoset (q n i : ℕ) : Finset ℕ :=
  (Finset.range n).image (fun ℓ => i * q^ℓ % n)

/-- Whether i is a q-cyclotomic coset leader modulo n. -/
def isQCosetLeader (q n i : ℕ) : Prop :=
  i ∈ qCyclotomicCoset q n i ∧
  ∀ j ∈ qCyclotomicCoset q n i, i ≤ j

/-- The size of the q-cyclotomic coset of i modulo n. -/
def qCyclotomicCosetSize (q n i : ℕ) : ℕ :=
  (qCyclotomicCoset q n i).card

/-- δ is the largest q-cyclotomic coset leader modulo n. -/
def isLargestCosetLeader (q n δ : ℕ) : Prop :=
  isQCosetLeader q n δ ∧
  ∀ i < n, isQCosetLeader q n i → i ≤ δ

/-- δ is the second largest q-cyclotomic coset leader modulo n. -/
def isSecondLargestCosetLeader (q n δ : ℕ) : Prop :=
  isQCosetLeader q n δ ∧
  (∃ δ₁ : ℕ, δ₁ < n ∧ isLargestCosetLeader q n δ₁ ∧ δ₁ > δ) ∧
  (∀ i < n, isQCosetLeader q n i → (i ≤ δ) ∨ (∃ δ₁ < n, isLargestCosetLeader q n δ₁ ∧ δ₁ > i))

/-- n = q^m - 1 -/
def nOf (q m : ℕ) : ℕ := q^m - 1

/-- δ_2 = (q-1)q^{m-1} - 1 - q^{⌊(m-1)/2⌋} -/
def delta2 (q m : ℕ) : ℕ := (q - 1) * q^(m - 1) - 1 - q^((m - 1) / 2)

/-- Paper convention: q is a power of prime p, m > 1. -/
def PaperConvention (p q m : ℕ) : Prop :=
  Nat.Prime p ∧ (∃ e : ℕ, 1 ≤ e ∧ p^e = q) ∧ 1 < m

def claim_1 : Prop :=
  ∀ p q m : ℕ, PaperConvention p q m →
  let n := nOf q m
  let δ₂ := delta2 q m
  isSecondLargestCosetLeader q n δ₂ ∧
  (m % 2 = 1 → qCyclotomicCosetSize q n δ₂ = m) ∧
  (m % 2 = 0 → qCyclotomicCosetSize q n δ₂ = m / 2)

end Audit.A3424s4
