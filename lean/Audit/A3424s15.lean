import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s15

/-- The q-cyclotomic coset modulo n containing i. -/
def qCyclotomicCoset (q n i : ℕ) : Finset ℕ :=
  (Finset.range n).image (fun ℓ => i * q^ℓ % n)

/-- Whether i is a q-cyclotomic coset leader modulo n (i.e., i is the minimum of its coset). -/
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
  (∀ i < n, isQCosetLeader q n i → i ≤ δ ∨ ∃ δ₁ < n, isLargestCosetLeader q n δ₁ ∧ δ₁ > i)

/-- δ is the third largest q-cyclotomic coset leader modulo n. -/
def isThirdLargestCosetLeader (q n δ : ℕ) : Prop :=
  isQCosetLeader q n δ ∧
  (∃ δ₂ : ℕ, δ₂ < n ∧ isSecondLargestCosetLeader q n δ₂ ∧ δ₂ > δ) ∧
  (∀ i < n, isQCosetLeader q n i → i ≤ δ ∨ ∃ δ₂ < n, isSecondLargestCosetLeader q n δ₂ ∧ δ₂ > i)

/-- δ_1 = (q-1)q^{m-1} - 1 -/
def delta1 (q m : ℕ) : ℕ := (q - 1) * q^(m - 1) - 1

/-- δ_2 = (q-1)q^{m-1} - 1 - q^{⌊(m-1)/2⌋} -/
def delta2 (q m : ℕ) : ℕ := (q - 1) * q^(m - 1) - 1 - q^((m - 1) / 2)

/-- δ_3 = (q-1)q^{m-1} - 1 - q^{⌊(m+1)/2⌋} -/
def delta3 (q m : ℕ) : ℕ := (q - 1) * q^(m - 1) - 1 - q^((m + 1) / 2)

/-- n = q^m - 1 -/
def nOf (q m : ℕ) : ℕ := q^m - 1

/-- Minimal polynomial degree (size of cyclotomic coset) of α^i over GF(q) -/
def minPolyDeg (q m i : ℕ) : ℕ := qCyclotomicCosetSize q (nOf q m) i

/-- The narrow-sense primitive BCH code C_{(q,m,δ)} with design distance δ.
    Abstract: characterized by its dimension and minimum distance. -/
structure BCHCodeParams where
  length : ℕ
  dimension : ℕ
  minDist : ℕ

/-- The generator polynomial degree determines the dimension:
    k = n - deg(g_{(q,m,δ)}(x)). -/
def bchDimension (q m δ : ℕ) : ℕ := nOf q m - (Finset.range δ).sum (fun i => qCyclotomicCosetSize q (nOf q m) (i + 1))

/-- Bose distance of C_{(q,m,δ)}. -/
def bchBoseDistance (q m δ : ℕ) : ℕ := nOf q m - (Finset.range δ).sum (fun i => qCyclotomicCosetSize q (nOf q m) (i + 1))

/-- Whether a code meets the Griesmer bound:
    n ≥ ∑_{i=0}^{k-1} ⌈d/q^i⌉ -/
def meetsGriesmerBound (q n k d : ℕ) : Prop :=
  n ≥ (Finset.range k).sum (fun i => (d + q^i - 1) / q^i)

/-- The dual minimum distance of a code. -/
def dualMinDist (q m δ : ℕ) (isTilde : Bool) : ℕ := 0

/-- Helper: whether the design distance is a coset leader (used in BCH code theory). -/
def designDistIsCosetLeader (q m δ : ℕ) : Prop := isQCosetLeader q (nOf q m) δ

/-- Helper for the paper's convention that q is a power of a prime. -/
def IsPrimePowerOf (p q : ℕ) : Prop := ∃ m : ℕ, 1 ≤ m ∧ p^m = q

/-- Helper: p is prime and q is a power of p. -/
def PaperConvention (p q m : ℕ) : Prop :=
  Nat.Prime p ∧ (∃ e : ℕ, 1 ≤ e ∧ p^e = q) ∧ 1 < m

def claim_1 : Prop :=
  ∀ p q m : ℕ, PaperConvention p q m →
  let n := nOf q m
  let δ₃ := delta3 q m
  4 ≤ m →
  isThirdLargestCosetLeader q n δ₃ ∧
  qCyclotomicCosetSize q n δ₃ = m

end Audit.A3424s15
