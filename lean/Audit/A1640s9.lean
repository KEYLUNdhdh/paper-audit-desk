import Mathlib

set_option autoImplicit false

namespace Audit.A1640s9

def blockSums (a b : ℕ) : List ℕ → ℕ → (ℕ → ℝ) → Prop
  | [], _, _ => True
  | p :: ps, off, x =>
      (∑ i ∈ Finset.range (p * (a + b)), x (off + i) = (p * b : ℝ)) ∧
      blockSums a b ps (off + p * (a + b)) x

def catalanPolytope (a b n : ℕ) : Set (ℕ → ℝ) :=
  {x | (∀ i, i < n * (a + b) → 0 ≤ x i) ∧
      (∑ i ∈ Finset.range (n * (a + b)), x i = (n * b : ℝ)) ∧
      ∀ t, t < n → ∀ q, q < b →
        (t * b + q + 1 : ℝ) ≤
          ∑ i ∈ Finset.range (t * (a + b) + a + q + 1), x i}

def uniformPolytope (a b n : ℕ) (lam : Nat.Partition n) : Set (ℕ → ℝ) :=
  {x | (∀ i, i < n * (a + b) → 0 ≤ x i) ∧
      blockSums a b (lam.parts.sort (fun u v => v ≤ u)) 0 x}

noncomputable def indicatorFun (S : Set (ℕ → ℝ)) (x : ℕ → ℝ) : ℚ :=
  Set.indicator S (fun _ => 1) x

def zLambda {n : ℕ} (lam : Nat.Partition n) : ℚ :=
  ∏ i ∈ Finset.range (n + 1),
    ((i : ℚ) ^ (Multiset.count i lam.parts) *
      (Multiset.count i lam.parts).factorial)

def catalanPoint (n : ℕ) : Nat.Partition n → ℝ :=
  fun lam => (((zLambda lam)⁻¹ : ℚ) : ℝ)

def omegaBar (r n : ℕ) : Set (Nat.Partition n → ℝ) :=
  {p | (∀ lam, 0 ≤ p lam) ∧ ∑ lam, p lam = 1}

noncomputable def claim_1 : Prop :=
  ∀ (a b n r : ℕ), 1 ≤ a → 1 ≤ b →
    (∀ x : ℕ → ℝ,
      indicatorFun (catalanPolytope a b n) x =
        ∑ lam : Nat.Partition n,
          (zLambda lam)⁻¹ * indicatorFun (uniformPolytope a b n lam) x) ∧
    (catalanPoint n ∈ omegaBar r n ∧ ∀ lam, 0 < catalanPoint n lam)

end Audit.A1640s9
