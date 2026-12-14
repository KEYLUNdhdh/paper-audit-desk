import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2185s16

universe u

def associatedPrime {R : Type u} [CommRing R] (I P : Ideal R) : Prop :=
  P.IsPrime ∧ ∃ m : R, m ∉ I ∧ P = {r : R | r * m ∈ I}

def associatedPrimeInfinity {R : Type u} [CommRing R] (I : Ideal R) :
    Set (Ideal R) :=
  {P | ∃ k : ℕ, ∀ l : ℕ, k ≤ l → associatedPrime (I ^ l) P}

noncomputable def stabilityIndex {R : Type u} [CommRing R] (I : Ideal R) : ℕ :=
  sInf {k : ℕ | ∀ l : ℕ, k ≤ l → associatedPrimeInfinity (I ^ l) =
    associatedPrimeInfinity (I ^ k)}

noncomputable def primeStabilityIndex {R : Type u} [CommRing R]
    (I : Ideal R) (P : Ideal R) : ℕ :=
  sInf {k : ℕ | associatedPrime (I ^ k) P}

noncomputable def monomialPrime (K : Type u) [Field K] (n : ℕ)
    (A : Finset (Fin n)) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {MvPolynomial.X i | i ∈ A}

noncomputable def veroneseIdeal (K : Type u) [Field K]
    (n d : ℕ) (a : Fin n → ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {m | ∃ u : Fin n →₀ ℕ,
    m = MvPolynomial.monomial u 1 ∧
    u.sum (fun _ e => e) = d ∧
    ∀ i, u i ≤ a i}

noncomputable def ceilingRatio (m q : ℕ) : ℕ :=
  Nat.ceil ((m : ℚ) / (q : ℚ))

def claim_1 : Prop :=
  ∀ (K : Type u) [Field K] (n d : ℕ) (a : Fin n → ℕ) (A : Finset (Fin n)),
    0 < n →
    0 < d →
    1 < d →
    d < Finset.univ.sum a →
    (∀ i, 0 < a i) →
    monomialPrime K n A ∈ associatedPrimeInfinity (veroneseIdeal K n d a) →
    primeStabilityIndex (veroneseIdeal K n d a) (monomialPrime K n A) =
        ceilingRatio (A.card - 1) (Finset.univ.sum a - d) ∧
      stabilityIndex (veroneseIdeal K n d a) =
        ceilingRatio (n - 1) (Finset.univ.sum a - d) ∧
      stabilityIndex (veroneseIdeal K n d a) ≤ n - 1

end Audit.A2185s16
