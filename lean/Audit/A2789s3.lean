import Mathlib

set_option autoImplicit false

namespace Audit.A2789s3

def innerProd {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ i, u i * v i

def nonnegativeVector {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∀ i, 0 ≤ v i

structure MonomialIdeal (n : ℕ) where
  exponents : Set (Fin n → ℕ)
  downward_closed : ∀ ⦃u v : Fin n → ℕ⦄, v ∈ exponents →
    (∀ i, u i ≤ v i) → u ∈ exponents
  addition_closed : ∀ ⦃u v : Fin n → ℕ⦄, u ∈ exponents → v ∈ exponents →
    u + v ∈ exponents

structure MonomialSequence (n : ℕ) where
  ideal : ℕ → MonomialIdeal n
  graded : ∀ (p q : ℕ), p > 0 → q > 0 →
    ∀ ⦃u v : Fin n → ℕ⦄, u ∈ (ideal p).exponents →
      v ∈ (ideal q).exponents → u + v ∈ (ideal (p + q)).exponents
  nonzero : ∃ m : ℕ, (ideal m).exponents.Nonempty
  zero_ideal : (ideal 0).exponents = Set.univ

def convexHull {n : ℕ} (s : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | ∀ t : Set (Fin n → ℝ), s ⊆ t → Convex ℝ t → x ∈ t}

def scaledExponents {n : ℕ} (ideal : MonomialIdeal n) (m : ℕ) :
    Set (Fin n → ℝ) :=
  {u | ∃ v ∈ ideal.exponents,
    u = fun i => (v i : ℝ) / (m : ℝ)}

def newtonPolyhedron {n : ℕ} (sequence : MonomialSequence n) :
    Set (Fin n → ℝ) :=
  closure (⋃ m : ℕ, convexHull (scaledExponents (sequence.ideal (m + 1)) (m + 1)))

noncomputable def sequenceValue {n : ℕ} (sequence : MonomialSequence n)
    (alpha : Fin n → ℝ) : ℝ :=
  sInf (Set.range fun u : Fin n → ℝ => innerProd u alpha)

def claim_1 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (n : ℕ),
    ∀ (sequence : MonomialSequence n) (alpha : Fin n → ℝ),
      nonnegativeVector alpha →
        sequenceValue sequence alpha =
          sInf (Set.range fun u : Fin n → ℝ => innerProd u alpha) ∧
        newtonPolyhedron sequence =
          {u : Fin n → ℝ |
            nonnegativeVector u ∧
            ∀ beta : Fin n → ℝ, nonnegativeVector beta →
              innerProd u beta ≥ sequenceValue sequence beta}

end Audit.A2789s3
