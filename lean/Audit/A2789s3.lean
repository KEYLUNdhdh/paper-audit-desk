import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2789s3

noncomputable def castExp {n : ℕ} (u : Fin n → ℕ) : Fin n → ℝ :=
  fun i => (u i : ℝ)

noncomputable def innerR {n : ℕ} (u α : Fin n → ℝ) : ℝ :=
  ∑ i, u i * α i

noncomputable def newton {n : ℕ} (S : Set (Fin n → ℕ)) : Set (Fin n → ℝ) :=
  convexHull ℝ (castExp '' S)

noncomputable def pSeq {n : ℕ} (A : ℕ → Set (Fin n → ℕ)) : Set (Fin n → ℝ) :=
  closure (⋃ m : ℕ, ⋃ _ : 1 ≤ m, (fun u : Fin n → ℝ => ((m : ℝ)⁻¹) • u) '' newton (A m))

noncomputable def valIdealR {n : ℕ} (S : Set (Fin n → ℕ)) (α : Fin n → ℝ) : ℝ :=
  ⨅ u ∈ S, innerR (castExp u) α

noncomputable def valSeqR {n : ℕ} (A : ℕ → Set (Fin n → ℕ)) (α : Fin n → ℝ) : ℝ :=
  ⨅ m : ℕ, ⨅ _ : 1 ≤ m, valIdealR (A m) α / (m : ℝ)

def isMonomial {n : ℕ} (S : Set (Fin n → ℕ)) : Prop :=
  ∀ u ∈ S, ∀ v : Fin n → ℕ, (∀ i, u i ≤ v i) → v ∈ S

def isGraded {n : ℕ} (A : ℕ → Set (Fin n → ℕ)) : Prop :=
  ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → ∀ u ∈ A p, ∀ v ∈ A q, (fun i => u i + v i) ∈ A (p + q)

def claim_1 : Prop :=
  ∀ (n : ℕ) (k : Type) [Field k] [CharZero k] (A : ℕ → Set (Fin n → ℕ)),
    (∀ m : ℕ, 1 ≤ m → isMonomial (A m)) →
    isGraded A →
    (∃ m : ℕ, 1 ≤ m ∧ (A m).Nonempty) →
    (∀ α : Fin n → ℝ, (∀ i, 0 ≤ α i) →
      valSeqR A α = ⨅ u ∈ pSeq A, innerR u α) ∧
    pSeq A = {u : Fin n → ℝ | (∀ i, 0 ≤ u i) ∧ ∀ α : Fin n → ℝ, (∀ i, 0 ≤ α i) →
      innerR u α ≥ valSeqR A α}

end Audit.A2789s3
