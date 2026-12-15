import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3913s3

def flipSet (n : ℕ) (w : Fin n → Bool) (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ S then !w i else w i

def sensitivityAt (n : ℕ) (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => f w ≠ f (flipSet n w {i})).card

def blockSensitivityAt (n : ℕ) (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) : ℕ :=
  ((Finset.powerset (Finset.powerset (Finset.univ : Finset (Fin n)))).filter (fun blocks : Finset (Finset (Fin n)) =>
    (∀ B ∈ blocks, B.Nonempty) ∧
    (∀ B₁ ∈ blocks, ∀ B₂ ∈ blocks, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
    (∀ B ∈ blocks, f w ≠ f (flipSet n w B))
  )).sup (fun blocks => blocks.card)

def sensitivity (n : ℕ) (f : (Fin n → Bool) → Bool) : ℕ :=
  (Finset.univ : Finset (Fin n → Bool)).sup (fun w => sensitivityAt n f w)

def blockSensitivity (n : ℕ) (f : (Fin n → Bool) → Bool) : ℕ :=
  (Finset.univ : Finset (Fin n → Bool)).sup (fun w => blockSensitivityAt n f w)

def claim_1 : Prop :=
  ∀ n : ℕ, (∃ m : ℕ, n = m^2 ∧ Even m) →
    ∃ f : (Fin n → Bool) → Bool,
      2 * blockSensitivity n f = sensitivity n f ^ 2 ∧
      sensitivity n f ^ 2 = n

end Audit.A3913s3
