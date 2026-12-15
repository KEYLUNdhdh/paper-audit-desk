import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1640s2

def zLambda {n : ℕ} (lam : Nat.Partition n) : ℚ :=
  ∏ i ∈ Finset.Icc 1 n, ((i : ℚ) ^ (Multiset.count i lam.1) *
    (Nat.factorial (Multiset.count i lam.1) : ℚ))

def Uval {n : ℕ} (g : ℕ → ℚ) (lam : Nat.Partition n) : ℚ :=
  (lam.1.map g).prod

def IsValuativeInvariant {Mat X : Type*} (P : Mat → Set X) (f : Mat → ℚ) : Prop :=
  ∀ (k : ℕ) (ai : Fin k → ℤ) (Mi : Fin k → Mat),
    (∀ x : X, ∑ i, (ai i) * (P (Mi i)).indicator (fun _ => (1 : ℤ)) x = 0) →
    ∑ i, (ai i : ℚ) * f (Mi i) = 0

def claim_1 : Prop :=
  ∀ (n a b : ℕ), 1 ≤ a → 1 ≤ b →
    ∀ (Mat X : Type*) (P : Mat → Set X) (f : Mat → ℚ),
      IsValuativeInvariant P f →
      ∀ (Cmat Umat : ℕ → ℕ → ℕ → Mat),
        f (Cmat a b n) =
          ∑ lam : Nat.Partition n, (zLambda lam)⁻¹ * Uval (fun m => f (Umat a b m)) lam

end Audit.A1640s2
