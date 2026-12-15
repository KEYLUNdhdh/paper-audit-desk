import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s6

noncomputable def nthPrime (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime i

def IsScalarLinearMDS (E : Type) [Field E] (n k : ℕ)
    (C : Submodule E (Fin n → E)) : Prop :=
  Module.finrank E C = k ∧
  ∀ (S : Finset (Fin n)), S.card = k →
    ∀ (y : S → E), ∃ c : C, ∀ i : S, c.val i.val = y i

def HasLinearRepair (F E : Type) [Field F] [Field E] [Algebra F E]
    (n : ℕ) (C : Submodule E (Fin n → E)) (i : Fin n)
    (R : Finset (Fin n)) (b : ℕ) : Prop :=
  ∃ (m : Fin n → ℕ),
    (∀ j : Fin n, j ∉ R → m j = 0) ∧
    (∑ j ∈ R, m j) = b ∧
    ∃ (enc : ∀ j : Fin n, (Fin n → E) →ₗ[F] (Fin (m j) → F)),
    ∃ (dec : (∀ j : Fin n, Fin (m j) → F) →ₗ[F] E),
      ∀ c : C, dec (fun j => enc j c.val) = c.val i

def claim_1 : Prop :=
  ∀ (q l n k d : ℕ),
    IsPrimePow q →
    k + 1 ≤ d →
    d ≤ n - 1 →
    ∀ (F E : Type) [Field F] [Field E] [Algebra F E],
    Module.Finite F E →
    Nat.card F = q →
    Module.finrank F E = l →
    ∀ (C : Submodule E (Fin n → E)),
    IsScalarLinearMDS E n k C →
    (∀ (i : Fin n) (R : Finset (Fin n)),
      i ∉ R →
      R.card = d →
      ∃ b : ℕ,
        (b : ℚ) = (d : ℚ) * (l : ℚ) / ((d : ℚ) + 1 - (k : ℚ)) ∧
        HasLinearRepair F E n C i R b) →
    ∏ i ∈ Finset.range (k - 1), nthPrime i ≤ l

end Audit.A3416s6
