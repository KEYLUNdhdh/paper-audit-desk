import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s8

def IsLinearCode {α : Type} [Field α] [Fintype α] (n k d : ℕ)
    (C : Fin n → Fin k → α) : Prop :=
  Submodule.span α (Set.range C) = ⊤ ∧
    ∀ S : Finset (Fin n),
      ((Module.rank α (Submodule.span α (C '' (S : Set (Fin n))))).toNat : ℤ) ≤ (k : ℤ) - 1 →
        (S.card : ℤ) ≤ (n : ℤ) - (d : ℤ)

def HasLocality {α : Type} [Field α] {n k : ℕ} (C : Fin n → Fin k → α) (r : ℕ) : Prop :=
  ∀ i : Fin n, ∃ R : Finset (Fin n), R.card ≤ r ∧ i ∉ R ∧
    ∃ lam : Fin n → α, C i = ∑ j ∈ R, lam j • C j

def claim_1 : Prop :=
  ∀ (α : Type) [Field α] [Fintype α] (n k d r : ℕ),
    2 < d → d < r + 3 → r ∣ k → n = k + k / r + d - 2 →
      ¬ ∃ C : Fin n → Fin k → α, IsLinearCode n k d C ∧ HasLocality C r

end Audit.A3759s8
