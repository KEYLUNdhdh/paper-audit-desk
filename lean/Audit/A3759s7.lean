import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s7

def IsHyperedge {F : Type} [Field F] {n k : Nat} (r : Nat) (c : Fin n → Fin k → F) (E : Finset (Fin n)) : Prop :=
  E.Nonempty ∧ E.card ≤ r + 1 ∧ ∃ lam : Fin n → F, (∀ i ∈ E, lam i ≠ 0) ∧ ∑ i ∈ E, lam i • c i = 0

def HasInformationLocality {F : Type} [Field F] {n k : Nat} (r : Nat) (c : Fin n → Fin k → F) : Prop :=
  ∃ I : Finset (Fin n), Submodule.span F (c '' ↑I) = ⊤ ∧
    ∀ i ∈ I, ∃ R : Finset (Fin n), i ∉ R ∧ R.card ≤ r ∧
      ∃ lam : Fin n → F, c i = ∑ j ∈ R, lam j • c j

def HasDistance {F : Type} [Field F] {n k : Nat} (d : Nat) (c : Fin n → Fin k → F) : Prop :=
  ∀ S : Finset (Fin n), Module.finrank F (Submodule.span F (c '' ↑S)) ≤ k - 1 → S.card ≤ n - d

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (q n k d r : Nat), Fintype.card F = q →
    ∀ c : Fin n → Fin k → F, Submodule.span F (Set.range c) = ⊤ →
      HasDistance d c → HasInformationLocality r c →
      r ∣ k → r < k → n = k + k / r + d - 2 →
      (∀ E₁ E₂ : Finset (Fin n), IsHyperedge r c E₁ → IsHyperedge r c E₂ → E₁ ≠ E₂ → Disjoint E₁ E₂) ∧
      (∀ E : Finset (Fin n), IsHyperedge r c E → E.card = r + 1)

end Audit.A3759s7
