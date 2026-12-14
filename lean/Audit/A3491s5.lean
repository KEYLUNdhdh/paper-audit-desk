import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s5

def sumFinset2 (H : Type) [AddCommGroup H] [DecidableEq H] (S : Finset H) : H :=
  ∑ γ ∈ S, γ
def dissociated2 (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H] (Γ Δ : Finset H) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ lam : H,
    (Finset.univ.filter (fun p : Finset H × Finset H =>
      p.1 ⊆ Δ ∧ p.2 ⊆ Δ ∧ Disjoint p.1 p.2 ∧ (p.1 ∪ p.2).card = k ∧
      ∃ g ∈ Γ, sumFinset2 H p.1 - sumFinset2 H p.2 = g + lam)).card ≤ 2 ^ k
def hasDim2 (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H] (Γ S : Finset H) (r : ℕ) : Prop :=
  (∀ D : Finset H, D ⊆ S → dissociated2 H Γ D → D.card ≤ r) ∧
  ∃ D : Finset H, D ⊆ S ∧ dissociated2 H Γ D ∧ D.card = r
def coveredBy2 (H : Type) [AddCommGroup H] [DecidableEq H] (S Γ Λ : Finset H) : Prop :=
  ∀ s ∈ S, ∃ g1 ∈ Γ, ∃ g2 ∈ Γ, ∃ e : H → ℤ,
    (∀ l ∈ Λ, e l = -1 ∨ e l = 0 ∨ e l = 1) ∧
    s = g1 - g2 + ∑ l ∈ Λ, (e l) • l
def isCovered2 (H : Type) [AddCommGroup H] [DecidableEq H] (S Γ : Finset H) (d : ℕ) : Prop :=
  ∃ Λ : Finset H, Λ.card ≤ d ∧ coveredBy2 H S Γ Λ
def claim_1 : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H] (Γ Δ : Finset H) (r : ℕ),
    (∀ γ ∈ Γ, -γ ∈ Γ) → hasDim2 H Γ Δ r →
    ∃ Λ0 Λ1 : Finset H,
      Λ0 ∪ Λ1 = Finset.univ ∧ Disjoint Λ0 Λ1 ∧ isCovered2 H Λ0 Γ (2 * r) ∧
      ∀ γ ∈ Λ1, hasDim2 H Γ (insert γ Δ) (r + 1)

end Audit.A3491s5
