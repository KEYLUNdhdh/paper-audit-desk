import Mathlib

set_option autoImplicit false

namespace Audit.A2924s16

def leftDegree {L R : Type} [DecidableEq L] (E : Finset (L × R)) (l : L) : Nat :=
  (E.filter (fun e => e.1 = l)).card

def rightDegree {L R : Type} [DecidableEq R] (E : Finset (L × R)) (r : R) : Nat :=
  (E.filter (fun e => e.2 = r)).card

def maxDegree {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) : Nat :=
  (Finset.univ.sup (fun l => leftDegree E l)) ⊔ (Finset.univ.sup (fun r => rightDegree E r))

def claim_1 : Prop :=
  ∀ (L R C : Type) [Fintype L] [Fintype R] [Fintype C]
    [DecidableEq L] [DecidableEq R] [DecidableEq C],
    ∀ (E : Finset (L × R)) (col : L × R → C),
      (∀ c : C, maxDegree E + 1 < (E.filter (fun e => col e = c)).card) →
      ∃ M : Finset (L × R),
        M ⊆ E ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, col e₁ = col e₂ → e₁ = e₂) ∧
        (∀ c : C, ∃ e ∈ M, col e = c)

end Audit.A2924s16
