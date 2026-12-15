import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s5

noncomputable def matchingNumber (n : ℕ) (F : Finset (Finset (Fin n))) : ℕ :=
  sSup {t : ℕ | ∃ M : Finset (Finset (Fin n)), M ⊆ F ∧ (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧ M.card = t}
def precedes {n : ℕ} (A B : Finset (Fin n)) : Prop :=
  A ≠ B ∧ ∀ x : Fin n, (B.filter (fun y => y ≤ x)).card ≤ (A.filter (fun y => y ≤ x)).card
def isInitial {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A B : Finset (Fin n), B ∈ F → precedes A B → A ∈ F
def famEmpty {n : ℕ} (s : ℕ) (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  F.filter (fun A => ∀ x ∈ A, s + 1 ≤ x.val)
def immediateShadow {n k : ℕ} (G : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  G.biUnion (fun A => A.powersetCard (k - 1))
noncomputable def claim_1 : Prop :=
  ∀ n k s : ℕ, 0 < n ∧ 0 < k ∧ 0 < s ∧ n ≥ k * (s + 1) → ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → isInitial F → matchingNumber n F ≤ s → (famEmpty s F).card ≤ s * (immediateShadow (k := k) (famEmpty s F)).card

end Audit.A3526s5
