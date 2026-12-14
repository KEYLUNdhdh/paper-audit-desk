import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s18

def cycle_adj (p q : ℕ) : Prop :=
  (p = 0 ∧ (q = 1 ∨ q = 2)) ∨
  (p = 1 ∧ (q = 0 ∨ q = 3)) ∨
  (p = 2 ∧ (q = 0 ∨ q = 4)) ∨
  (p = 3 ∧ (q = 1 ∨ q = 4)) ∨
  (p = 4 ∧ (q = 2 ∨ q = 3))

def G_k_adj (k : ℕ) (a b : Fin (5 * k)) : Prop :=
  (a.val / 5 = b.val / 5 ∧ cycle_adj (a.val % 5) (b.val % 5)) ∨
  ((a.val % 5 = 0 ∧ b.val % 5 = 1 ∧ b.val = a.val + 1) ∨
   (b.val % 5 = 0 ∧ a.val % 5 = 1 ∧ a.val = b.val + 1))

def dominatingSet (k : ℕ) (S : Set (Fin (5 * k))) : Prop :=
  ∀ v : Fin (5 * k),
    v ∈ S ∨ ∃ u ∈ S, G_k_adj k v u

noncomputable def dominationNumber (k : ℕ) : ℕ :=
  sInf {n : ℕ |
    ∃ S : Finset (Fin (5 * k)),
      dominatingSet k S ∧ S.card = n}

def claim_1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → dominationNumber k = 2 * k

end Audit.A3461s18
