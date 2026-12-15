import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3277s5

noncomputable def iterSet {α : Type*} (n : ℕ) (X : Set α)
    (f : Fin (n + 1) → α → α) : Set (Fin (n + 1) → α) :=
  { p : Fin (n + 1) → α |
      (∀ j : Fin (n + 1), p j ∈ X) ∧
      (∀ i : Fin n,
        f (Fin.succ i) (p i.castSucc) = f (Fin.succ i) (p (Fin.succ i))) ∧
      (if h : 0 < n then
        f 0 (p 0) = f 0 (p ⟨1, Nat.succ_lt_succ h⟩)
      else True) }

noncomputable def iterCount {α : Type*} (n : ℕ) (X : Set α)
    (f : Fin (n + 1) → α → α) : ℕ :=
  Set.ncard (iterSet n X f)

noncomputable def claim_1 : Prop :=
  ∀ {α : Type*} (n : ℕ) (X : Set α) (A : Fin n → Set α)
    (f : Fin (n + 1) → α → α) (M : ℕ),
    Set.Finite X →
    (∀ i : Fin n, Set.Finite (A i)) →
    (∀ i : Fin n, ∀ x ∈ X, f (Fin.succ i) x ∈ A i) →
    0 < M →
    ((iterCount n X f : ℕ) : ℝ) ^ M ≤
      (2 : ℝ) ^ (-(n : ℤ)) *
        (((((Set.ncard X : ℕ) : ℝ) ^ (n + 1)) /
            ∏ i : Fin n, ((Set.ncard (A i) : ℕ) : ℝ)) ^ M)

end Audit.A3277s5
