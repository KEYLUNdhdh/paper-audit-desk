import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s9

noncomputable def isPolycyclicGrp (α : Type*) [Group α] : Prop :=
  ∃ (l : ℕ) (H : ℕ → Subgroup α),
    H 0 = ⊥ ∧ H l = ⊤ ∧ (∀ i : ℕ, H i ≤ H (i + 1)) ∧
    ∀ i : ℕ, i < l → ∃ x : α, x ∈ H (i + 1) ∧
      ∀ y : α, y ∈ H (i + 1) → ∃ (k : ℤ) (h : α), h ∈ H i ∧ y = (x ^ k) * h
noncomputable def claim_1 : Prop :=
  ∀ {G : Type*} [Group G] (I J : ℕ),
    (∃ (Gp : Subgroup G), Gp.index ≤ I ∧
      ∃ (Hp : Subgroup Gp), Hp.Normal ∧ isPolycyclicGrp Hp ∧ Hp.index ≤ J) →
    ∃ (N : Subgroup G), N.Normal ∧ isPolycyclicGrp N ∧
      N.index ≤ Nat.factorial (I * J)

end Audit.A2948s9
