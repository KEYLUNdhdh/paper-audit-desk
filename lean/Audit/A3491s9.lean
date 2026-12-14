import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s9

open Finset

noncomputable def freqSub (K A : Type) [Field K] [Field A] [Algebra K A]
    (B : Set A) : Submodule K (A →ₗ[K] K) where
  carrier := {γ | ∀ x ∈ B, γ x = 0}
  add_mem' := by
    intro γ δ hγ hδ x hx
    simp [hγ x hx, hδ x hx]
  zero_mem' := by
    intro x hx
    simp
  smul_mem' := by
    intro a γ hγ x hx
    simp [hγ x hx]

noncomputable def rankOf (K A : Type) [Field K] [Field A] [Algebra K A]
    (B : Set A) : ℕ :=
  Module.finrank K (freqSub K A B)

noncomputable def IsBohrSpace (K A : Type) [Field K] [Field A] [Algebra K A]
    (B : Set A) : Prop :=
  ∃ Γ : Set (A →ₗ[K] K), B = {x | ∀ γ ∈ Γ, γ x = 0}

noncomputable def claim_1 : Prop :=
  ∀ (K A : Type) [Field K] [Field A] [Algebra K A] [Fintype K] [Fintype A],
    Odd (Fintype.card K) →
    ∀ n : ℕ, Module.finrank K A = n →
    (∃ p : Polynomial K, Irreducible p ∧ p.degree = n ∧
      Nonempty (A ≃ₐ[K] (Polynomial K ⧸ Ideal.span {p}))) →
    ∀ B : Set A, IsBohrSpace K A B →
    ∀ c : A, c ≠ 0 →
    IsBohrSpace K A ((fun x => c * x) '' B) ∧
    rankOf K A ((fun x => c * x) '' B) = rankOf K A B

end Audit.A3491s9
