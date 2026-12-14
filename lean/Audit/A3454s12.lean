import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s12

noncomputable def hammingWeight {F : Type} [Field F] {n : Nat} (c : Fin n → F) : Nat :=
  @Finset.card _ (@Finset.filter (Fin n) (fun i => c i ≠ 0)
    (fun i => Classical.propDecidable (c i ≠ 0)) Finset.univ)

def euclideanDual {F : Type} [Field F] {n : Nat}
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {b | ∀ c ∈ C, ∑ i, b i * c i = 0}
  zero_mem' := by
    intro c hc
    simp
  add_mem' := by
    intro x y hx hy c hc
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hx c hc, hy c hc, add_zero]
  smul_mem' := by
    intro a x hx c hc
    simp only [Pi.smul_apply, smul_eq_mul]
    have h : (∑ i, a * x i * c i) = a * ∑ i, x i * c i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h, hx c hc, mul_zero]

def claim_1 : Prop :=
  ∀ (p m : Nat), Nat.Prime p → 0 < m →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = p ^ m →
      ∀ k : Nat, 0 < k → k ∣ p ^ m - 1 → k < p ^ m - 1 →
        ∃ C : Submodule F (Fin (2 * k + 1) → F),
          Module.finrank F C = k ∧
          C ⊓ euclideanDual C = ⊥ ∧
          ∀ c ∈ C, c ≠ 0 → 2 * k + 1 + 1 - k ≤ hammingWeight c

end Audit.A3454s12
