import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s43

def sympPair (n : ℕ) (v w : (Fin n ⊕ Fin n) → ZMod 2) : ZMod 2 :=
  (∑ i : Fin n, v (Sum.inl i) * w (Sum.inr i)) +
    ∑ i : Fin n, v (Sum.inr i) * w (Sum.inl i)

def Sp2n (n : ℕ) :
    Subgroup (((Fin n ⊕ Fin n) → ZMod 2) ≃ₗ[ZMod 2] ((Fin n ⊕ Fin n) → ZMod 2)) where
  carrier :=
    { f | ∀ v w : (Fin n ⊕ Fin n) → ZMod 2,
        sympPair n (f v) (f w) = sympPair n v w }
  one_mem' := by
    intro v w
    simp
  mul_mem' := by
    intro f g hf hg v w
    simp only [LinearEquiv.mul_apply]
    rw [hf, hg]
  inv_mem' := by
    intro f hf v w
    have h := hf (f.symm v) (f.symm w)
    simp only [LinearEquiv.apply_symm_apply] at h
    exact h.symm

noncomputable def etaC : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)

theorem etaC_ne_zero : etaC ≠ 0 := by
  unfold etaC
  apply div_ne_zero
  · simp [Complex.ext_iff]
  · simp

noncomputable def etaUnit (n : ℕ) : Matrix.GeneralLinearGroup (Fin (2 ^ n)) ℂ :=
  Units.mk
    (etaC • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    (etaC⁻¹ • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    (by
      simp [Matrix.smul_mul, Matrix.mul_smul, etaC_ne_zero])
    (by
      simp [Matrix.smul_mul, Matrix.mul_smul, etaC_ne_zero])

noncomputable def claim_1 : Prop :=
  ∀ n : ℕ,
    ∃ L E : Subgroup (Matrix.GeneralLinearGroup (Fin (2 ^ n)) ℂ),
      E ≤ L ∧
      etaUnit n ∈ L ∧
      (∀ [inst :
          ((E ⊔ Subgroup.closure {etaUnit n}).subgroupOf L).Normal],
        Nonempty
          ((↥L ⧸ (E ⊔ Subgroup.closure {etaUnit n}).subgroupOf L) ≃* ↥(Sp2n n))) ∧
      Nat.card ↥L = 8 * Nat.card ↥(Sp2n n) * 2 ^ (2 * n) ∧
      Nat.card ↥L =
        2 ^ (n ^ 2 + 2 * n + 3) *
          ∏ j ∈ Finset.Icc 1 n, (4 ^ j - 1 : ℕ)

end Audit.A3807s43
