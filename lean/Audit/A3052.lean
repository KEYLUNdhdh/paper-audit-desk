import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Rat.Defs

set_option autoImplicit false

namespace Audit.A3052

/-- Multiplicative height of a rational number: max(|num|, den). -/
def ratHeight (q : ℚ) : ℝ :=
  max |(q.num : ℝ)| (q.den : ℝ)

/-- Classical multiplicative height H_class on End(E) in the basis (e_i^* tensor e_j),
matching Definition 6.1: max_{i,j} H(phi_{ij}). -/
noncomputable def classicalHeight {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℚ) : ℝ :=
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n × Fin n => ratHeight (M p.1 p.2))

/-- Height H(phi) = max(1, ||phi||_infty) on End(E_Z), where ||phi||_infty is the operator norm
associated to the Euclidean norm on E_R = V with basis b of E_Z. -/
noncomputable def opHeight {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : Module.Basis (Fin n) ℝ V) (φ : Matrix (Fin n) (Fin n) ℤ) : ℝ :=
  haveI : Module.Finite ℝ V := Module.Finite.of_basis b
  max 1 ‖(Matrix.toLin b b (φ.map (Int.cast : ℤ → ℝ))).toContinuousLinearMap‖

/-- Lemma 5.3: There exists a positive constant C such that for all phi in End(E_Z),
(1 / C) * H_class(phi) <= H(phi) <= C * H_class(phi). -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : Module.Basis (Fin n) ℝ V),
    ∃ C : ℝ, 0 < C ∧
      ∀ φ : Matrix (Fin n) (Fin n) ℤ,
        (1 / C) * classicalHeight hn (φ.map (Int.cast : ℤ → ℚ)) ≤ opHeight b φ ∧
        opHeight b φ ≤ C * classicalHeight hn (φ.map (Int.cast : ℤ → ℚ))

private lemma ratHeight_int (k : ℤ) : ratHeight (k : ℚ) = max |(k : ℝ)| 1 := by
  simp [ratHeight]

private def matToVec {n : ℕ} : (Fin n × Fin n → ℝ) ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun v := Matrix.of (fun i j => v (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun M := fun p => M p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

private lemma classicalHeight_int_eq_max_norm {n : ℕ} (hn : 0 < n)
    (φ : Matrix (Fin n) (Fin n) ℤ) :
    classicalHeight hn (φ.map (Int.cast : ℤ → ℚ)) =
      max 1 ‖(fun p : Fin n × Fin n => (φ p.1 p.2 : ℝ))‖ := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set v : Fin n × Fin n → ℝ := fun p => (φ p.1 p.2 : ℝ)
  have hge1 : 1 ≤ classicalHeight hn (φ.map (Int.cast : ℤ → ℚ)) := by
    unfold classicalHeight
    have hp : (⟨0, hn⟩, ⟨0, hn⟩) ∈ (Finset.univ : Finset (Fin n × Fin n)) := Finset.mem_univ _
    refine le_trans ?_ (Finset.le_sup' (fun p : Fin n × Fin n => ratHeight ((φ.map (Int.cast : ℤ → ℚ)) p.1 p.2)) hp)
    simp [ratHeight_int]
  apply le_antisymm
  · unfold classicalHeight
    apply Finset.sup'_le
    intro p _
    simp only [Matrix.map_apply, ratHeight_int]
    apply max_le
    · refine le_trans ?_ (le_max_right 1 ‖v‖)
      simpa [v, Real.norm_eq_abs] using norm_le_pi_norm v p
    · exact le_max_left 1 ‖v‖
  · apply max_le hge1
    rw [pi_norm_le_iff_of_nonneg (le_trans zero_le_one hge1)]
    intro p
    unfold classicalHeight
    have hp : p ∈ (Finset.univ : Finset (Fin n × Fin n)) := Finset.mem_univ _
    refine le_trans ?_ (Finset.le_sup' (fun q : Fin n × Fin n => ratHeight ((φ.map (Int.cast : ℤ → ℚ)) q.1 q.2)) hp)
    simp [v, ratHeight_int, Real.norm_eq_abs]

theorem prove_claim_1 : claim_1 := by
  intro n hn V _ _ b
  haveI : Module.Finite ℝ V := Module.Finite.of_basis b
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  let e0 : (Fin n × Fin n → ℝ) ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ := matToVec
  let e1 : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (V →ₗ[ℝ] V) := Matrix.toLin b b
  let e2 : (V →ₗ[ℝ] V) ≃ₗ[ℝ] (V →L[ℝ] V) := LinearMap.toContinuousLinearMap
  let e : (Fin n × Fin n → ℝ) ≃ₗ[ℝ] (V →L[ℝ] V) := (e0.trans e1).trans e2
  let ec : (Fin n × Fin n → ℝ) ≃L[ℝ] (V →L[ℝ] V) := e.toContinuousLinearEquiv
  let C : ℝ := max 1 (max ‖(ec : (Fin n × Fin n → ℝ) →L[ℝ] (V →L[ℝ] V))‖
    ‖(ec.symm : (V →L[ℝ] V) →L[ℝ] (Fin n × Fin n → ℝ))‖)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hC_fwd : ‖(ec : (Fin n × Fin n → ℝ) →L[ℝ] (V →L[ℝ] V))‖ ≤ C :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hC_bwd : ‖(ec.symm : (V →L[ℝ] V) →L[ℝ] (Fin n × Fin n → ℝ))‖ ≤ C :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, hCpos, ?_⟩
  intro φ
  set v : Fin n × Fin n → ℝ := fun p => (φ p.1 p.2 : ℝ)
  have hclass : classicalHeight hn (φ.map (Int.cast : ℤ → ℚ)) = max 1 ‖v‖ :=
    classicalHeight_int_eq_max_norm hn φ
  have hop : opHeight b φ = max 1 ‖ec v‖ := rfl
  rw [hclass, hop]
  have hfwd : ‖ec v‖ ≤ C * ‖v‖ := by
    calc ‖ec v‖
        ≤ ‖(ec : (Fin n × Fin n → ℝ) →L[ℝ] (V →L[ℝ] V))‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ v
      _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right hC_fwd (norm_nonneg v)
  have hbwd : ‖v‖ ≤ C * ‖ec v‖ := by
    have hsymm : ec.symm (ec v) = v := ec.symm_apply_apply v
    calc ‖v‖
        = ‖ec.symm (ec v)‖ := by rw [hsymm]
      _ ≤ ‖(ec.symm : (V →L[ℝ] V) →L[ℝ] (Fin n × Fin n → ℝ))‖ * ‖ec v‖ :=
          ContinuousLinearMap.le_opNorm _ (ec v)
      _ ≤ C * ‖ec v‖ := mul_le_mul_of_nonneg_right hC_bwd (norm_nonneg _)
  constructor
  · rw [one_div, inv_mul_le_iff₀ hCpos]
    apply max_le
    · calc (1 : ℝ) ≤ C := hC1
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * max 1 ‖ec v‖ := mul_le_mul_of_nonneg_left (le_max_left 1 ‖ec v‖) hCpos.le
    · exact le_trans hbwd (mul_le_mul_of_nonneg_left (le_max_right 1 ‖ec v‖) hCpos.le)
  · apply max_le
    · calc (1 : ℝ) ≤ C := hC1
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * max 1 ‖v‖ := mul_le_mul_of_nonneg_left (le_max_left 1 ‖v‖) hCpos.le
    · exact le_trans hfwd (mul_le_mul_of_nonneg_left (le_max_right 1 ‖v‖) hCpos.le)

end Audit.A3052
