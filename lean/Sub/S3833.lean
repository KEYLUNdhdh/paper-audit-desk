import Mathlib
import Audit.A1640

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3833

open Audit.A1640

def tailCap112 (x : Fin 3) : ℕ :=
  (({1, 2} : Finset (Fin 3)).filter (fun y => x ≤ y)).card

def indepDec112 (I : Finset (Fin 3)) : Prop :=
  ∀ x : Fin 3, (I.filter (fun y => x ≤ y)).card ≤ tailCap112 x

def basisDec112 (B : Finset (Fin 3)) : Prop :=
  indepDec112 B ∧ ∀ I : Finset (Fin 3), indepDec112 I → B ⊆ I → I = B

instance : DecidablePred basisDec112 := fun B => by
  unfold basisDec112 indepDec112
  infer_instance

theorem basis112_eq_explicit : ∀ B : Finset (Fin 3),
    isBasis (catalanMatroid 1 1 2) B ↔
      B ∈ ({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} :
        Finset (Finset (Fin 3))) := by
  intro B
  have hdec : ∀ B : Finset (Fin 3),
      basisDec112 B ↔
        B ∈ ({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} :
          Finset (Finset (Fin 3))) := by decide
  exact (Iff.rfl).trans (hdec B)

theorem proj_basis01 : projLast 3 (basisVec ({0, 1} : Finset (Fin 3))) = ![1, 1] := by
  ext i
  fin_cases i <;> simp [projLast, basisVec]

theorem proj_basis02 : projLast 3 (basisVec ({0, 2} : Finset (Fin 3))) = ![1, 0] := by
  ext i
  fin_cases i <;> simp [projLast, basisVec]

theorem proj_basis12 : projLast 3 (basisVec ({1, 2} : Finset (Fin 3))) = ![0, 1] := by
  ext i
  fin_cases i <;> simp [projLast, basisVec]

def projLast3Lin : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun := projLast 3
  map_add' := by intro x y; ext i; simp [projLast]
  map_smul' := by intro c x; ext i; simp [projLast]

theorem projLast_image_basisVecs :
    projLast3Lin '' {x : Fin 3 → ℝ | ∃ B : Finset (Fin 3),
      isBasis (catalanMatroid 1 1 2) B ∧ x = basisVec B}
      = ({![1, 1], ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, ⟨B, hB, rfl⟩, rfl⟩
    have hB' := (basis112_eq_explicit B).mp hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB'
    rcases hB' with rfl | rfl | rfl
    · exact Or.inl proj_basis01
    · exact Or.inr (Or.inl proj_basis02)
    · exact Or.inr (Or.inr proj_basis12)
  · rintro (rfl | rfl | rfl)
    · exact ⟨basisVec ({0, 1} : Finset (Fin 3)),
        ⟨{0, 1}, (basis112_eq_explicit _).mpr (by simp), rfl⟩, proj_basis01⟩
    · exact ⟨basisVec ({0, 2} : Finset (Fin 3)),
        ⟨{0, 2}, (basis112_eq_explicit _).mpr (by simp), rfl⟩, proj_basis02⟩
    · exact ⟨basisVec ({1, 2} : Finset (Fin 3)),
        ⟨{1, 2}, (basis112_eq_explicit _).mpr (by simp), rfl⟩, proj_basis12⟩

theorem projLast_polytope_eq :
    projLast 3 '' matroidPolytope (catalanMatroid 1 1 2)
      = convexHull ℝ ({![1, 1], ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) := by
  have hcoe : (projLast3Lin : (Fin 3 → ℝ) → (Fin 2 → ℝ)) = projLast 3 := rfl
  rw [← hcoe, matroidPolytope, LinearMap.image_convexHull, projLast_image_basisVecs]

open scoped EuclideanGeometry
open scoped RealInnerProductSpace

noncomputable def q11 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
noncomputable def q10 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
noncomputable def q01 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

theorem affineIndependent_qqq : AffineIndependent ℝ ![q11, q10, q01] := by
  rw [affineIndependent_iff_not_collinear_set]
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  rintro ⟨p0, v, hv⟩
  obtain ⟨a, ha⟩ := hv q11 (by simp)
  obtain ⟨b, hb⟩ := hv q10 (by simp)
  obtain ⟨c, hc⟩ := hv q01 (by simp)
  have ha0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) ha
  have hb0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hb
  have hc0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hc
  have ha1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) ha
  have hb1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hb
  simp only [q11, q10, q01, vadd_eq_add, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at ha0 hb0 hc0 ha1 hb1
  have hprod0 : (a - b) * v 0 = 0 := by linear_combination hb0 - ha0
  have hprod1 : (a - b) * v 1 = 1 := by linear_combination hb1 - ha1
  by_cases hab : a - b = 0
  · rw [hab] at hprod1
    norm_num at hprod1
  · have hv0 : v 0 = 0 := by
      rcases mul_eq_zero.mp hprod0 with h | h
      · exact absurd h hab
      · exact h
    rw [hv0] at ha0 hc0
    simp at ha0 hc0
    linarith

theorem dist_q10_q11 : dist q10 q11 = 1 := by
  simp [q10, q11, EuclideanSpace.dist_eq, Fin.sum_univ_two]

theorem dist_q11_q01 : dist q11 q01 = 1 := by
  simp [q11, q01, EuclideanSpace.dist_eq, Fin.sum_univ_two]

theorem angle_q10_q11_q01 : ∠ q10 q11 q01 = Real.pi / 2 := by
  have hinner : inner ℝ (q10 -ᵥ q11) (q01 -ᵥ q11) = 0 := by
    simp [q10, q11, q01, PiLp.inner_apply, Fin.sum_univ_two]
  exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp hinner

noncomputable def tri112 : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![q11, q10, q01], affineIndependent_qqq⟩

theorem tri112_volume : tri112.volume = 1 / 2 := by
  have h := Affine.Triangle.volume_eq_mul_sin (t := tri112) (i₁ := 1) (i₂ := 0) (i₃ := 2)
    (by decide) (by decide) (by decide)
  rw [h]
  simp [tri112, dist_q10_q11, dist_q11_q01, angle_q10_q11_q01]

noncomputable def toLpLin : (Fin 2 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := WithLp.toLp 2
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl

theorem range_tri112 : Set.range tri112.points = {q11, q10, q01} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [tri112]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

theorem preimage_convexHullPi :
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        convexHull ℝ ({![1, 1], ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ))
      = tri112.closedInterior := by
  have h1 : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        convexHull ℝ ({![1, 1], ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ))
      = MeasurableEquiv.toLp 2 (Fin 2 → ℝ) ''
        convexHull ℝ ({![1, 1], ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) := by
    ext x
    constructor
    · intro hx
      exact ⟨(MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm x, hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  rw [h1]
  have hcoe : ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) :
      (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) = toLpLin := rfl
  rw [hcoe, LinearMap.image_convexHull]
  have himg : toLpLin '' ({![1, 1], ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ))
      = {q11, q10, q01} := by
    have happ : ∀ x : Fin 2 → ℝ, toLpLin x = WithLp.toLp 2 x := fun x => rfl
    simp [happ, q11, q10, q01]
  rw [himg, ← range_tri112]
  exact Affine.Simplex.convexHull_eq_closedInterior tri112

theorem volume_convexHullPi_real :
    (MeasureTheory.volume
      (convexHull ℝ ({![1, 1], ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)))).toReal = 1 / 2 := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hfinset : ({![1, 1], ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)).Finite := by simp
  have hmeas : MeasureTheory.NullMeasurableSet
      (convexHull ℝ ({![1, 1], ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)))
      MeasureTheory.volume :=
    (hfinset.isClosed_convexHull (𝕜 := ℝ)).measurableSet.nullMeasurableSet
  have hpre := hmp.measureReal_preimage hmeas
  rw [preimage_convexHullPi] at hpre
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hvol := Affine.Simplex.volume_eq_volume_real_closedInterior (hn := hfin) tri112
  rw [tri112_volume] at hvol
  simpa [MeasureTheory.measureReal_def] using hpre.symm.trans hvol.symm

theorem rhs112 :
    ((eulerianNumber (1 * (1 + 2) - 1) (1 * 2) : ℝ) /
      ((1 * Nat.factorial (2 * 1 - 1) : ℕ) : ℝ)) = 1 := by
  have h : eulerianNumber 2 2 = 1 := by decide
  norm_num [h]

theorem refute_claim_12 : ¬ Audit.A1640.claim_12 := by
  intro h
  have h1 := h 1 1 2 (by norm_num) (by norm_num) (by norm_num)
  simp only [show (1 * (1 + 2) : ℕ) = 3 from rfl] at h1
  rw [projLast_polytope_eq, volume_convexHullPi_real, rhs112] at h1
  norm_num at h1

end Sub.S3833
