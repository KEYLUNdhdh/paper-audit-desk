import Mathlib
import Audit.A3731
import Audit.A3731s32

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3731s32

theorem solution : Audit.A3731.claim_32 ↔ Audit.A3731s32.claim_1 := by
  have h1 : ¬ Audit.A3731s32.claim_1 := by
    intro hc
    specialize hc 1 1 3 (fun _ => 1) (fun _ => 0) ∅ {0} {0} (fun _ => {0}) 0 0
    specialize hc (by simp)
    specialize hc (by simp)
    specialize hc (by simp)
    specialize hc (by simp)
    specialize hc (by simp)
    specialize hc (by simp [Audit.A3731s32.l1On])
    have hf := hc.1
    simp [Audit.A3731s32.l1On, Audit.A3731s32.l2On] at hf
    norm_num at hf
  have h32 : ¬ Audit.A3731.claim_32 := by
    intro hc
    set hv : Audit.A3731.srV 4 := WithLp.toLp 2 (fun _ => (3 : ℝ)) with hhv
    have hleast : Audit.A3731.srLeast (LinearMap.id : Audit.A3731.srMat 4 4) (fun _ => 0) := by
      intro S
      refine ⟨?_, ?_⟩
      · refine ⟨le_refl 0, fun T hT x hx => ?_⟩
        simp [Audit.A3731.srRIP]
      · intro d hd
        exact hd.1
    have hstable : Audit.A3731.srStable (fun _ => 0) (({0} : Finset (Fin 4)).card) := by
      norm_num [Audit.A3731.srStable]
    have htrial : Audit.A3731.srTrial (LinearMap.id : Audit.A3731.srMat 4 4) (-hv) hv hv ‖hv‖ := by
      refine ⟨le_refl ‖hv‖, ?_, ?_⟩
      · simp
      · intro z hz
        have hz0 : (0 : ℝ) ≤ ∑ i ∈ Finset.univ, |z i| := Finset.sum_nonneg fun i _ => abs_nonneg (z i)
        simpa [Audit.A3731.srL] using hz0
    have hbest : Audit.A3731.srBest (-hv) (({0} : Finset (Fin 4)).card) {0} := by
      refine ⟨rfl, fun i hi j hj => ?_⟩
      simp [hhv]
    have hsort : Audit.A3731.srSort hv (({0} : Finset (Fin 4))ᶜ) (fun i : Fin 4 => i.val - 1) := by
      refine ⟨?_, by decide, ?_⟩
      · intro a ha b hb hab
        fin_cases a <;> fin_cases b <;> simp_all
      · intro i hi j hj hlt
        fin_cases i <;> fin_cases j <;> simp_all [hhv]
    specialize hc 4 4 2 (LinearMap.id : Audit.A3731.srMat 4 4) (fun _ => 0) (-hv) hv hv ‖hv‖ {0} (fun i : Fin 4 => i.val - 1) hleast hstable htrial hbest (by norm_num) (by simp) hsort
    have hf : Audit.A3731.srSum hv ({0} : Finset (Fin 4)) (fun i : Fin 4 => i.val - 1) 2 ≤ Audit.A3731.srL hv (Audit.A3731.srHead ({0} : Finset (Fin 4)) (fun i : Fin 4 => i.val - 1) 2)ᶜ / Real.sqrt 2 := hc.1
    have hb1 : Audit.A3731.srBlock (({0} : Finset (Fin 4))ᶜ) (fun i : Fin 4 => i.val - 1) 2 1 = {3} := by decide
    have hb2 : Audit.A3731.srBlock (({0} : Finset (Fin 4))ᶜ) (fun i : Fin 4 => i.val - 1) 2 2 = ∅ := by decide
    have hb3 : Audit.A3731.srBlock (({0} : Finset (Fin 4))ᶜ) (fun i : Fin 4 => i.val - 1) 2 3 = ∅ := by decide
    have hb4 : Audit.A3731.srBlock (({0} : Finset (Fin 4))ᶜ) (fun i : Fin 4 => i.val - 1) 2 4 = ∅ := by decide
    have hb0 : Audit.A3731.srBlock (({0} : Finset (Fin 4))ᶜ) (fun i : Fin 4 => i.val - 1) 2 0 = {1, 2} := by decide
    have hhead : Audit.A3731.srHead ({0} : Finset (Fin 4)) (fun i : Fin 4 => i.val - 1) 2 = {0, 1, 2} := by
      ext i
      fin_cases i <;> simp [Audit.A3731.srHead, hb0]
    have hcut3 : ‖Audit.A3731.srCut hv {3}‖ = 3 := by
      have heq : Audit.A3731.srCut hv {3} = EuclideanSpace.single 3 3 := by
        ext i
        fin_cases i <;> simp [Audit.A3731.srCut, hhv]
      rw [heq]
      simp
    have hcut0 : ‖Audit.A3731.srCut hv (∅ : Finset (Fin 4))‖ = 0 := by
      have heq : Audit.A3731.srCut hv (∅ : Finset (Fin 4)) = 0 := by
        ext i
        simp [Audit.A3731.srCut]
      rw [heq]
      simp
    have hsum : Audit.A3731.srSum hv ({0} : Finset (Fin 4)) (fun i : Fin 4 => i.val - 1) 2 = 3 := by
      simp only [Audit.A3731.srSum, Finset.sum_range_succ, Finset.sum_range_zero, add_zero]
      simp [Audit.A3731.srTail, hb1, hb2, hb3, hb4, hcut3, hcut0]
    have hl1 : Audit.A3731.srL hv (Audit.A3731.srHead ({0} : Finset (Fin 4)) (fun i : Fin 4 => i.val - 1) 2)ᶜ = 3 := by
      have hcomp : (({0, 1, 2} : Finset (Fin 4))ᶜ) = {3} := by decide
      rw [hhead, hcomp]
      simp [Audit.A3731.srL, hhv]
    rw [hsum, hl1] at hf
    have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hlt : (3 : ℝ) / Real.sqrt 2 < 3 := div_lt_self (by norm_num) hsqrt
    linarith
  exact iff_of_false h32 h1

end Sub.S3731s32
