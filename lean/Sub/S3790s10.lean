import Mathlib
import Audit.A3790
import Audit.A3790s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3790s10

noncomputable def myExP : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then (1 / 4 : ℝ) else (-1 / 4 : ℝ)

noncomputable def myExG : Audit.A3790.GrGraph 2 where
  weight := fun i j => if i = j then (0 : ℝ) else 1
  symmetric := by
    intro u v
    by_cases h : u = v
    · subst h
      rfl
    · have h2 : v ≠ u := by
        intro hv
        apply h
        exact hv.symm
      show (if u = v then (0 : ℝ) else 1) = (if v = u then (0 : ℝ) else 1)
      simp [h, h2]
  zeroLoop := by
    intro u
    show (if u = u then (0 : ℝ) else 1) = 0
    simp
  nonnegative := by
    intro u v
    show 0 ≤ (if u = v then (0 : ℝ) else 1)
    split_ifs <;> norm_num

theorem myW (i j : Fin 2) : myExG.weight i j = if i = j then (0 : ℝ) else 1 := rfl

theorem myConn : Audit.A3790.grGraphConnected myExG := by
  refine ⟨by norm_num, ?_⟩
  intro u v
  by_cases h : u = v
  · subst h
    exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    rw [myW, if_neg h]
    norm_num

theorem myMax : Audit.A3790.grMaxConductance myExG 1 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro u v
    rw [myW]
    split_ifs <;> norm_num
  · use 0, 1
    rw [myW]
    norm_num

theorem myMP : Audit.A3790.grMoorePenrose (Audit.A3790.grLaplacian myExG) myExP := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Audit.A3790.grLaplacian, Matrix.mul_apply, Fin.sum_univ_two, myExP, myW, Matrix.transpose_apply] <;>
    norm_num

theorem myRes (u : Fin 2) : Audit.A3790.grResistance myExP u u = 0 := by
  unfold Audit.A3790.grResistance Audit.A3790.grQuadratic Audit.A3790.grVertexDifference
  simp

theorem solution : Audit.A3790.claim_10 ↔ Audit.A3790s10.claim_1 := by
  have hnot1 : ¬ Audit.A3790s10.claim_1 := by
    intro h
    have h2 : (0 : ℝ) ≥ 2 / ((1 : ℝ) * 1) :=
      h Unit Unit (fun _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) 1 1 True True
        (by norm_num) (by norm_num) trivial trivial () ()
    norm_num at h2
  have hnot10 : ¬ Audit.A3790.claim_10 := by
    intro h
    have hres : 2 / (((2 : ℕ) : ℝ) * 1) ≤ Audit.A3790.grResistance myExP 0 0 :=
      h 2 myExG myExP 1 myConn myMax myMP 0 0
    rw [myRes] at hres
    norm_num at hres
  exact ⟨fun h => absurd h hnot10, fun h => absurd h hnot1⟩

end Sub.S3790s10
