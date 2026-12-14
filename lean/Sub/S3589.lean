import Mathlib
import Audit.A2888

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3589

open Audit.A2888

universe u

abbrev Hunt : Type u := ULift.{u, 0} (Fin 2)

lemma hunt_two_cases (j : Hunt.{u}) : j = ULift.up 0 ∨ j = ULift.up 1 := by
  revert j
  decide

lemma hunt_down_cases (j : Hunt.{u}) : j.down = 0 ∨ j.down = 1 := by
  have hk : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  exact hk j.down

lemma hunt_reach_univ {α : Type*} [Fintype α] [DecidableEq α] (d : α → Finset α) :
    reachSet (Finset.univ : Finset α) d = Finset.univ := by
  ext j
  simp only [Finset.mem_univ, iff_true]
  exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by simp [iterDiff]⟩

lemma hunt_dSet_univ {α : Type*} [Fintype α] [DecidableEq α] (i : α) :
    dSet (Finset.univ : Finset α) (fun _ => Finset.univ) i = {i} := by
  ext j
  rw [mem_dSet, hunt_reach_univ, hunt_reach_univ]
  simp

lemma hunt_topVal_singleton {α : Type*} (i : α) (b : α → ℝ) : topVal {i} b = b i := by
  simp [topVal]

lemma hunt_sdiff0 : (Finset.univ : Finset Hunt.{u}) \ ({ULift.up 0} : Finset Hunt.{u}) = {ULift.up 1} := by
  decide

lemma hunt_sdiff1 : (Finset.univ : Finset Hunt.{u}) \ ({ULift.up 1} : Finset Hunt.{u}) = {ULift.up 0} := by
  decide

lemma hunt_up_ne : (ULift.up (0 : Fin 2) : Hunt.{u}) ≠ ULift.up 1 := by
  decide

lemma hunt_idmData {α : Type*} [Fintype α] [DecidableEq α]
    {b : α → ℝ} {m : α} (hm : ∀ j, b j ≤ b m) :
    IdmData (Finset.univ : Finset α) (fun _ => Finset.univ) b 1 (fun _ => m) 0 := by
  refine ⟨m, ?_, ?_⟩
  · refine ⟨by norm_num, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hunt_reach_univ]
      exact Finset.mem_univ m
    · intro j _
      exact hm j
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [hunt_dSet_univ]
      exact Finset.mem_singleton_self m
    · intro x hx
      rw [hunt_dSet_univ] at hx
      exact ⟨0, by norm_num, Finset.mem_singleton.mp hx⟩
    · intro k1 k2 h1 h2 _
      omega
    · intro k hk
      omega
  · refine ⟨by norm_num, Or.inl rfl, ?_⟩
    intro k hk
    omega

lemma hunt_payRel1 :
    IdmPayRel (Finset.univ : Finset Hunt.{u}) (fun _ => Finset.univ)
      (fun j => if j.down = 0 then (1 : ℝ) else 0) (fun _ => 0) 0 (fun _ => 0) := by
  intro i
  by_cases hi : i = ULift.up 0
  · rw [hi]
    left
    refine ⟨rfl, ?_⟩
    rw [hunt_dSet_univ, hunt_reach_univ, hunt_sdiff0, hunt_topVal_singleton]
    change (0 : ℝ) = (if (1 : Fin 2) = 0 then (1 : ℝ) else 0)
    rw [if_neg (by decide)]
  · right
    right
    refine ⟨?_, rfl⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact fun h => hi h.symm

lemma hunt_payRel2 :
    IdmPayRel (Finset.univ : Finset Hunt.{u}) (fun _ => Finset.univ)
      (Function.update (fun j : Hunt.{u} => if j.down = 0 then (1 : ℝ) else 0) (ULift.up 1) 5)
      (fun _ => ULift.up 1) 0 (fun j => if j.down = 1 then 1 else 0) := by
  intro i
  by_cases hi : i = ULift.up 1
  · rw [hi]
    left
    refine ⟨rfl, ?_⟩
    have hupd : Function.update (fun j : Hunt.{u} => if j.down = 0 then (1 : ℝ) else 0)
        (ULift.up 1) 5 (ULift.up 0) = 1 := by
      change (if (ULift.up 0 : Hunt.{u}) = ULift.up 1 then (5 : ℝ)
        else (if (0 : Fin 2) = 0 then (1 : ℝ) else 0)) = 1
      rw [if_neg hunt_up_ne, if_pos rfl]
    rw [hunt_dSet_univ, hunt_reach_univ, hunt_sdiff1, hunt_topVal_singleton, hupd]
    change (if (1 : Fin 2) = 1 then (1 : ℝ) else 0) = 1
    rw [if_pos rfl]
  · right
    right
    refine ⟨?_, ?_⟩
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      exact fun h => hi h.symm
    · rcases i with ⟨k⟩
      change (if k = 1 then (1 : ℝ) else 0) = 0
      rw [if_neg]
      intro hk
      rw [hk] at hi
      exact hi rfl

theorem solution : ¬ Audit.A2888.claim_4.{u} := by
  intro h
  have hb : ∀ j : Hunt.{u}, 0 ≤ (fun j : Hunt.{u} => if j.down = 0 then (1 : ℝ) else 0) j := by
    intro j
    change 0 ≤ (if j.down = 0 then (1 : ℝ) else 0)
    split <;> norm_num
  have hm1 : ∀ j : Hunt.{u},
      (fun j : Hunt.{u} => if j.down = 0 then (1 : ℝ) else 0) j ≤
        (fun j : Hunt.{u} => if j.down = 0 then (1 : ℝ) else 0) (ULift.up 0) := by
    intro j
    change (if j.down = 0 then (1 : ℝ) else 0) ≤ (if (0 : Fin 2) = 0 then (1 : ℝ) else 0)
    rw [if_pos rfl]
    split <;> norm_num
  have hm2 : ∀ j : Hunt.{u},
      Function.update (fun j : Hunt.{u} => if j.down = 0 then (1 : ℝ) else 0) (ULift.up 1) 5 j ≤
        Function.update (fun j : Hunt.{u} => if j.down = 0 then (1 : ℝ) else 0) (ULift.up 1) 5 (ULift.up 1) := by
    intro j
    rcases hunt_two_cases j with rfl | rfl
    · change (if (ULift.up 0 : Hunt.{u}) = ULift.up 1 then (5 : ℝ)
          else (if (0 : Fin 2) = 0 then (1 : ℝ) else 0)) ≤
        (if (ULift.up 1 : Hunt.{u}) = ULift.up 1 then (5 : ℝ)
          else (if (1 : Fin 2) = 0 then (1 : ℝ) else 0))
      rw [if_neg hunt_up_ne, if_pos rfl, if_pos rfl]
      norm_num
    · exact le_rfl
  have h1 : IdmPayExists (Finset.univ : Finset Hunt.{u}) (fun _ => Finset.univ)
      (fun j => if j.down = 0 then (1 : ℝ) else 0) (fun _ => 0) :=
    ⟨1, fun _ => ULift.up 0, 0, hunt_idmData hm1, hunt_payRel1⟩
  have h2 : IdmPayExists (Finset.univ : Finset Hunt.{u}) (fun _ => Finset.univ)
      (Function.update (fun j : Hunt.{u} => if j.down = 0 then (1 : ℝ) else 0) (ULift.up 1) 5)
      (fun j => if j.down = 1 then 1 else 0) :=
    ⟨1, fun _ => ULift.up 1, 0, hunt_idmData hm2, hunt_payRel2⟩
  have key := h (ι := Hunt.{u}) (init := Finset.univ) (diff := fun _ => Finset.univ)
    (bid := fun j => if j.down = 0 then (1 : ℝ) else 0) hb
    (i := ULift.up 1) (x := 5) (by norm_num) (fun _ => 0)
    (fun j => if j.down = 1 then 1 else 0) h1 h2
  change (if (1 : Fin 2) = 1 then (1 : ℝ) else 0) = (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) at key
  rw [if_pos rfl, if_neg (by decide)] at key
  exact one_ne_zero key

end Sub.S3589
