import Mathlib
import Audit.A2897

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3578

def edgeList : ℕ → List (ℕ × ℕ)
  | 0 => [(0, 1), (0, 3), (0, 4), (0, 5)]
  | 1 => [(1, 2), (1, 0), (1, 4)]
  | 2 => [(2, 3), (2, 0), (2, 1)]
  | 3 => [(3, 4), (3, 1), (3, 2)]
  | 4 => [(4, 0), (4, 2), (4, 3)]
  | _ => []

def Gfun (i : Fin 6) : SimpleGraph (ULift (Fin 6)) where
  Adj a b := (a.down.val, b.down.val) ∈ edgeList i.val ∨ (b.down.val, a.down.val) ∈ edgeList i.val
  symm := ⟨by intro a b h; tauto⟩
  loopless := ⟨by
    intro a
    fin_cases i <;> (cases a with | up m => fin_cases m <;> simp [edgeList])⟩

def xfun : Fin 5 → ULift (Fin 6) := fun i => ULift.up ⟨i.val, by omega⟩

def sfun : Fin 5 → Fin 6 := fun i => ⟨i.val, by omega⟩

def yv : ULift (Fin 6) := ULift.up ⟨5, by omega⟩

theorem hCycle : Audit.A2897.CycleTrans Gfun xfun sfun := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    apply Fin.ext
    have hv := congrArg (fun z : ULift (Fin 6) => z.down.val) h
    simpa [xfun] using hv
  · intro a b h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simpa [sfun] using hv
  · intro i
    fin_cases i <;> (dsimp only [Gfun] <;> decide)

theorem indegC_eq (i : Fin 5) : Audit.A2897.indegC Gfun xfun sfun (xfun i) = 2 := by
  fin_cases i <;>
    (rw [Audit.A2897.indegC]
     simp only [Gfun]
     rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
     decide)

theorem arcCardC_eq : Audit.A2897.arcCardC Gfun xfun sfun = 11 := by
  rw [Audit.A2897.arcCardC]
  simp only [Gfun]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

theorem indegC_yv : Audit.A2897.indegC Gfun xfun sfun yv = 1 := by
  rw [Audit.A2897.indegC]
  simp only [Gfun]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

theorem yv_not_mem : yv ∉ Set.range xfun := by
  rintro ⟨i, hi⟩
  have hv := congrArg (fun z : ULift (Fin 6) => z.down.val) hi
  simp [xfun, yv] at hv
  have hlt := i.isLt
  omega

theorem solution : ¬ Audit.A2897.claim_24 := by
  intro h
  have hc := h 5 (ULift (Fin 6)) (by decide) (by decide) Gfun xfun sfun hCycle (y := yv) yv_not_mem
    (fun i => by
      have hi := indegC_eq i
      rw [hi]
      norm_num)
    (by
      rw [arcCardC_eq, indegC_yv]
      norm_num)
  obtain ⟨hc1, hc2⟩ := hc
  have hfl1 : ⌊(((5 + 1 : ℕ)) : ℝ) / 2 - 1⌋ = 2 := by norm_num
  have hfl2 : ⌊(((5 + 1 : ℕ)) : ℝ) / 2 - 2⌋ = 1 := by norm_num
  rw [hfl1, hfl2, arcCardC_eq] at hc1
  have hc5 : Nat.card {i : Fin 5 // (Audit.A2897.indegC Gfun xfun sfun (xfun i) : ℤ) = 2} ≤ 5 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _
  have hc5' : (Nat.card {i : Fin 5 // (Audit.A2897.indegC Gfun xfun sfun (xfun i) : ℤ) = 2} : ℤ) ≤ 5 := by
    exact_mod_cast hc5
  omega

end Sub.S3578
