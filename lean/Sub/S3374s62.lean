import Mathlib
import Audit.A3374
import Audit.A3374s62

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3374s62

theorem solution : Audit.A3374.claim_62 ↔ Audit.A3374s62.claim_1 := by
  have h1 : ¬Audit.A3374s62.claim_1 := by
    intro hh
    have hD := hh ⟨PUnit, True, True, True, False, True⟩
    exact hD.2.1
  have h2 : ¬Audit.A3374.claim_62 := by
    intro hh
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => if i = j then 0 else 1
    let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i e => if i.val = e.val then 1 else if (e.val + 1) % 3 = i.val then -1 else 0
    have hA : ∀ i j, A i j = if i = j then (0 : ℝ) else 1 := fun i j => rfl
    have hH : ∀ i e, H i e = if i.val = e.val then (1 : ℝ) else if (e.val + 1) % 3 = i.val then -1 else 0 := fun i e => rfl
    have hgraph : Audit.A3374.sgGraph A := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp [hA]
      · intro i j
        by_cases hij : i = j
        · subst hij
          rfl
        · simp [hA, hij, Ne.symm hij]
      · intro i j
        by_cases hij : i = j <;> simp [hA, hij, Audit.A3374.sgEntry, Audit.A3374.sgSign]
    have hpos : Audit.A3374.sgPositive A := by
      refine ⟨hgraph, ?_⟩
      intro i j
      by_cases hij : i = j <;> simp [hA, hij]
    have hinc : Audit.A3374.sgInc A H := by
      refine ⟨hgraph, ?_, ?_, ?_⟩
      · intro i e
        fin_cases i <;> fin_cases e <;> simp [hH, Audit.A3374.sgEntry, Audit.A3374.sgSign]
      · intro e
        fin_cases e <;> simp [hH, Fin.sum_univ_three] <;> norm_num
      · intro i j hij
        constructor
        · fin_cases i <;> fin_cases j <;> simp_all [hA, hH, Fin.sum_univ_three] <;> norm_num
        · intro e
          fin_cases i <;> fin_cases j <;> fin_cases e <;> simp_all [hA, hH] <;> norm_num
    have hline : Audit.A3374.sgLine H = Audit.A3374.sgUL H := by
      ext e f
      fin_cases e <;> fin_cases f <;> simp [Audit.A3374.sgLine, Audit.A3374.sgUL, hH, Fin.sum_univ_three] <;> norm_num
    obtain ⟨hbip, hdeg⟩ := hh (Fin 3) (Fin 3) A H hpos hinc hline
    let v : ℕ → Fin 3 := fun k => if k % 3 = 0 then 0 else if k % 3 = 1 then 1 else 2
    have hv : ∀ k, v k = if k % 3 = 0 then (0 : Fin 3) else if k % 3 = 1 then (1 : Fin 3) else 2 := fun k => rfl
    have hcycle : Audit.A3374.sgCycle A 3 v := by
      refine ⟨le_refl 3, ?_, ?_, ?_⟩
      · simp [hv]
      · intro a ha b hb hab
        have ha3 : a < 3 := ha
        have hb3 : b < 3 := hb
        interval_cases a <;> interval_cases b <;> simp [hv] at hab ⊢
      · intro i hi
        have hi3 : i < 3 := hi
        interval_cases i <;> simp [hv, hA]
    have heven := hbip 3 v hcycle
    obtain ⟨r, hr⟩ := heven
    omega
  exact iff_of_false h2 h1

end Sub.S3374s62
