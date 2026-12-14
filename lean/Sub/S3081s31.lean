import Mathlib
import Audit.A3081
import Audit.A3081s31

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3081s31

theorem solution : Audit.A3081.claim_31 ↔ Audit.A3081s31.claim_1 := by
  refine iff_of_false ?_ ?_
  · intro h
    let F : Finset (Finset ℕ) := {{1, 2}, {1, 3}, {2, 3}}
    have hunif : Audit.A3081.uniformFam 4 2 F := by
      intro A hA
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl <;> decide
    have hshift : Audit.A3081.shiftedF 4 F := by
      intro i j hj hij hi
      have hi' : i = 2 ∨ i = 3 ∨ i = 4 := by omega
      have hj' : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
        first | omega | decide
    have hmeets : Audit.A3081.meetsFam F := by
      intro A hA B hB
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;> decide
    have hA : ({2, 3} : Finset ℕ) ∈ F := by decide
    have h1 : (1 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
    have hres := (h 4 2 (by omega) (by omega) F hunif hshift hmeets {2, 3} hA h1).2.2 1 (by omega) (by omega)
    have hfalse : |Audit.A3081.printedX {2, 3} 1 - Audit.A3081.printedX {2, 3} (1 + 1)| ≠ 1 := by decide
    exact hfalse hres
  · intro h
    let Fam : Finset (Finset ℕ) := {{1}}
    have hsub : Fam ⊆ Audit.A3081s31.binomFam 2 1 := by
      intro A hA
      simp only [Fam, Finset.mem_singleton] at hA
      subst hA
      decide
    have hshift : Audit.A3081s31.shiftedFam 2 Fam := by
      intro i hi j hj hij
      have hi' : i = 1 ∨ i = 2 := by
        simp only [Audit.A3081s31.intervalNs, Finset.mem_Icc] at hi
        omega
      have hj' : j = 1 ∨ j = 2 := by
        simp only [Audit.A3081s31.intervalNs, Finset.mem_Icc] at hj
        omega
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
        first | omega | decide
    have hinter : Audit.A3081s31.intersectingFam Fam := by
      intro A hA B hB
      simp only [Fam, Finset.mem_singleton] at hA hB
      subst hA
      subst hB
      decide
    have hF2 : ({1} : Finset ℕ) ∈ Fam := by decide
    have hk : (({1} : Finset ℕ) ∩ Audit.A3081s31.intervalNs (2 * 1)).card = 1 := by decide
    have hmax : ∀ m : ℕ, (({1} : Finset ℕ) ∩ Audit.A3081s31.intervalNs (2 * m)).card = m → m ≤ 1 := by
      intro m hm
      have hle : (({1} : Finset ℕ) ∩ Audit.A3081s31.intervalNs (2 * m)).card ≤ ({1} : Finset ℕ).card :=
        Finset.card_le_card Finset.inter_subset_left
      simp only [Finset.card_singleton] at hle
      omega
    have hres := (h 2 1 (by omega) (by omega) Fam {1} 1 hsub hshift hinter hF2 hk hmax).2.2 2
    have hfalse : |Audit.A3081s31.xVal {1} 2 - Audit.A3081s31.xVal {1} (2 + 1)| ≠ 1 := by decide
    exact hfalse hres

end Sub.S3081s31
