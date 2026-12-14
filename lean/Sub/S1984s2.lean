import Mathlib
import Audit.A1984
import Audit.A1984s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1984s2

theorem solution : Audit.A1984.claim_2 ↔ Audit.A1984s2.claim_1 := by
  have hclaim2_false : ¬ Audit.A1984.claim_2 := by
    intro hclaim
    have hn := hclaim 9 (by omega)
    unfold Audit.A1984.printedEdgeTotal at hn
    omega

  have hclaim1_false : ¬ Audit.A1984s2.claim_1 := by
    intro hclaim
    rcases hclaim 9 (by omega) with
      ⟨deg, E, hdeg, hloop, hdegcard, hconn, hrest⟩
    rcases hrest with
      ⟨hn1, hn2, hn3, hn4, hm12, hm13, hm14, hm23, hm24,
        hm33, hm34, hm44, hm22, hsombor, hreduced⟩

    have hS4 :
        (Finset.univ.filter (fun v : Fin 9 => deg v = 4)).card = 1 := by
      simpa [Audit.A1984s2.nCount] using hn4

    rcases Finset.card_eq_one.mp hS4 with ⟨a, ha⟩

    have huniq4 : ∀ ⦃b c : Fin 9⦄,
        b ∈ Finset.univ.filter (fun v : Fin 9 => deg v = 4) →
        c ∈ Finset.univ.filter (fun v : Fin 9 => deg v = 4) →
        b = c := by
      intro b c hb hc
      rw [ha] at hb hc
      simp only [Finset.mem_singleton] at hb hc
      exact hb.trans hc.symm

    have hm44' :
        (E.filter (fun e : Fin 9 × Fin 9 =>
          deg e.1 = 4 ∧ deg e.2 = 4)).card = 1 := by
      simpa [Audit.A1984s2.mCount, and_self, or_self] using hm44

    have hpos :
        (E.filter (fun e : Fin 9 × Fin 9 =>
          deg e.1 = 4 ∧ deg e.2 = 4)).card > 0 := by
      omega

    have hne :
        (E.filter (fun e : Fin 9 × Fin 9 =>
          deg e.1 = 4 ∧ deg e.2 = 4)).Nonempty :=
      Finset.card_pos.mp hpos

    rcases hne with ⟨e, he⟩
    have hedeg : deg e.1 = 4 ∧ deg e.2 = 4 :=
      (Finset.mem_filter.mp he).2

    have he1mem :
        e.1 ∈ Finset.univ.filter (fun v : Fin 9 => deg v = 4) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hedeg.1⟩

    have he2mem :
        e.2 ∈ Finset.univ.filter (fun v : Fin 9 => deg v = 4) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hedeg.2⟩

    have hee : e.1 = e.2 := huniq4 he1mem he2mem
    exact hloop e (Finset.mem_filter.mp he).1 hee

  constructor
  · intro hclaim2
    exact (hclaim2_false hclaim2).elim
  · intro hclaim1
    exact (hclaim1_false hclaim1).elim

end Sub.S1984s2
