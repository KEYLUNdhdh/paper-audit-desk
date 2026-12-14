import Mathlib
import Audit.A3622
import Audit.A3622s57

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3622s57

theorem solution : Audit.A3622.claim_57 ↔ Audit.A3622s57.claim_1 := by
  have hnA : ¬ Audit.A3622.claim_57 := by
    intro h
    have hK : ((SimpleGraph.turanGraph 3 2).cliqueFinset 2).card = 2 := by
      decide
    have hsum : Audit.A3622.clSum (SimpleGraph.turanGraph 3 2) 2 0 = 2 := by
      simp [Audit.A3622.clSum, Audit.A3622.kc, hK]
      norm_num
    have hchar :
        ((SimpleGraph.turanGraph 3 2).adjMatrix ℝ).charpoly.eval 0 = 0 := by
      norm_num [SimpleGraph.turanGraph, SimpleGraph.adjMatrix, Matrix.charpoly,
        Matrix.det_fin_three, Matrix.det_fin_two]
    have heq := h (n := 3) (r := 2) (by norm_num) (by norm_num) (x := 0)
    have hzero : (0 : ℝ) ^ 2 =
        Audit.A3622.clSum (SimpleGraph.turanGraph 3 2) 2 0 :=
      heq.mp hchar
    rw [hsum] at hzero
    norm_num at hzero
  have hnB : ¬ Audit.A3622s57.claim_1 := by
    intro h
    let K : ℕ → ℕ → ℕ → ℕ := fun _ _ _ => 0
    have hx : (0 : ℝ) ^ 1 =
        ∑ s ∈ Finset.Icc (2 : ℕ) 1,
          ((s : ℝ) - 1) * (K 1 0 s : ℝ) * (0 : ℝ) ^ (1 - s) := by
      simp [K]
    have hall : ∀ y : ℝ,
        y ^ 1 = ∑ s ∈ Finset.Icc (2 : ℕ) 1,
          ((s : ℝ) - 1) * (K 1 0 s : ℝ) * y ^ (1 - s) → y ≤ 0 := by
      intro y hy
      have hy' : y = 0 := by
        simpa [K] using hy
      linarith
    have hcon := h 0 1 K 0 1 (-1) hx hall (by norm_num)
    have heq : (0 : ℝ) = 1 := hcon.2.1
    norm_num at heq
  constructor
  · intro h
    exact (hnA h).elim
  · intro h
    exact (hnB h).elim

end Sub.S3622s57
