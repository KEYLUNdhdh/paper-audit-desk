import Mathlib
import Audit.A2738

set_option autoImplicit false

namespace Sub.S2738h12

def badC : Fin 3 → Fin 2 := fun v => if v = 1 then 1 else 0

def badL : Set (Σ m : ℕ, SimpleGraph (Fin m)) :=
  {⟨3, Audit.A2738.multipartGraph badC⟩}

theorem solution : ¬ Audit.A2738.claim_12 := by
  classical
  intro hclaim
  unfold Audit.A2738.claim_12 at hclaim
  have hadj01 : (Audit.A2738.multipartGraph badC).Adj 0 1 := by
    show badC 0 ≠ badC 1
    decide
  have hnot1 : ∀ F ∈ badL, ¬ F.2.Colorable 1 := by
    intro F hF hcol
    have hFeq : F = ⟨3, Audit.A2738.multipartGraph badC⟩ := hF
    subst hFeq
    obtain ⟨col⟩ := hcol
    have hne := col.valid hadj01
    exact hne (Subsingleton.elim _ _)
  have hsome : ∃ F ∈ badL, F.2.Colorable (1 + 1) := by
    refine ⟨⟨3, Audit.A2738.multipartGraph badC⟩, rfl,
      ⟨SimpleGraph.Coloring.mk badC ?_⟩⟩
    intro u v huv
    exact huv
  have hfree : ∀ n : ℕ, ∀ F ∈ badL,
      ¬ Nonempty (F.2 ↪g SimpleGraph.completeGraph (Fin n)) := by
    intro n F hF hnon
    have hFeq : F = ⟨3, Audit.A2738.multipartGraph badC⟩ := hF
    subst hFeq
    obtain ⟨φ⟩ := hnon
    have hne02 : φ 0 ≠ φ 2 := φ.injective.ne (by decide)
    have hadjcomp : (SimpleGraph.completeGraph (Fin n)).Adj (φ 0) (φ 2) := hne02
    have hadjbad : (Audit.A2738.multipartGraph badC).Adj 0 2 :=
      φ.map_rel_iff.mp hadjcomp
    have heq : badC 0 = badC 2 := by decide
    exact hadjbad heq
  have hLO := hclaim badL 1 (le_refl 1) hnot1 hsome
  have hbound := hLO.bound (show (0 : ℝ) < 1 / 4 by norm_num)
  rw [Filter.eventually_atTop] at hbound
  obtain ⟨N, hN⟩ := hbound
  set n := max N 3 with hndef
  have hnN : N ≤ n := le_max_left N 3
  have hn3 : 3 ≤ n := le_max_right N 3
  have hn1 : 1 ≤ n := by omega
  have hle := hN n hnN
  have hle2 : (Audit.A2738.exVal badL n : ℝ) ≤ 1 / 4 * (n : ℝ) ^ 2 := by
    simpa using hle
  have hmem : Audit.A2738.ecount (SimpleGraph.completeGraph (Fin n)) ∈
      {k : ℕ | ∃ G : SimpleGraph (Fin n),
        (∀ F ∈ badL, ¬ Nonempty (F.2 ↪g G)) ∧ Audit.A2738.ecount G = k} := by
    exact ⟨SimpleGraph.completeGraph (Fin n), hfree n, rfl⟩
  have hbdd : BddAbove {k : ℕ | ∃ G : SimpleGraph (Fin n),
      (∀ F ∈ badL, ¬ Nonempty (F.2 ↪g G)) ∧ Audit.A2738.ecount G = k} := by
    refine ⟨(Finset.univ : Finset (Sym2 (Fin n))).card, ?_⟩
    intro k hk
    obtain ⟨G, _, hkG⟩ := hk
    rw [← hkG, Audit.A2738.ecount_eq_card]
    exact Finset.card_le_card (Finset.subset_univ _)
  have hge : Audit.A2738.ecount (SimpleGraph.completeGraph (Fin n)) ≤
      Audit.A2738.exVal badL n := by
    unfold Audit.A2738.exVal
    exact le_csSup hbdd hmem
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges
    (SimpleGraph.completeGraph (Fin n))
  have hdeg : ∀ v : Fin n, (SimpleGraph.completeGraph (Fin n)).degree v = n - 1 := by
    intro v
    have hset : (SimpleGraph.completeGraph (Fin n)).neighborFinset v =
        Finset.univ.erase v := by
      ext u
      simp [SimpleGraph.mem_neighborFinset, ne_comm]
    unfold SimpleGraph.degree
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      Fintype.card_fin]
  have hdeg_sum : (∑ v : Fin n, (SimpleGraph.completeGraph (Fin n)).degree v)
      = n * (n - 1) := by
    have h1 : (∑ v : Fin n, (SimpleGraph.completeGraph (Fin n)).degree v)
        = ∑ _v : Fin n, (n - 1) := Finset.sum_congr rfl (fun v _ => hdeg v)
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum2 : 2 * Audit.A2738.ecount (SimpleGraph.completeGraph (Fin n))
      = n * (n - 1) := by
    rw [Audit.A2738.ecount_eq_card, ← hdeg_sum]
    exact hsum.symm
  have hgeR : (n : ℝ) * ((n : ℝ) - 1) / 2 ≤ (Audit.A2738.exVal badL n : ℝ) := by
    have h2 : (2 : ℝ) * (Audit.A2738.ecount (SimpleGraph.completeGraph (Fin n)) : ℝ)
        = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hsum2
    have hsub : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    rw [hsub] at h2
    have hlecast : (Audit.A2738.ecount (SimpleGraph.completeGraph (Fin n)) : ℝ)
        ≤ (Audit.A2738.exVal badL n : ℝ) := by
      exact_mod_cast hge
    linarith
  have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  nlinarith [hgeR, hle2, hn3R, mul_pos (show (0 : ℝ) < n by linarith)
    (show (0 : ℝ) < (n : ℝ) - 2 by linarith)]

end Sub.S2738h12
