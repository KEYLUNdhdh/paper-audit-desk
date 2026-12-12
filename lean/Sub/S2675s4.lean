import Mathlib
import Audit.A2675
import Audit.A2675s4

set_option autoImplicit false

namespace Sub.S2675s4

theorem solution : Audit.A2675.claim_4 ↔ Audit.A2675s4.claim_1 := by
  have hnota : ¬ Audit.A2675.claim_4 := Audit.A2675.refute_claim_4
  have hnotb : ¬ Audit.A2675s4.claim_1 := by
    intro hs4
    have d1id : deriv (fun x : ℝ => x) = fun _ : ℝ => (1 : ℝ) := by
      ext x
      exact deriv_id x
    have d1sq : deriv (fun x : ℝ => x ^ (2 : ℕ)) = fun x : ℝ => 2 * x := by
      ext x
      simp
    have d1cube : deriv (fun x : ℝ => x ^ (3 : ℕ)) = fun x : ℝ => 3 * x ^ (2 : ℕ) := by
      ext x
      simp
    have d1four : deriv (fun x : ℝ => x ^ (4 : ℕ)) = fun x : ℝ => 4 * x ^ (3 : ℕ) := by
      ext x
      simp
    have d2id : deriv (deriv (fun x : ℝ => x)) = fun _ : ℝ => (0 : ℝ) := by
      rw [d1id]
      ext x
      simp
    have d2sq : deriv (deriv (fun x : ℝ => x ^ (2 : ℕ))) = fun _ : ℝ => (2 : ℝ) := by
      rw [d1sq]
      ext x
      simp
    have d2cube : deriv (deriv (fun x : ℝ => x ^ (3 : ℕ))) = fun x : ℝ => 6 * x := by
      rw [d1cube]
      ext x
      have h2 : HasDerivAt (fun u : ℝ => 3 * u ^ (2 : ℕ)) (3 * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul 3
      rw [h2.deriv]
      ring
    have d2four : deriv (deriv (fun x : ℝ => x ^ (4 : ℕ))) = fun x : ℝ => 12 * x ^ (2 : ℕ) := by
      rw [d1four]
      ext x
      have h2 : HasDerivAt (fun u : ℝ => 4 * u ^ (3 : ℕ)) (4 * (3 * x ^ (2 : ℕ))) x := by
        simpa using (hasDerivAt_pow 3 x).const_mul 4
      rw [h2.deriv]
      ring
    have d3id : deriv (deriv (deriv (fun x : ℝ => x))) = fun _ : ℝ => (0 : ℝ) := by
      rw [d2id]
      ext x
      simp
    have d3sq : deriv (deriv (deriv (fun x : ℝ => x ^ (2 : ℕ)))) = fun _ : ℝ => (0 : ℝ) := by
      rw [d2sq]
      ext x
      simp
    have d3cube : deriv (deriv (deriv (fun x : ℝ => x ^ (3 : ℕ)))) = fun _ : ℝ => (6 : ℝ) := by
      rw [d2cube]
      ext x
      simp
    have d3four : deriv (deriv (deriv (fun x : ℝ => x ^ (4 : ℕ)))) = fun x : ℝ => 24 * x := by
      rw [d2four]
      ext x
      have h2 : HasDerivAt (fun u : ℝ => 12 * u ^ (2 : ℕ)) (12 * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul 12
      rw [h2.deriv]
      ring
    have d4id : deriv (deriv (deriv (deriv (fun x : ℝ => x)))) = fun _ : ℝ => (0 : ℝ) := by
      rw [d3id]
      ext x
      simp
    have d4sq : deriv (deriv (deriv (deriv (fun x : ℝ => x ^ (2 : ℕ))))) = fun _ : ℝ => (0 : ℝ) := by
      rw [d3sq]
      ext x
      simp
    have d4cube : deriv (deriv (deriv (deriv (fun x : ℝ => x ^ (3 : ℕ))))) = fun _ : ℝ => (0 : ℝ) := by
      rw [d3cube]
      ext x
      simp
    have d4four : deriv (deriv (deriv (deriv (fun x : ℝ => x ^ (4 : ℕ))))) = fun _ : ℝ => (24 : ℝ) := by
      rw [d3four]
      ext x
      simp
    have qid1 : ∀ x : ℝ, Audit.A2675s4.fd1 (fun u : ℝ => u) x = 1 := by
      intro x
      show deriv (fun u : ℝ => u) x = 1
      simp only [d1id]
    have qid2 : ∀ x : ℝ, Audit.A2675s4.fd2 (fun u : ℝ => u) x = 0 := by
      intro x
      show deriv (deriv (fun u : ℝ => u)) x = 0
      simp only [d2id]
    have qid3 : ∀ x : ℝ, Audit.A2675s4.fd3 (fun u : ℝ => u) x = 0 := by
      intro x
      show deriv (deriv (deriv (fun u : ℝ => u))) x = 0
      simp only [d3id]
    have qid4 : ∀ x : ℝ, Audit.A2675s4.fd4 (fun u : ℝ => u) x = 0 := by
      intro x
      show deriv (deriv (deriv (deriv (fun u : ℝ => u)))) x = 0
      simp only [d4id]
    have qsq1 : ∀ x : ℝ, Audit.A2675s4.fd1 (fun u : ℝ => u ^ (2 : ℕ)) x = 2 * x := by
      intro x
      show deriv (fun u : ℝ => u ^ (2 : ℕ)) x = 2 * x
      simp only [d1sq]
    have qsq2 : ∀ x : ℝ, Audit.A2675s4.fd2 (fun u : ℝ => u ^ (2 : ℕ)) x = 2 := by
      intro x
      show deriv (deriv (fun u : ℝ => u ^ (2 : ℕ))) x = 2
      simp only [d2sq]
    have qsq3 : ∀ x : ℝ, Audit.A2675s4.fd3 (fun u : ℝ => u ^ (2 : ℕ)) x = 0 := by
      intro x
      show deriv (deriv (deriv (fun u : ℝ => u ^ (2 : ℕ)))) x = 0
      simp only [d3sq]
    have qsq4 : ∀ x : ℝ, Audit.A2675s4.fd4 (fun u : ℝ => u ^ (2 : ℕ)) x = 0 := by
      intro x
      show deriv (deriv (deriv (deriv (fun u : ℝ => u ^ (2 : ℕ))))) x = 0
      simp only [d4sq]
    have qcube1 : ∀ x : ℝ, Audit.A2675s4.fd1 (fun u : ℝ => u ^ (3 : ℕ)) x = 3 * x ^ (2 : ℕ) := by
      intro x
      show deriv (fun u : ℝ => u ^ (3 : ℕ)) x = 3 * x ^ (2 : ℕ)
      simp only [d1cube]
    have qcube2 : ∀ x : ℝ, Audit.A2675s4.fd2 (fun u : ℝ => u ^ (3 : ℕ)) x = 6 * x := by
      intro x
      show deriv (deriv (fun u : ℝ => u ^ (3 : ℕ))) x = 6 * x
      simp only [d2cube]
    have qcube3 : ∀ x : ℝ, Audit.A2675s4.fd3 (fun u : ℝ => u ^ (3 : ℕ)) x = 6 := by
      intro x
      show deriv (deriv (deriv (fun u : ℝ => u ^ (3 : ℕ)))) x = 6
      simp only [d3cube]
    have qcube4 : ∀ x : ℝ, Audit.A2675s4.fd4 (fun u : ℝ => u ^ (3 : ℕ)) x = 0 := by
      intro x
      show deriv (deriv (deriv (deriv (fun u : ℝ => u ^ (3 : ℕ))))) x = 0
      simp only [d4cube]
    have qfour1 : ∀ x : ℝ, Audit.A2675s4.fd1 (fun u : ℝ => u ^ (4 : ℕ)) x = 4 * x ^ (3 : ℕ) := by
      intro x
      show deriv (fun u : ℝ => u ^ (4 : ℕ)) x = 4 * x ^ (3 : ℕ)
      simp only [d1four]
    have qfour2 : ∀ x : ℝ, Audit.A2675s4.fd2 (fun u : ℝ => u ^ (4 : ℕ)) x = 12 * x ^ (2 : ℕ) := by
      intro x
      show deriv (deriv (fun u : ℝ => u ^ (4 : ℕ))) x = 12 * x ^ (2 : ℕ)
      simp only [d2four]
    have qfour3 : ∀ x : ℝ, Audit.A2675s4.fd3 (fun u : ℝ => u ^ (4 : ℕ)) x = 24 * x := by
      intro x
      show deriv (deriv (deriv (fun u : ℝ => u ^ (4 : ℕ)))) x = 24 * x
      simp only [d3four]
    have qfour4 : ∀ x : ℝ, Audit.A2675s4.fd4 (fun u : ℝ => u ^ (4 : ℕ)) x = 24 := by
      intro x
      show deriv (deriv (deriv (deriv (fun u : ℝ => u ^ (4 : ℕ))))) x = 24
      simp only [d4four]
    have hc1 : ContDiff ℝ 4 (fun x : ℝ => x) := contDiff_id
    have hc2 : ContDiff ℝ 4 (fun x : ℝ => x ^ (2 : ℕ)) := contDiff_id.pow 2
    have hc3 : ContDiff ℝ 4 (fun x : ℝ => x ^ (3 : ℕ)) := contDiff_id.pow 3
    have hc4 : ContDiff ℝ 4 (fun x : ℝ => x ^ (4 : ℕ)) := contDiff_id.pow 4
    have hdet : ∀ t1 t2 t3 t4 : ℝ,
        t1 ∈ Set.Icc (0 : ℝ) 1 →
        t2 ∈ Set.Icc (0 : ℝ) 1 →
        t3 ∈ Set.Icc (0 : ℝ) 1 →
        t4 ∈ Set.Icc (0 : ℝ) 1 →
        Audit.A2675s4.myDet4
          (Audit.A2675s4.fd1 (fun x : ℝ => x) t1)
          (Audit.A2675s4.fd2 (fun x : ℝ => x) t2)
          (Audit.A2675s4.fd3 (fun x : ℝ => x) t3)
          (Audit.A2675s4.fd4 (fun x : ℝ => x) t4)
          (Audit.A2675s4.fd1 (fun x : ℝ => x ^ (2 : ℕ)) t1)
          (Audit.A2675s4.fd2 (fun x : ℝ => x ^ (2 : ℕ)) t2)
          (Audit.A2675s4.fd3 (fun x : ℝ => x ^ (2 : ℕ)) t3)
          (Audit.A2675s4.fd4 (fun x : ℝ => x ^ (2 : ℕ)) t4)
          (Audit.A2675s4.fd1 (fun x : ℝ => x ^ (3 : ℕ)) t1)
          (Audit.A2675s4.fd2 (fun x : ℝ => x ^ (3 : ℕ)) t2)
          (Audit.A2675s4.fd3 (fun x : ℝ => x ^ (3 : ℕ)) t3)
          (Audit.A2675s4.fd4 (fun x : ℝ => x ^ (3 : ℕ)) t4)
          (Audit.A2675s4.fd1 (fun x : ℝ => x ^ (4 : ℕ)) t1)
          (Audit.A2675s4.fd2 (fun x : ℝ => x ^ (4 : ℕ)) t2)
          (Audit.A2675s4.fd3 (fun x : ℝ => x ^ (4 : ℕ)) t3)
          (Audit.A2675s4.fd4 (fun x : ℝ => x ^ (4 : ℕ)) t4) ≠ 0 := by
      intro t1 t2 t3 t4 _ _ _ _
      have heq : Audit.A2675s4.myDet4
          (Audit.A2675s4.fd1 (fun x : ℝ => x) t1)
          (Audit.A2675s4.fd2 (fun x : ℝ => x) t2)
          (Audit.A2675s4.fd3 (fun x : ℝ => x) t3)
          (Audit.A2675s4.fd4 (fun x : ℝ => x) t4)
          (Audit.A2675s4.fd1 (fun x : ℝ => x ^ (2 : ℕ)) t1)
          (Audit.A2675s4.fd2 (fun x : ℝ => x ^ (2 : ℕ)) t2)
          (Audit.A2675s4.fd3 (fun x : ℝ => x ^ (2 : ℕ)) t3)
          (Audit.A2675s4.fd4 (fun x : ℝ => x ^ (2 : ℕ)) t4)
          (Audit.A2675s4.fd1 (fun x : ℝ => x ^ (3 : ℕ)) t1)
          (Audit.A2675s4.fd2 (fun x : ℝ => x ^ (3 : ℕ)) t2)
          (Audit.A2675s4.fd3 (fun x : ℝ => x ^ (3 : ℕ)) t3)
          (Audit.A2675s4.fd4 (fun x : ℝ => x ^ (3 : ℕ)) t4)
          (Audit.A2675s4.fd1 (fun x : ℝ => x ^ (4 : ℕ)) t1)
          (Audit.A2675s4.fd2 (fun x : ℝ => x ^ (4 : ℕ)) t2)
          (Audit.A2675s4.fd3 (fun x : ℝ => x ^ (4 : ℕ)) t3)
          (Audit.A2675s4.fd4 (fun x : ℝ => x ^ (4 : ℕ)) t4) = 288 := by
        simp only [Audit.A2675s4.myDet4, qid1, qid2, qid3, qid4,
          qsq1, qsq2, qsq3, qsq4, qcube1, qcube2, qcube3, qcube4,
          qfour1, qfour2, qfour3, qfour4]
        ring
      rw [heq]
      norm_num
    have hphi : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        (fun x : ℝ => x) t = t ∧ (fun x : ℝ => x ^ (2 : ℕ)) t = t ^ (2 : ℕ) := by
      intro t _
      exact ⟨rfl, rfl⟩
    have hfd3cond : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        (1 : ℝ) < |Audit.A2675s4.fd3 (fun x : ℝ => x ^ (3 : ℕ)) t| := by
      intro t _
      rw [qcube3]
      norm_num
    have hres := hs4 (fun x : ℝ => x) (fun x : ℝ => x ^ (2 : ℕ))
      (fun x : ℝ => x ^ (3 : ℕ)) (fun x : ℝ => x ^ (4 : ℕ)) 1 zero_lt_one
      hc1 hc2 hc3 hc4 hdet hphi hfd3cond
    obtain ⟨_, hsecond, _⟩ := hres
    have h0 := hsecond 0 ⟨le_refl 0, zero_le_one⟩
    rw [qcube2] at h0
    norm_num at h0
  constructor
  · intro h
    exact absurd h hnota
  · intro h
    exact absurd h hnotb

end Sub.S2675s4
