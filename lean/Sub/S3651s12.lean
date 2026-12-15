import Mathlib
import Audit.A3651
import Audit.A3651s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3651s12

theorem solution : Audit.A3651.claim_12 ↔ Audit.A3651s12.claim_1 := by
  have hsign : ∀ x : ℝ, Audit.A3651.lrSign x = Audit.A3651s12.mySign x := by
    intro x
    simp [Audit.A3651.lrSign, Audit.A3651s12.mySign]
  constructor
  · intro h n m X y beta t Chat hy hXc hXs hLI hbT hbMin hbMax hExists j hj
    have hfit : ∀ (b : Fin m → ℝ) (i : Fin n),
        Audit.A3651.lrFit (fun j i => X i j) b i = Audit.A3651s12.muOf n m X b i := by
      intro b i
      show (∑ k, b k * X i k) = ∑ k, X i k * b k
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hcorr : ∀ j : Fin m,
        Audit.A3651.lrC (fun j i => X i j) y (Audit.A3651.lrFit (fun j i => X i j) beta) j =
          Audit.A3651s12.currCorr n m X y beta j := by
      intro j
      show (∑ i, X i j * (y i - Audit.A3651.lrFit (fun j i => X i j) beta i)) =
        ∑ i, X i j * (y i - Audit.A3651s12.muOf n m X beta i)
      apply Finset.sum_congr rfl
      intro i _
      rw [hfit beta i]
    have hloss : ∀ b : Fin m → ℝ,
        Audit.A3651.lrLoss y (Audit.A3651.lrFit (fun j i => X i j) b) =
          Audit.A3651s12.sse n m X y b := by
      intro b
      simp only [Audit.A3651.lrLoss, Audit.A3651.lrSq, Audit.A3651.lrDot,
        Audit.A3651s12.sse, Pi.sub_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [hfit b i, pow_two]
    have hdesign : Audit.A3651.lrDesign (fun j i => X i j) := by
      refine ⟨?_, ?_⟩
      · intro j
        refine ⟨?_, ?_⟩
        · exact hXc j
        · show (∑ i, X i j * X i j) = 1
          rw [← hXs j]
          apply Finset.sum_congr rfl
          intro i _
          rw [pow_two]
      · intro b hb
        have hz : (∑ j, b j • (fun i => X i j)) = 0 := by
          funext i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          have hi := congrFun hb i
          simp only [Audit.A3651.lrFit, Pi.zero_apply] at hi
          exact hi
        funext k
        have hk := (Fintype.linearIndependent_iff.mp hLI) b hz k
        simpa using hk
    have hlasso : Audit.A3651.lrLasso (fun j i => X i j) y t beta := by
      refine ⟨hbT, ?_⟩
      intro z hz
      rw [hloss beta, hloss z]
      exact hbMin z hz
    have hmax : Audit.A3651.lrMax
        (Audit.A3651.lrC (fun j i => X i j) y (Audit.A3651.lrFit (fun j i => X i j) beta)) Chat := by
      refine ⟨?_, ?_⟩
      · intro j
        rw [hcorr j]
        exact hbMax j
      · obtain ⟨j0, hj0⟩ := hExists
        refine ⟨j0, ?_⟩
        rw [hcorr j0]
        exact hj0
    obtain ⟨h1, h2⟩ := h n m (fun j i => X i j) y beta t Chat hdesign hy hlasso hmax
    constructor
    · have hj1 := h1 j hj
      rw [hcorr j, hsign (beta j)] at hj1
      exact hj1
    · have hj2 := h2 j hj
      rw [hcorr j, hsign (beta j), hsign (Audit.A3651s12.currCorr n m X y beta j)] at hj2
      exact hj2
  · intro h n m X y b t C hdesign hy hlasso hmax
    obtain ⟨hcenthsq, hinj⟩ := hdesign
    have hcent : ∀ j : Fin m, Audit.A3651.lrCentered (X j) := fun j => (hcenthsq j).1
    have hsq : ∀ j : Fin m, Audit.A3651.lrSq (X j) = 1 := fun j => (hcenthsq j).2
    obtain ⟨hbT, hbmin⟩ := hlasso
    obtain ⟨hCle, hCex⟩ := hmax
    have hfit : ∀ (beta : Fin m → ℝ) (i : Fin n),
        Audit.A3651s12.muOf n m (fun i j => X j i) beta i = Audit.A3651.lrFit X beta i := by
      intro beta i
      show (∑ k, X k i * beta k) = ∑ k, beta k * X k i
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hcorr : ∀ j : Fin m,
        Audit.A3651s12.currCorr n m (fun i j => X j i) y b j =
          Audit.A3651.lrC X y (Audit.A3651.lrFit X b) j := by
      intro j
      show (∑ i, X j i * (y i - Audit.A3651s12.muOf n m (fun i j => X j i) b i)) =
        ∑ i, X j i * (y i - Audit.A3651.lrFit X b i)
      apply Finset.sum_congr rfl
      intro i _
      rw [hfit b i]
    have hloss : ∀ beta : Fin m → ℝ,
        Audit.A3651s12.sse n m (fun i j => X j i) y beta =
          Audit.A3651.lrLoss y (Audit.A3651.lrFit X beta) := by
      intro beta
      simp only [Audit.A3651s12.sse, Audit.A3651.lrLoss, Audit.A3651.lrSq,
        Audit.A3651.lrDot, Pi.sub_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [hfit beta i, pow_two]
    have hLI : LinearIndependent ℝ (fun j i => (fun i j => X j i) i j) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have hzero : Audit.A3651.lrFit X g = 0 := by
        funext i
        have hi := congrFun hg i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        show (∑ k, g k * X k i) = 0
        exact hi
      have hg0 := hinj g hzero
      have hg0j := congrFun hg0 j
      simpa using hg0j
    have hcent' : ∀ j : Fin m, ∑ i, (fun i j => X j i) i j = 0 := by
      intro j
      exact hcent j
    have hsq' : ∀ j : Fin m, ∑ i, ((fun i j => X j i) i j) ^ 2 = 1 := by
      intro j
      show (∑ i, (X j i) ^ 2) = 1
      rw [← hsq j]
      simp only [Audit.A3651.lrSq, Audit.A3651.lrDot]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_two]
    have hbmin' : ∀ bb : Fin m → ℝ, Audit.A3651s12.absNorm m bb ≤ t →
        Audit.A3651s12.sse n m (fun i j => X j i) y b ≤
          Audit.A3651s12.sse n m (fun i j => X j i) y bb := by
      intro bb hbb
      have hmin := hbmin bb hbb
      rw [← hloss b, ← hloss bb] at hmin
      exact hmin
    have hmaxle : ∀ j : Fin m, |Audit.A3651s12.currCorr n m (fun i j => X j i) y b j| ≤ C := by
      intro j
      rw [hcorr j]
      exact hCle j
    have hmaxex : ∃ j : Fin m, |Audit.A3651s12.currCorr n m (fun i j => X j i) y b j| = C := by
      obtain ⟨j0, hj0⟩ := hCex
      refine ⟨j0, ?_⟩
      rw [hcorr j0]
      exact hj0
    have hall := h n m (fun i j => X j i) y b t C hy hcent' hsq' hLI hbT hbmin' hmaxle hmaxex
    constructor
    · intro j hj
      rw [← hcorr j, hsign (b j)]
      exact (hall j hj).1
    · intro j hj
      rw [← hcorr j, hsign (b j), hsign (Audit.A3651s12.currCorr n m (fun i j => X j i) y b j)]
      exact (hall j hj).2

end Sub.S3651s12
