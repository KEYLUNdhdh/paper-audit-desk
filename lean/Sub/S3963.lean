import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Audit.A2192
import Audit.A2192s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3963

theorem radius_match {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsHermitian) :
    Audit.A2192s9.isSymmetricMatrixRadius M (Audit.A2192.spectralRadius M) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hvec (t : ℝ) :
      (∃ x : Fin n → ℝ, x ≠ 0 ∧ M.mulVec x = t • x) ↔ t ∈ spectrum ℝ M := by
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
    constructor
    · rintro ⟨x, hx, he⟩
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := x)
      exact ⟨Module.End.mem_eigenspace_iff.mpr he, hx⟩
    · intro ht
      obtain ⟨x, hx⟩ := ht.exists_hasEigenvector
      exact ⟨x, hx.2, hx.apply_eq_smul⟩
  have hreal :
      {s : ℝ | ∃ t : ℝ, ∃ x : Fin n → ℝ,
        x ≠ 0 ∧ M.mulVec x = t • x ∧ s = |t|} =
      Set.range (fun i => |hM.eigenvalues i|) := by
    apply Set.ext
    intro s
    constructor
    · rintro ⟨t, x, hx, he, rfl⟩
      have ht := (hvec t).mp ⟨x, hx, he⟩
      rw [hM.spectrum_real_eq_range_eigenvalues] at ht
      obtain ⟨i, rfl⟩ := ht
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨x, hx, he⟩ := (hvec _).mpr (hM.eigenvalues_mem_spectrum_real i)
      exact ⟨hM.eigenvalues i, x, hx, he, rfl⟩
  have hnorm (t : ℝ) : ‖algebraMap ℝ ℂ t‖ = |t| :=
    (Complex.norm_real t).trans (Real.norm_eq_abs t)
  have hcomplex :
      {s : ℝ | ∃ z : ℂ, (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot z ∧ s = ‖z‖} =
      Set.range (fun i => |hM.eigenvalues i|) := by
    apply Set.ext
    intro s
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨t, rfl⟩ := hM.splits_charpoly.mem_range_of_isRoot M.charpoly_monic.ne_zero hz
      have ht : t ∈ spectrum ℝ M :=
        Matrix.mem_spectrum_of_isRoot_charpoly (hz.of_map (algebraMap ℝ ℂ).injective)
      rw [hM.spectrum_real_eq_range_eigenvalues] at ht
      obtain ⟨i, rfl⟩ := ht
      exact ⟨i, (hnorm _).symm⟩
    · rintro ⟨i, rfl⟩
      have ht : M.charpoly.IsRoot (hM.eigenvalues i) :=
        Matrix.mem_spectrum_iff_isRoot_charpoly.mp (hM.eigenvalues_mem_spectrum_real i)
      exact ⟨algebraMap ℝ ℂ (hM.eigenvalues i), ht.map (algebraMap ℝ ℂ), (hnorm _).symm⟩
  unfold Audit.A2192s9.isSymmetricMatrixRadius Audit.A2192.spectralRadius
  rw [hreal, hcomplex]
  exact Finite.isGreatest_ciSup (fun i => |hM.eigenvalues i|)

theorem adj_hermitian {n : ℕ} (G : SimpleGraph (Fin n)) :
    (Audit.A2192.matAdj G).IsHermitian := by
  classical
  exact Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix

theorem alpha_hermitian {n : ℕ} (G : SimpleGraph (Fin n)) (α : ℝ) :
    (Audit.A2192.matAα G α).IsHermitian := by
  have hd : (Audit.A2192.matDeg G).IsHermitian := Matrix.isHermitian_diagonal _
  exact (hd.smul (IsSelfAdjoint.all α)).add
    ((adj_hermitian G).smul (IsSelfAdjoint.all (1 - α)))

theorem solution : Audit.A2192.claim_9 ↔ Audit.A2192s9.claim_1 := by
  classical
  constructor
  · intro h n G d α hn ha hb
    have eq : d = (fun i j => Classical.propDecidable (G.Adj i j)) := Subsingleton.elim _ _
    subst d
    exact ⟨_, _, radius_match hn _ (adj_hermitian G),
      radius_match hn _ (alpha_hermitian G α), h n G α hn ha hb⟩
  · intro h n G α hn ha hb
    obtain ⟨r, s, hr, hs, rest⟩ := h n G α hn ha hb
    have er : r = Audit.A2192.spectralRadius (Audit.A2192.matAdj G) :=
      IsGreatest.unique hr (radius_match hn _ (adj_hermitian G))
    have es : s = Audit.A2192.spectralRadius (Audit.A2192.matAα G α) :=
      IsGreatest.unique hs (radius_match hn _ (alpha_hermitian G α))
    subst r
    subst s
    exact rest

end Sub.S3963
