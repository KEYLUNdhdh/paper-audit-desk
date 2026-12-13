import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false

namespace Audit.A3264

/-- Printed entry-max norm |phi|_infty = max_{i,j} |phi_{ij}| on End(E_Z),
which the paper identifies with H_class(phi) immediately before Lemma 5.3:
for phi in End E_Z, H_class(phi) = |phi|_infty. -/
noncomputable def printedClassicalHeight {n : ℕ} (hn : 0 < n) (φ : Matrix (Fin n) (Fin n) ℤ) : ℝ :=
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n × Fin n => |(φ p.1 p.2 : ℝ)|)

/-- Height H(phi) = max(1, ||phi||_infty) on End(E_Z), where ||phi||_infty is the operator norm
associated to the Euclidean norm on E_R = V with basis b of E_Z (Definition 5.1). -/
noncomputable def opHeight {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : Module.Basis (Fin n) ℝ V) (φ : Matrix (Fin n) (Fin n) ℤ) : ℝ :=
  haveI : Module.Finite ℝ V := Module.Finite.of_basis b
  max 1 ‖(Matrix.toLin b b (φ.map (Int.cast : ℤ → ℝ))).toContinuousLinearMap‖

/-- Lemma 5.3 (as printed): There exists a positive number C such that for all phi in End(E_Z),
(1 / C) * H_class(phi) <= H(phi) <= C * H_class(phi), where the paper states H_class(phi) = |phi|_infty. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : Module.Basis (Fin n) ℝ V),
    ∃ C : ℝ, 0 < C ∧
      ∀ φ : Matrix (Fin n) (Fin n) ℤ,
        (1 / C) * printedClassicalHeight hn φ ≤ opHeight b φ ∧
        opHeight b φ ≤ C * printedClassicalHeight hn φ

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  obtain ⟨C, _, hC⟩ := h 1 Nat.zero_lt_one ℝ (Module.Basis.singleton (Fin 1) ℝ)
  have h0 := (hC 0).2
  have hclass0 : printedClassicalHeight Nat.zero_lt_one (0 : Matrix (Fin 1) (Fin 1) ℤ) = 0 := by
    unfold printedClassicalHeight
    apply le_antisymm
    · apply Finset.sup'_le
      intro p _
      simp
    · exact le_trans (by simp)
        (Finset.le_sup' (fun p : Fin 1 × Fin 1 => |(((0 : Matrix (Fin 1) (Fin 1) ℤ) p.1 p.2) : ℝ)|)
          (Finset.mem_univ ((0 : Fin 1), (0 : Fin 1))))
  have hop0 : (1 : ℝ) ≤ opHeight (Module.Basis.singleton (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℤ) :=
    le_max_left 1 _
  rw [hclass0, mul_zero] at h0
  linarith

end Audit.A3264
