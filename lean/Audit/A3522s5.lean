import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s5

def inn {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ i, x i * y i
def Equi {N d : ℕ} (v : Fin N → Fin d → ℝ) (a : ℝ) : Prop :=
  (∀ i, inn (v i) (v i) = 1) ∧
  (∀ i j, i ≠ j → inn (v i) (v j) = a ∨ inn (v i) (v j) = -a)
noncomputable def Jmat (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (fun _ _ => 1)
def claim_1 : Prop :=
  ∀ (a : ℝ) (d N : ℕ), 0 < a → a < 1 →
    ((∃ v : Fin N → Fin d → ℝ, Equi v a) ↔
      ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
        (((1 - a) / (2 * a)) • (1 : Matrix (Fin N) (Fin N) ℝ) -
          G.adjMatrix ℝ + (1 / 2 : ℝ) • Jmat N).PosSemidef ∧
        (((1 - a) / (2 * a)) • (1 : Matrix (Fin N) (Fin N) ℝ) -
          G.adjMatrix ℝ + (1 / 2 : ℝ) • Jmat N).rank ≤ d)

end Audit.A3522s5
