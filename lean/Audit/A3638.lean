import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3638

open scoped ComplexConjugate Matrix

/- 论文中的 mixed graph 用其 Hermitian 邻接矩阵 H(D) 表示：Hᴴ = H。 -/
structure MixedGraph (n : ℕ) where
  H : Matrix (Fin n) (Fin n) ℂ
  hermitian : Hᴴ = H

/- 论文中的 converse Dᵀ：把每条弧反向，对应 H(Dᵀ) = H(D)ᵀ。 -/
def converse {n : ℕ} (D : MixedGraph n) : MixedGraph n where
  H := D.H.transpose
  hermitian := by
    ext i j
    have h := congrFun (congrFun D.hermitian j) i
    simpa [Matrix.conjTranspose_apply] using h

/- Proposition 3.1：mixed graph D 与其 converse Dᵀ 有相同的 H-谱（即特征多项式相同）。 -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (D : MixedGraph n), D.H.charpoly = (converse D).H.charpoly

theorem prove_claim_1 : claim_1 := by
  intro n D
  change D.H.charpoly = D.H.transpose.charpoly
  exact (Matrix.charpoly_transpose D.H).symm

end Audit.A3638
