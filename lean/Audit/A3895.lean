import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3895

open scoped BigOperators Matrix Matrix.Norms ENNReal

/-- 论文记号 adj(W)：非零元置一，零元置零。 -/
noncomputable def ntearsAdj {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => if W i j = 0 then 0 else 1

/-- 论文记号 Hadamard 积 W circ W：逐元素平方。 -/
noncomputable def ntearsHad {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => W i j * W i j

/-- 论文中无环的等价刻画：对每个正长度 k，邻接矩阵的 k 次幂对角元全为零。
    论文在 Proposition 2 的证明中明确采用该刻画：has no cycles iff (B^k)_{ii}=0 for all k>=1。 -/
noncomputable def ntearsDAG {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ i, (B ^ k) i i = 0

/-- 论文记号 bin：二值矩阵。 -/
noncomputable def ntearsBinary {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ i j, B i j = 0 ∨ B i j = 1

/-- Theorem (thm:ideal) 的刻画部分：W 是 DAG 当且仅当 tr(e^{W circ W}) - d = 0。
    采用论文正文的读法：W 是 DAG 指 adj(W) 所定义的图无环；
    用论文自证的等价刻画 has no cycles iff 所有正长度幂对角元为零 来形式化无环。 -/
def claim_1 : Prop :=
  ∀ (d : ℕ) (W : Matrix (Fin d) (Fin d) ℝ),
    ntearsDAG (ntearsAdj W) ↔ Matrix.trace (NormedSpace.exp (ntearsHad W)) = d

/-- Proposition (prop:traceinv)：B 二值且谱半径小于 1 时，B 是 DAG 当且仅当 tr((I-B)^{-1}) = d。 -/
def claim_2 : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ),
    ntearsBinary B →
    spectralRadius ℂ (B.map (algebraMap ℝ ℂ)) < 1 →
    (ntearsDAG B ↔ Matrix.trace (((1 : Matrix (Fin d) (Fin d) ℝ) - B)⁻¹) = d)

/-- Proposition (prop:matrixexp)：二值矩阵 B 是 DAG 当且仅当 tr(e^B) = d。 -/
def claim_3 : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ),
    ntearsBinary B →
    (ntearsDAG B ↔ Matrix.trace (NormedSpace.exp B) = d)

end Audit.A3895
