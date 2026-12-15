import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1746s2

open scoped BigOperators Matrix

-- 顶点 v_i 的度：邻居个数（邻居数真实计算）
noncomputable def somborDeg {n : ℕ} (adj : Fin n → Fin n → Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => adj i j = true)).card

-- 无序边集：所有 (i,j) 满足 i<j 且 i、j 相邻
noncomputable def somborEdges {n : ℕ} (adj : Fin n → Fin n → Bool) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 && adj p.1 p.2 = true)

-- 两条边顶点不相交（匹配的两两不相邻条件）
def somborEdgeDisj {n : ℕ} (e f : Fin n × Fin n) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

-- β 是一个 k-匹配：β 由边组成，且任意两条不同边顶点不相交
def somborIsMatching {n : ℕ} (adj : Fin n → Fin n → Bool)
    (β : Finset (Fin n × Fin n)) : Prop :=
  β ⊆ somborEdges adj ∧ ∀ e ∈ β, ∀ f ∈ β, e ≠ f → somborEdgeDisj e f

-- 一条边的 SO 值：端点度平方和 d_i^2 + d_j^2（取实值）
noncomputable def somborEdgeSO {n : ℕ} (adj : Fin n → Fin n → Bool)
    (e : Fin n × Fin n) : ℝ :=
  (somborDeg adj e.1 : ℝ)^2 + (somborDeg adj e.2 : ℝ)^2

-- 一个匹配的 SO 值：各边 SO 值之积
noncomputable def somborMatchSO {n : ℕ} (adj : Fin n → Fin n → Bool)
    (β : Finset (Fin n × Fin n)) : ℝ :=
  β.prod (fun e => somborEdgeSO adj e)

-- b(S,k)：k=0 时为 1，否则为所有 k-匹配的 SO 值之和
noncomputable def somborB {n : ℕ} (adj : Fin n → Fin n → Bool) (k : ℕ) : ℝ := by
  classical
  exact if k = 0 then 1 else
    (Finset.univ.filter (fun β : Finset (Fin n × Fin n) =>
      somborIsMatching adj β ∧ β.card = k)).sum (fun β => somborMatchSO adj β)

-- Sombor 矩阵：相邻条目为端点度平方和的平方根，否则为 0
noncomputable def somborMatrix {n : ℕ} (adj : Fin n → Fin n → Bool) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if adj i j = true then
    Real.sqrt ((somborDeg adj i : ℝ)^2 + (somborDeg adj j : ℝ)^2) else 0

-- 印刷公式（二部图 Sombor 特征多项式）：det(xI - S(G)) = Σ (-1)^k b(S,k) x^(n-2k)
def claim_1 : Prop := by
  classical
  exact (
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
      (∀ i j, adj i j = adj j i) →
      (∀ i, adj i i = false) →
      (∃ c : Fin n → Bool, ∀ i j, adj i j = true → c i ≠ c j) →
      ∀ (x : ℝ),
        Matrix.det ((x : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - somborMatrix adj) =
          (Finset.range (n / 2 + 1)).sum
            (fun k => (-1 : ℝ)^k * somborB adj k * x^(n - 2*k))
  )

end Audit.A1746s2
