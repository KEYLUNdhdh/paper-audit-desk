import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1727s2

open scoped BigOperators Matrix

-- Claim 3.3 (arXiv 2312.16138v2): 对标准单纯形中的 z，F_G(z) ≤ 1，
-- 等号成立当且仅当 G 在 supp(z) 上的诱导子图为完全 ω-部图。
-- 这里 G 为有限简单图，ω = G 的团数（最大团的顶点数）。

-- G 的所有团（用 Finset 表示顶点子集）
noncomputable def cliques {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun s : Finset V => G.IsClique (↑s : Set V))

-- 团数 ω(G)：最大团的顶点数
noncomputable def cliqueNum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  (cliques G).sup Finset.card

-- 含边 e={u,v} 的最大团的阶 c(e)：所有同时含 u、v 的团的最大顶点数
noncomputable def edgeCliqueNum {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V) : ℕ := by
  classical
  exact ((cliques G).filter (fun s : Finset V => u ∈ s ∧ v ∈ s)).sup Finset.card

-- 权重矩阵 W：若 ij 为边则 c(e)/(c(e)-1)，否则 0
noncomputable def weightMatrix {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact fun i j => if G.Adj i j then (edgeCliqueNum G i j : ℝ) / ((edgeCliqueNum G i j : ℝ) - 1) else 0

-- F_G(x) = x^T W x = ∑_i ∑_j x_i w_ij x_j
noncomputable def FG {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * weightMatrix G i j * x j

-- 标准单纯形 Δ^{n-1}：x_i ≥ 0 且 ∑ x_i = 1
def Simplex {V : Type} [Fintype V] (x : V → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1

-- 向量 x 的支撑集 supp(x) = 非零分量的指标集
noncomputable def vsupp {V : Type} [Fintype V] [DecidableEq V] (x : V → ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (fun i => x i ≠ 0)

-- 完全 ω-部图：图同构于某个完全多部图且部数恰为 ω，即团数为 ω 的完全多部图。
-- 论文中 G[supp(z)] 是完全 ω-部图 ⇔ 该诱导子图是完全多部图且其团数为 ω。
def IsCompleteOmegaPartite {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ω : ℕ) : Prop :=
  G.IsCompleteMultipartite ∧ cliqueNum G = ω

-- Claim 3.3
def claim_1 : Prop := by
  classical
  exact (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    let ω := cliqueNum G
    ∀ z : V → ℝ, Simplex z →
      FG G z ≤ 1 ∧
      (FG G z = 1 ↔ IsCompleteOmegaPartite (G.induce (↑(vsupp z) : Set V)) ω))

end Audit.A1727s2
