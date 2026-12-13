import Mathlib

set_option autoImplicit false

namespace Audit.A3330

open Filter
open scoped Topology

/-- 独立集：不包含任何一条边（边为空集时没有独立集）。 -/
def indepSet {n : ℕ} (E : Finset (Finset (Fin n))) (Z : Finset (Fin n)) : Prop :=
  ∀ e ∈ E, ∃ x ∈ e, x ∉ Z

/-- 独立数：独立集的最大基数。 -/
noncomputable def hyperAlpha (n : ℕ) (E : Finset (Finset (Fin n))) : ℕ := by
  classical
  exact ((Finset.univ.powerset).filter (fun Z => indepSet E Z)).sup (fun Z => Z.card)

/-- r 阶代码数：包含在边之中的 r 元集个数按边计数。 -/
def rDeg {n : ℕ} (E : Finset (Finset (Fin n))) (S : Finset (Fin n)) : ℕ :=
  (E.filter (fun e => S ⊆ e)).card

/-- 最大 r 阶代码数。 -/
noncomputable def rDegMax (n r : ℕ) (E : Finset (Finset (Fin n))) : ℕ :=
  (Finset.univ.powersetCard r).sup (fun S => rDeg E S)

/-- 独立邻域性质（以 biUnion 形式记录各边与 R 之差的并）。 -/
def indepNbhd (n r : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∀ R : Finset (Fin n), R.card = r - 1 →
    indepSet E ((E.filter (fun e => R ⊆ e)).biUnion (fun e => e \ R))

/-- 红色分支中的目标子图：互不交的 R 与 S，边 R 以及每个 S 与 R 中一点之并均为红色。 -/
def redT {N : ℕ} (col : Finset (Fin N) → Bool) (r : ℕ) : Prop :=
  ∃ R S : Finset (Fin N), Disjoint R S ∧ R.card = r ∧ S.card = r - 1 ∧
    col R = true ∧ ∀ x ∈ R, col (insert x S) = true

/-- 蓝色完全子超图。 -/
def blueClique {N : ℕ} (col : Finset (Fin N) → Bool) (r t : ℕ) : Prop :=
  ∃ T : Finset (Fin N), T.card = t ∧ ∀ e ⊆ T, e.card = r → col e = false

/-- Ramsey 数的合格界。 -/
def ramseyGood (r t N : ℕ) : Prop :=
  ∀ col : Finset (Fin N) → Bool, redT col r ∨ blueClique col r t

/-- Ramsey 数（按 sInf 读法，集合为空时取 0）。 -/
noncomputable def ramseyR (r t : ℕ) : ℕ :=
  sInf {N | ramseyGood r t N}

/-- Theorem 1（主定理）：最大 r 阶代码数受限时的独立数下界。 -/
def claim_1 : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∃ c : ℕ → ℝ, (∀ k : ℕ, 0 < c k) ∧
    Tendsto (fun k => c k / ((k : ℝ) / Real.exp 1)) atTop (𝓝 1) ∧
    ∀ (n : ℕ) (E : Finset (Finset (Fin n))),
      (∀ e ∈ E, e.card = r + 1) →
      0 < rDegMax n r E →
      (rDegMax n r E : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ (3 * r ^ 2) →
      c r * (((n : ℝ) / (rDegMax n r E : ℝ)) *
        Real.log ((n : ℝ) / (rDegMax n r E : ℝ))) ^ (1 / (r : ℝ)) ≤ (hyperAlpha n E : ℝ)

/-- Theorem 2：独立邻域超图的独立数下界与 Ramsey 阶。 -/
def claim_2 : Prop :=
  ∀ (r : ℕ), 2 ≤ r →
    (∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (E : Finset (Finset (Fin n))),
      (∀ e ∈ E, e.card = r) → indepNbhd n r E →
      c * (((n : ℝ) * Real.log (n : ℝ))) ^ (1 / (r : ℝ)) ≤ (hyperAlpha n E : ℝ)) ∧
    Asymptotics.IsBigO atTop (fun t => (ramseyR r t : ℝ))
      (fun t => (t : ℝ) ^ r / Real.log (t : ℝ))

/-- Lemma 3 第 1 部分：独立变量和的 Bernstein 型尾界。 -/
def claim_3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (m : ℕ) (U : Fin m → Ω → ℝ),
    (∀ i, MeasureTheory.Integrable (U i) μ) →
    ProbabilityTheory.iIndepFun U μ →
    ∀ (b lam : ℝ), 0 < b → 0 < lam →
    (∀ i, ∀ᵐ ω ∂μ, U i ω ≤ (∫ ω, U i ω ∂μ) + b) →
    μ {ω | (∑ i, ∫ ω, U i ω ∂μ) + lam ≤ ∑ i, U i ω} ≤
      ENNReal.ofReal (Real.exp (-(lam ^ 2) /
        (2 * ProbabilityTheory.variance (∑ i, U i) μ + b * lam)))

/-- 二项试验单点概率。 -/
noncomputable def binomProb (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)

/-- Lemma 3 第 2 部分：二项变量的 Chernoff 型尾界（照印刷版常数）。 -/
def claim_4 : Prop :=
  ∀ (n : ℕ) (p ε : ℝ), 0 < p → p < 1 → 0 < ε →
    (∑ j ∈ (Finset.range (n + 1)).filter
      (fun j : ℕ => ε * ((n : ℝ) * p) ≤ |(j : ℝ) - (n : ℝ) * p|), binomProb n p j) ≤
      2 * Real.exp (-(ε ^ 2 * ((n : ℝ) * p)) / 2)

/-- Lemma 4 中定义的 truncated 期望量 S。 -/
noncomputable def sSum (k b : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (k.choose j : ℝ) * q ^ j * (1 - q) ^ (k - j) * min (j : ℝ) (b : ℝ)

/-- Lemma 4：S 与 min{qk, b} 渐近等价（b 与 q 固定，k 趋于无穷）。 -/
def claim_5 : Prop :=
  ∀ (b : ℕ), 0 < b → ∀ q : ℝ, 0 < q → q ≤ 1 →
    Tendsto (fun k => sSum k b q / min (q * (k : ℝ)) (b : ℝ)) atTop (𝓝 1)

/-- 与给定顶点 v 及 Z 关联的 r 元集计数。 -/
def omegaCount {n : ℕ} (E : Finset (Finset (Fin n))) (Z : Finset (Fin n))
    (v : Fin n) (r : ℕ) : ℕ :=
  ((Z.powersetCard r).filter (fun s => insert v s ∈ E)).card

/-- h(Z, b)：补集上截断计数之和。 -/
noncomputable def hFun {n : ℕ} (E : Finset (Finset (Fin n))) (Z : Finset (Fin n))
    (b : ℝ) (r : ℕ) : ℝ :=
  ∑ v ∈ Finset.univ \ Z, min b (omegaCount E Z v r : ℝ)

/-- 全部独立集族。 -/
noncomputable def indepFam (n : ℕ) (E : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.powerset.filter (fun Z => indepSet E Z)

/-- 独立集族上的平均 h 值。 -/
noncomputable def avgH {n : ℕ} (E : Finset (Finset (Fin n))) (b : ℝ) (r : ℕ) : ℝ :=
  (∑ Z ∈ indepFam n E, hFun E Z b r) / (indepFam n E).card

/-- 独立集族上的平均基数。 -/
noncomputable def avgCard {n : ℕ} (E : Finset (Finset (Fin n))) : ℝ :=
  (∑ Z ∈ indepFam n E, (Z.card : ℝ)) / (indepFam n E).card

/-- Lemma 5（主不等式）：期望下界的渐近形式（以任意小正数 eps 的最终下界读法）。 -/
def claim_6 : Prop :=
  ∀ (r n : ℕ), 2 ≤ r → ∀ E : Finset (Finset (Fin n)),
    (∀ e ∈ E, e.card = r + 1) →
    (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1) →
    (∀ e ∈ E, ∀ f ∈ E, ∀ g ∈ E,
      ¬ ((e ∩ f).card = 1 ∧ (f ∩ g).card = 1 ∧ (g ∩ e).card = 1 ∧
        e ∩ f ≠ f ∩ g ∧ f ∩ g ≠ g ∩ e ∧ g ∩ e ≠ e ∩ f)) →
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ b : ℝ in atTop,
      (1 - ε) * (b * (n : ℝ) / (-((2 : ℝ) ^ r) * Real.log (1 - ((2 : ℝ) ^ r)⁻¹))) ≤
        avgH E b r + Real.exp b * avgCard E

/-- 证明步：二项概率总和为 1。 -/
def claim_9 : Prop :=
  ∀ (k : ℕ) (q : ℝ),
    (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * q ^ j * (1 - q) ^ (k - j)) = 1

/-- 证明步：二项均值恒等式。 -/
def claim_8 : Prop :=
  ∀ (k : ℕ) (q : ℝ),
    (∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * q ^ j * (1 - q) ^ (k - j) * (j : ℝ)) = q * (k : ℝ)

/-- 证明步：S 不超过 min{qk, b}。 -/
def claim_7 : Prop :=
  ∀ (k b : ℕ) (q : ℝ), 0 ≤ q → q ≤ 1 →
    sSum k b q ≤ min (q * (k : ℝ)) (b : ℝ)

/-- 证明步：W 的分解（Lemma 5 证明开头）。 -/
def claim_10 : Prop :=
  ∀ (n : ℕ) (V Z : Finset (Fin n)), Z ⊆ V → ∀ (ω : Fin n → ℝ) (b : ℝ),
    (∑ v ∈ V, if v ∈ Z then Real.exp b else ω v) =
      Real.exp b * (Z.card : ℝ) + ∑ v ∈ V \ Z, ω v

/-- 证明步：对数小量下界。 -/
def claim_11 : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 → x < -Real.log (1 - x)

/-- 证明步：Lemma 5 情形一（e 的 b 次幂乘 q 的 k 次幂大于 2b）。 -/
def claim_12 : Prop :=
  ∀ (r : ℕ), 1 ≤ r → ∀ (b : ℝ), 0 < b → ∀ k : ℕ,
    2 * b < Real.exp b * (1 - ((2 : ℝ) ^ r)⁻¹) ^ k →
    b / (-((2 : ℝ) ^ r) * Real.log (1 - ((2 : ℝ) ^ r)⁻¹)) <
      Real.exp b * (1 - ((2 : ℝ) ^ r)⁻¹) ^ k / (1 + (1 - ((2 : ℝ) ^ r)⁻¹) ^ k)

/-- 证明步：Lemma 5 情形二的对数推论。 -/
def claim_13 : Prop :=
  ∀ (b q : ℝ) (k : ℕ), 0 < b → 0 < q → q < 1 →
    Real.exp b * q ^ k ≤ 2 * b → (Real.log (2 * b) - b) / Real.log q < (k : ℝ)

/-- 证明步：独立邻域下邻接顶点集合的基数（Theorem 2 证明第一步）。 -/
def claim_14 : Prop :=
  ∀ (n r : ℕ), 1 ≤ r → ∀ (E : Finset (Finset (Fin n))) (R : Finset (Fin n)),
    R.card = r - 1 → (∀ e ∈ E, e.card = r) →
    ((E.filter (fun e => R ⊆ e)).biUnion (fun e => e \ R)).card =
      (E.filter (fun e => R ⊆ e)).card

/-- 证明步：独立数关于边集单调不增。 -/
def claim_15 : Prop :=
  ∀ (n : ℕ) (E F : Finset (Finset (Fin n))), F ⊆ E →
    hyperAlpha n E ≤ hyperAlpha n F

/-- 证明步：截断计数总和的计数界（Lemma 6 证明中期望界的有限核心）。 -/
def claim_16 : Prop :=
  ∀ (n r d : ℕ) (E : Finset (Finset (Fin n))) (Z : Finset (Fin n)),
    (∀ S : Finset (Fin n), S.card = r → (E.filter (fun e => S ⊆ e)).card ≤ d) →
    (∑ v ∈ Finset.univ \ Z, (omegaCount E Z v r : ℝ)) ≤
      (d : ℝ) * (Z.card.choose r : ℝ)


/-- 实数上界参数的广义二项式系数：a(a-1)...(a-r+1)/r! -/
noncomputable def chooseReal (a : ℝ) (r : ℕ) : ℝ :=
  (∏ i ∈ Finset.range r, (a - (i : ℝ))) / (Nat.factorial r : ℝ)

/-- 诱导子超图的边集：原边集中被 Y 包含的边。 -/
def inducedEdges {n : ℕ} (E : Finset (Finset (Fin n))) (Y : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  E.filter (fun e => e ⊆ Y)

/-- 线性且无三角的边族条件（与 Lemma 5 编码的内联条件一致）。 -/
def linTF {n : ℕ} (E : Finset (Finset (Fin n))) : Prop :=
  (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1) ∧
    ∀ e ∈ E, ∀ f ∈ E, ∀ g ∈ E,
      ¬ ((e ∩ f).card = 1 ∧ (f ∩ g).card = 1 ∧ (g ∩ e).card = 1 ∧
        e ∩ f ≠ f ∩ g ∧ f ∩ g ≠ g ∩ e ∧ g ∩ e ≠ e ∩ f)

/-- Lemma 6（goodX）：随机选取删除坏点后得到线性无三角诱导子图，且每个独立集的截断计数满足渐近上界（按论文的渐近记号定义以 n 趋于无穷的序列形式编码）。 -/
def claim_17 : Prop :=
  ∀ (r : ℕ), 2 ≤ r →
  ∀ (Hseq : ∀ n : ℕ, Finset (Finset (Fin n))) (d : ℕ → ℕ) (α p b : ℕ → ℝ),
    (∀ n, ∀ e ∈ Hseq n, e.card = r + 1) →
    (∀ n, rDegMax n r (Hseq n) = d n) →
    (∀ n, (hyperAlpha n (Hseq n) : ℝ) ≤ α n) →
    (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
    (∀ n, 0 < b n) →
    Asymptotics.IsLittleO atTop (fun n : ℕ => ((n : ℝ))⁻¹) p →
    Asymptotics.IsLittleO atTop (fun n => α n * Real.log (n : ℝ))
      (fun n => (p n * (d n : ℝ) ^ 2 * (α n) ^ (2 * r)) /
        ((n : ℝ) * (b n) ^ 2 + (d n : ℝ) * (b n) * (α n) ^ r)) →
    Asymptotics.IsLittleO atTop
      (fun n => (d n : ℝ) ^ 3 * (n : ℝ) ^ (3 * r - 3) * (p n) ^ (3 * r))
      (fun n => p n * (n : ℝ)) →
    ∃ Yseq : ∀ n : ℕ, Finset (Fin n),
      Tendsto (fun n => ((Yseq n).card : ℝ) / (p n * (n : ℝ))) atTop (𝓝 1) ∧
      (∀ᶠ n in atTop, linTF (inducedEdges (Hseq n) (Yseq n))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ Z : Finset (Fin n), Z ⊆ Yseq n →
          indepSet (inducedEdges (Hseq n) (Yseq n)) Z →
          hFun (inducedEdges (Hseq n) (Yseq n)) Z (b n) r ≤
            (1 + ε) * (p n * (d n : ℝ) * chooseReal (α n) r)

theorem prove_claim_9 : claim_9 := by
  intro k q
  have h : (q + (1 - q)) ^ k =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * q ^ j * (1 - q) ^ (k - j) := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h2 : q + (1 - q) = (1 : ℝ) := by ring
  rw [h2, one_pow] at h
  exact h.symm

theorem prove_claim_8 : claim_8 := by
  intro k q
  cases k with
  | zero => simp
  | succ k =>
    have hterm : ∀ j ∈ Finset.range (k + 1),
        ((k + 1).choose (j + 1) : ℝ) * q ^ (j + 1) * (1 - q) ^ (k + 1 - (j + 1)) *
            ((j + 1 : ℕ) : ℝ) =
          (q * ((k + 1 : ℕ) : ℝ)) *
            ((k.choose j : ℝ) * q ^ j * (1 - q) ^ (k - j)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hsub : k + 1 - (j + 1) = k - j := by omega
      have hch : ((k + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) := by
        have hh := Nat.add_one_mul_choose_eq k j
        exact_mod_cast hh.symm
      rw [hsub]
      calc ((k + 1).choose (j + 1) : ℝ) * q ^ (j + 1) * (1 - q) ^ (k - j) *
            ((j + 1 : ℕ) : ℝ)
          = q * (((k + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
              (q ^ j * (1 - q) ^ (k - j)) := by
            rw [pow_succ]
            ring
        _ = (q * ((k + 1 : ℕ) : ℝ)) * ((k.choose j : ℝ) * q ^ j * (1 - q) ^ (k - j)) := by
            rw [hch]
            ring
    have hsum : (∑ j ∈ Finset.range (k + 1 + 1),
          ((k + 1).choose j : ℝ) * q ^ j * (1 - q) ^ (k + 1 - j) * (j : ℝ)) =
        ∑ j ∈ Finset.range (k + 1),
          ((k + 1).choose (j + 1) : ℝ) * q ^ (j + 1) * (1 - q) ^ (k + 1 - (j + 1)) *
            ((j + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ']
      simp
    have h9 := prove_claim_9 k q
    calc (∑ j ∈ Finset.range (k + 1 + 1),
          ((k + 1).choose j : ℝ) * q ^ j * (1 - q) ^ (k + 1 - j) * (j : ℝ))
        = ∑ j ∈ Finset.range (k + 1),
            ((k + 1).choose (j + 1) : ℝ) * q ^ (j + 1) * (1 - q) ^ (k + 1 - (j + 1)) *
              ((j + 1 : ℕ) : ℝ) := hsum
      _ = ∑ j ∈ Finset.range (k + 1),
            (q * ((k + 1 : ℕ) : ℝ)) * ((k.choose j : ℝ) * q ^ j * (1 - q) ^ (k - j)) :=
          Finset.sum_congr rfl hterm
      _ = (q * ((k + 1 : ℕ) : ℝ)) *
            (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * q ^ j * (1 - q) ^ (k - j)) := by
          rw [Finset.mul_sum]
      _ = q * ((k + 1 : ℕ) : ℝ) := by rw [h9]; ring

theorem prove_claim_7 : claim_7 := by
  intro k b q hq0 hq1
  have hprob : ∀ j : ℕ, 0 ≤ (k.choose j : ℝ) * q ^ j * (1 - q) ^ (k - j) := by
    intro j
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 j))
      (pow_nonneg (sub_nonneg.mpr hq1) _)
  have hsum1 := prove_claim_9 k q
  have hmean := prove_claim_8 k q
  apply le_min
  · calc sSum k b q
        ≤ ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * q ^ j * (1 - q) ^ (k - j) * (j : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hprob j)
      _ = q * (k : ℝ) := hmean
  · calc sSum k b q
        ≤ ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * q ^ j * (1 - q) ^ (k - j) * (b : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hprob j)
      _ = (b : ℝ) := by
          rw [← Finset.sum_mul, hsum1, one_mul]

theorem prove_claim_10 : claim_10 := by
  intro n V Z hZ ω b
  have hsplit : (∑ v ∈ V, if v ∈ Z then Real.exp b else ω v) =
      (∑ v ∈ V, if v ∈ Z then Real.exp b else 0) +
        ∑ v ∈ V, if v ∈ Z then 0 else ω v := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v ∈ Z <;> simp [hv]
  have hfil1 : V.filter (fun v => v ∈ Z) = Z := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hZ]
  have hfil2 : V.filter (fun v => v ∉ Z) = V \ Z := by
    ext v
    simp [Finset.mem_sdiff]
  have hfirst : (∑ v ∈ V, if v ∈ Z then Real.exp b else (0 : ℝ)) =
      Real.exp b * (Z.card : ℝ) := by
    rw [← Finset.sum_filter, hfil1, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsecond : (∑ v ∈ V, if v ∈ Z then (0 : ℝ) else ω v) =
      ∑ v ∈ V \ Z, ω v := by
    have hswap : (∑ v ∈ V, if v ∈ Z then (0 : ℝ) else ω v) =
        ∑ v ∈ V, if v ∉ Z then ω v else (0 : ℝ) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v ∈ Z <;> simp [hv]
    rw [hswap, ← Finset.sum_filter, hfil2]
  rw [hsplit, hfirst, hsecond]

theorem prove_claim_11 : claim_11 := by
  intro x hx0 hx1
  have h1 : (1 : ℝ) - x < Real.exp (-x) := by
    have h := Real.add_one_lt_exp (show (-x) ≠ 0 by
      exact neg_ne_zero.mpr (ne_of_gt hx0))
    linarith
  have hpos : (0 : ℝ) < 1 - x := by linarith
  have h2 := Real.log_lt_log hpos h1
  rw [Real.log_exp] at h2
  linarith

theorem prove_claim_6 : claim_6 := by
  intro r n hr E hUnif hLin hTri ε hε0 hε1
  classical
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  have hC0 : (1 : ℝ) < -((2 : ℝ) ^ r) * Real.log (1 - ((2 : ℝ) ^ r)⁻¹) := by
    have hpowpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hinvpos : (0 : ℝ) < ((2 : ℝ) ^ r)⁻¹ := inv_pos.mpr hpowpos
    have h2r : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
      have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr1
      simpa using hh
    have hinv1 : ((2 : ℝ) ^ r)⁻¹ < 1 := by
      have hh := (inv_lt_inv₀ hpowpos (by norm_num : (0 : ℝ) < 1)).mpr
        (by linarith : (1 : ℝ) < (2 : ℝ) ^ r)
      simpa using hh
    have hlog := prove_claim_11 (((2 : ℝ) ^ r)⁻¹) hinvpos hinv1
    have h3 : ((2 : ℝ) ^ r) * ((2 : ℝ) ^ r)⁻¹ <
        ((2 : ℝ) ^ r) * (-Real.log (1 - ((2 : ℝ) ^ r)⁻¹)) :=
      mul_lt_mul_of_pos_left hlog hpowpos
    rw [mul_inv_cancel₀ (ne_of_gt hpowpos)] at h3
    linarith
  have hC0pos : (0 : ℝ) < -((2 : ℝ) ^ r) * Real.log (1 - ((2 : ℝ) ^ r)⁻¹) := by
    linarith
  have hIndep : ∀ Z : Finset (Fin n), indepSet E Z → Z ∈ indepFam n E := by
    intro Z hZ
    unfold indepFam
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_powerset.mpr (Finset.subset_univ Z), hZ⟩
  have hEmpty : (∅ : Finset (Fin n)) ∈ indepFam n E := by
    apply hIndep
    intro e he
    have hcard := hUnif e he
    have hne : e.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, by simp⟩
  have hfampos : 0 < (indepFam n E).card := Finset.card_pos.mpr ⟨∅, hEmpty⟩
  have hsing : ∀ v : Fin n, ({v} : Finset (Fin n)) ∈ indepFam n E := by
    intro v
    apply hIndep
    intro e he
    have hcard := hUnif e he
    by_contra hcon
    push_neg at hcon
    simp only [Finset.mem_singleton] at hcon
    have hsub : e ⊆ {v} := fun x hx => Finset.mem_singleton.mpr (hcon x hx)
    have hle : e.card ≤ 1 := by
      have hh := Finset.card_le_card hsub
      simpa using hh
    omega
  have hfamle : (indepFam n E).card ≤ 2 ^ n := by
    calc (indepFam n E).card ≤ (Finset.univ.powerset).card := by
          apply Finset.card_le_card
          intro Z hZ
          unfold indepFam at hZ
          rw [Finset.mem_filter] at hZ
          exact hZ.1
      _ = 2 ^ n := by
          rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  have hsumge : (n : ℝ) ≤ ∑ Z ∈ indepFam n E, (Z.card : ℝ) := by
    have hsub : Finset.univ.image (fun v : Fin n => ({v} : Finset (Fin n))) ⊆
        indepFam n E := by
      intro Z hZ
      rw [Finset.mem_image] at hZ
      obtain ⟨v, -, rfl⟩ := hZ
      exact hsing v
    have h1 : (∑ Z ∈ Finset.univ.image (fun v : Fin n => ({v} : Finset (Fin n))),
          (Z.card : ℝ)) ≤ ∑ Z ∈ indepFam n E, (Z.card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun Z _ _ => Nat.cast_nonneg _)
    have h2 : (∑ Z ∈ Finset.univ.image (fun v : Fin n => ({v} : Finset (Fin n))),
          (Z.card : ℝ)) = (n : ℝ) := by
      rw [Finset.sum_image]
      · simp
      · intro a _ b _ hab
        exact Finset.singleton_inj.mp hab
    rw [h2] at h1
    exact h1
  have havg : (n : ℝ) / (2 : ℝ) ^ n ≤ avgCard E := by
    unfold avgCard
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n),
      div_mul_eq_mul_div,
      le_div_iff₀ (by exact_mod_cast hfampos : (0 : ℝ) < ((indepFam n E).card : ℝ))]
    have hcast : ((indepFam n E).card : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast hfamle
    calc (n : ℝ) * ((indepFam n E).card : ℝ)
        ≤ (n : ℝ) * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left hcast (Nat.cast_nonneg _)
      _ ≤ (∑ Z ∈ indepFam n E, (Z.card : ℝ)) * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hsumge (by positivity)
  have havgH : ∀ b : ℝ, 0 ≤ b → 0 ≤ avgH E b r := by
    intro b hb
    unfold avgH
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro Z _
    unfold hFun
    apply Finset.sum_nonneg
    intro v _
    exact le_min hb (Nat.cast_nonneg _)
  have hexpbd : ∀ b : ℝ, 0 ≤ b → (b ^ 2) / 4 ≤ Real.exp b := by
    intro b hb
    have h1 : b / 2 + 1 ≤ Real.exp (b / 2) := Real.add_one_le_exp (b / 2)
    have h2 : (b / 2 + 1) ^ 2 ≤ (Real.exp (b / 2)) ^ 2 := by
      apply pow_le_pow_left₀ _ h1
      linarith
    have h3 : (Real.exp (b / 2)) ^ 2 = Real.exp b := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have h4 : (b ^ 2) / 4 ≤ (b / 2 + 1) ^ 2 := by nlinarith
    linarith [h2, h3.le, h4]
  apply Filter.eventually_atTop.mpr
  refine ⟨max 1 (4 * (2 : ℝ) ^ n * (1 - ε)), ?_⟩
  intro b hb
  have hb1 : (1 : ℝ) ≤ b := le_trans (le_max_left _ _) hb
  have hb0 : (0 : ℝ) ≤ b := by linarith
  have hb2 : 4 * (2 : ℝ) ^ n * (1 - ε) ≤ b := le_trans (le_max_right _ _) hb
  have hC0b : 4 * (2 : ℝ) ^ n * (1 - ε) ≤
      b * (-((2 : ℝ) ^ r) * Real.log (1 - ((2 : ℝ) ^ r)⁻¹)) := by
    calc 4 * (2 : ℝ) ^ n * (1 - ε) ≤ b := hb2
      _ ≤ b * (-((2 : ℝ) ^ r) * Real.log (1 - ((2 : ℝ) ^ r)⁻¹)) :=
          le_mul_of_one_le_right hb0 (le_of_lt hC0)
  have hmain : (1 - ε) * (b * (n : ℝ) /
        (-((2 : ℝ) ^ r) * Real.log (1 - ((2 : ℝ) ^ r)⁻¹))) ≤
      Real.exp b * avgCard E := by
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.cast_zero, mul_zero, zero_div, mul_zero]
      apply mul_nonneg (Real.exp_pos _).le
      have hh := havg
      simpa using hh
    · have hnR : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hn0
      have hbound1 : (1 - ε) * (b * (n : ℝ)) ≤
          ((b ^ 2) / 4) * ((n : ℝ) / (2 : ℝ) ^ n) *
            (-((2 : ℝ) ^ r) * Real.log (1 - ((2 : ℝ) ^ r)⁻¹)) := by
        have hnn : (0 : ℝ) ≤ b * (n : ℝ) / (4 * (2 : ℝ) ^ n) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hC0b hnn
        have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
        have e1 : (4 * (2 : ℝ) ^ n * (1 - ε)) * (b * (n : ℝ) / (4 * (2 : ℝ) ^ n)) =
            (1 - ε) * (b * (n : ℝ)) := by
          field_simp
        have e2 : (b * (-((2 : ℝ) ^ r) * Real.log (1 - ((2 : ℝ) ^ r)⁻¹))) *
              (b * (n : ℝ) / (4 * (2 : ℝ) ^ n)) =
            ((b ^ 2) / 4) * ((n : ℝ) / (2 : ℝ) ^ n) *
              (-((2 : ℝ) ^ r) * Real.log (1 - ((2 : ℝ) ^ r)⁻¹)) := by
          field_simp
        rw [e1, e2] at hmul
        exact hmul
      calc (1 - ε) * (b * (n : ℝ) /
              (-((2 : ℝ) ^ r) * Real.log (1 - ((2 : ℝ) ^ r)⁻¹)))
          = ((1 - ε) * (b * (n : ℝ))) /
              (-((2 : ℝ) ^ r) * Real.log (1 - ((2 : ℝ) ^ r)⁻¹)) := by
            ring
        _ ≤ (((b ^ 2) / 4) * ((n : ℝ) / (2 : ℝ) ^ n) *
              (-((2 : ℝ) ^ r) * Real.log (1 - ((2 : ℝ) ^ r)⁻¹))) /
              (-((2 : ℝ) ^ r) * Real.log (1 - ((2 : ℝ) ^ r)⁻¹)) :=
            (div_le_div_iff_of_pos_right hC0pos).mpr hbound1
        _ = ((b ^ 2) / 4) * ((n : ℝ) / (2 : ℝ) ^ n) := by
            rw [mul_div_assoc, div_self hC0pos.ne', mul_one]
        _ ≤ Real.exp b * avgCard E :=
            mul_le_mul (hexpbd b hb0) havg (by positivity) (Real.exp_pos _).le
  have hnonneg := havgH b hb0
  linarith [hmain, hnonneg]

theorem prove_claim_12 : claim_12 := by
  intro r hr b hb k hyp
  set q : ℝ := 1 - ((2 : ℝ) ^ r)⁻¹ with hqdef
  have h2r : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr
    simpa using h
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hinv : ((2 : ℝ) ^ r)⁻¹ ≤ (1 : ℝ) / 2 := by
    have h := (inv_le_inv₀ hpowpos (by norm_num : (0 : ℝ) < 2)).mpr h2r
    rw [show ((2 : ℝ) : ℝ)⁻¹ = 1 / 2 by norm_num] at h
    exact h
  have hqpos : 0 < q := by rw [hqdef]; linarith
  have hq1 : q < 1 := by
    rw [hqdef]
    exact sub_lt_self 1 (inv_pos.mpr hpowpos)
  have hinvpos : (0 : ℝ) < ((2 : ℝ) ^ r)⁻¹ := inv_pos.mpr hpowpos
  have hinv1 : ((2 : ℝ) ^ r)⁻¹ < 1 := by linarith
  have hlog : Real.log q < -(((2 : ℝ) ^ r)⁻¹) := by
    have h := prove_claim_11 (((2 : ℝ) ^ r)⁻¹) hinvpos hinv1
    rw [← hqdef] at h
    linarith
  have hden : (1 : ℝ) < -((2 : ℝ) ^ r) * Real.log q := by
    have h3 : ((2 : ℝ) ^ r) * ((2 : ℝ) ^ r)⁻¹ <
        ((2 : ℝ) ^ r) * (-Real.log q) :=
      mul_lt_mul_of_pos_left (by linarith [hlog]) hpowpos
    rw [mul_inv_cancel₀ (ne_of_gt hpowpos)] at h3
    linarith
  have hdenpos : (0 : ℝ) < -((2 : ℝ) ^ r) * Real.log q := by linarith
  have hfirst : b / (-((2 : ℝ) ^ r) * Real.log q) < b := by
    rw [div_lt_iff₀ hdenpos]
    exact lt_mul_of_one_lt_right hb hden
  have hqk : q ^ k ≤ 1 := pow_le_one₀ hqpos.le hq1.le
  have hnumpos : 0 < Real.exp b * q ^ k := by positivity
  have hsecond : b < Real.exp b * q ^ k / (1 + q ^ k) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + q ^ k)]
    nlinarith [hyp, hqk, hb]
  linarith [hfirst, hsecond]

theorem refute_claim_13 : ¬ claim_13 := by
  intro h
  have he2 : (2 : ℝ) < Real.exp 1 := by
    have h9 := Real.exp_one_gt_d9
    norm_num at h9 ⊢
    linarith
  have hq0 : (0 : ℝ) < 2 / Real.exp 1 := by positivity
  have hq1 : 2 / Real.exp 1 < 1 := by
    rw [div_lt_one (Real.exp_pos 1)]
    exact he2
  have hle : Real.exp 1 * (2 / Real.exp 1) ^ 1 ≤ 2 * 1 := by
    rw [pow_one, mul_div_cancel₀]
    · norm_num
    · exact ne_of_gt (Real.exp_pos 1)
  have hlt := h 1 (2 / Real.exp 1) 1 one_pos hq0 hq1 hle
  have hlogq : Real.log (2 / Real.exp 1) = Real.log 2 - 1 := by
    rw [Real.log_div (by norm_num) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
  have hloglt : Real.log 2 < 1 := by
    have hh : Real.log 2 < Real.log (Real.exp 1) :=
      Real.log_lt_log (by norm_num) he2
    rwa [Real.log_exp] at hh
  have hlogne : Real.log 2 - 1 ≠ 0 := by linarith
  have hratio : (Real.log (2 * 1) - 1) / Real.log (2 / Real.exp 1) = 1 := by
    rw [hlogq]
    have hnum : Real.log (2 * 1) - 1 = Real.log 2 - 1 := by norm_num
    rw [hnum]
    exact div_self hlogne
  rw [hratio] at hlt
  norm_num at hlt

theorem prove_claim_14 : claim_14 := by
  intro n r hr E R hRcard hUnif
  set F : Finset (Finset (Fin n)) := E.filter (fun e => R ⊆ e) with hFdef
  have hcard1 : ∀ e ∈ F, (e \ R).card = 1 := by
    intro e he
    rw [hFdef, Finset.mem_filter] at he
    have hsub : R ⊆ e := he.2
    have hsdiff : (e \ R).card = e.card - (R ∩ e).card := Finset.card_sdiff
    rw [Finset.inter_eq_left.mpr hsub, hRcard, hUnif e he.1] at hsdiff
    omega
  have hdisj : (F : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e \ R) := by
    intro e he f hf hne
    rw [Function.onFun]
    simp only [hFdef, Finset.coe_filter, Set.mem_setOf_eq] at he hf
    rw [Finset.disjoint_left]
    intro x hxe hxf
    apply hne
    have he1 : e \ R = {x} := by
      have hc := hcard1 e (by rw [hFdef, Finset.mem_filter]; exact he)
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
      rw [ha] at hxe
      simp only [Finset.mem_singleton] at hxe
      rw [ha, hxe]
    have hf1 : f \ R = {x} := by
      have hc := hcard1 f (by rw [hFdef, Finset.mem_filter]; exact hf)
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
      rw [ha] at hxf
      simp only [Finset.mem_singleton] at hxf
      rw [ha, hxf]
    have hsube : R ⊆ e := he.2
    have hsubf : R ⊆ f := hf.2
    ext y
    have hye : y ∈ e ↔ y ∈ R ∨ y ∈ e \ R := by
      simp only [Finset.mem_sdiff]
      constructor
      · intro hy
        by_cases hyR : y ∈ R
        · exact Or.inl hyR
        · exact Or.inr ⟨hy, hyR⟩
      · rintro (hyR | ⟨hy, -⟩)
        · exact hsube hyR
        · exact hy
    have hyf : y ∈ f ↔ y ∈ R ∨ y ∈ f \ R := by
      simp only [Finset.mem_sdiff]
      constructor
      · intro hy
        by_cases hyR : y ∈ R
        · exact Or.inl hyR
        · exact Or.inr ⟨hy, hyR⟩
      · rintro (hyR | ⟨hy, -⟩)
        · exact hsubf hyR
        · exact hy
    rw [hye, hyf, he1, hf1]
  calc (F.biUnion (fun e => e \ R)).card
      = ∑ e ∈ F, (e \ R).card := Finset.card_biUnion hdisj
    _ = ∑ _e ∈ F, 1 := Finset.sum_congr rfl (fun e he => hcard1 e he)
    _ = F.card := by simp

theorem prove_claim_15 : claim_15 := by
  intro n E F hEF
  classical
  unfold hyperAlpha
  apply Finset.sup_le
  intro Z hZ
  rw [Finset.mem_filter] at hZ
  apply Finset.le_sup
  rw [Finset.mem_filter]
  refine ⟨hZ.1, ?_⟩
  intro e he
  exact hZ.2 e (hEF he)

theorem prove_claim_16 : claim_16 := by
  intro n r d E Z hdeg
  have hsum : ∀ v : Fin n, (omegaCount E Z v r : ℝ) =
      ∑ s ∈ Z.powersetCard r, if insert v s ∈ E then (1 : ℝ) else 0 := by
    intro v
    rw [omegaCount, Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp
  have hinner : ∀ s ∈ Z.powersetCard r,
      (∑ v ∈ Finset.univ \ Z, if insert v s ∈ E then (1 : ℝ) else 0) ≤ (d : ℝ) := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨hsZ, hsC⟩ := hs
    have hcardle : ((Finset.univ \ Z).filter (fun v => insert v s ∈ E)).card ≤
        (E.filter (fun e => s ⊆ e)).card := by
      apply Finset.card_le_card_of_injOn (fun v => insert v s)
      · intro v hv
        simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe] at hv ⊢
        refine ⟨hv.2, Finset.subset_insert v s⟩
      · intro a ha b hb hab
        simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe,
          Finset.mem_sdiff, Finset.mem_univ, true_and] at ha hb
        have has : a ∉ s := fun h => ha.1 (hsZ h)
        have hbs : b ∉ s := fun h => hb.1 (hsZ h)
        by_contra hne
        have hab2 : insert a s = insert b s := hab
        have hmem : a ∈ insert b s := by
          rw [← hab2]
          exact Finset.mem_insert_self a s
        rw [Finset.mem_insert] at hmem
        rcases hmem with rfl | hmem
        · exact hne rfl
        · exact has hmem
    have hdeg' : (E.filter (fun e => s ⊆ e)).card ≤ d := hdeg s hsC
    have hcast : ((Finset.univ \ Z).filter (fun v => insert v s ∈ E)).card ≤ d :=
      le_trans hcardle hdeg'
    have hsumcard : (∑ v ∈ Finset.univ \ Z,
        if insert v s ∈ E then (1 : ℝ) else 0) =
        (((Finset.univ \ Z).filter (fun v => insert v s ∈ E)).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> simp
    rw [hsumcard]
    exact_mod_cast hcast
  calc (∑ v ∈ Finset.univ \ Z, (omegaCount E Z v r : ℝ))
      = ∑ s ∈ Z.powersetCard r,
          ∑ v ∈ Finset.univ \ Z, if insert v s ∈ E then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        exact hsum v
    _ ≤ ∑ _s ∈ Z.powersetCard r, (d : ℝ) := Finset.sum_le_sum hinner
    _ = (d : ℝ) * (Z.card.choose r : ℝ) := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]

theorem auxStirlingUpper : ∀ n : ℕ, 0 < n →
    ((Nat.factorial n : ℕ) : ℝ) ≤
      Real.exp (1 / (12 * (n : ℝ))) * Real.sqrt (2 * Real.pi * (n : ℝ)) *
        (((n : ℝ) / Real.exp 1) ^ n) := by
  intro n hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hseqpos : 0 < Stirling.stirlingSeq n := by
    have h := Stirling.stirlingSeq'_pos (n - 1)
    rwa [Nat.sub_add_cancel hn] at h
  have htel : ∀ m : ℕ, Real.log (Stirling.stirlingSeq n) -
        Real.log (Stirling.stirlingSeq (n + m)) ≤
      1 / (12 * (n : ℝ)) := by
    intro m
    have hterm : ∀ k ∈ Finset.range m,
        Real.log (Stirling.stirlingSeq (n + k)) -
            Real.log (Stirling.stirlingSeq (n + k + 1)) ≤
          (1 / 12 : ℝ) * (((n : ℝ) + (k : ℝ))⁻¹ - ((n : ℝ) + (k : ℝ) + 1)⁻¹) := by
      intro k _
      have hstep := Stirling.log_stirlingSeq_sdiff_le (n + k)
      have hcast : ((n + k : ℕ) : ℝ) = (n : ℝ) + (k : ℝ) := by push_cast; ring
      rw [hcast] at hstep
      have hkpos : (0 : ℝ) < (n : ℝ) + (k : ℝ) := by positivity
      have hident : (1 : ℝ) / (12 * ((n : ℝ) + (k : ℝ)) * (((n : ℝ) + (k : ℝ)) + 1)) =
          (1 / 12 : ℝ) * (((n : ℝ) + (k : ℝ))⁻¹ - ((n : ℝ) + (k : ℝ) + 1)⁻¹) := by
        field_simp
        ring
      have hsucc : n + k + 1 = (n + k) + 1 := by ring
      rw [hsucc]
      rw [hident] at hstep
      exact hstep
    have hsumle := Finset.sum_le_sum hterm
    have htele : (∑ k ∈ Finset.range m,
        (Real.log (Stirling.stirlingSeq (n + k)) -
          Real.log (Stirling.stirlingSeq (n + k + 1)))) =
        Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + m)) := by
      have h := Finset.sum_range_sub' (fun k => Real.log (Stirling.stirlingSeq (n + k))) m
      simp only [add_zero] at h
      exact h
    have htele2 : (∑ k ∈ Finset.range m,
        ((1 / 12 : ℝ) * (((n : ℝ) + (k : ℝ))⁻¹ - ((n : ℝ) + (k : ℝ) + 1)⁻¹))) =
        (1 / 12 : ℝ) * ((n : ℝ)⁻¹ - ((n : ℝ) + (m : ℝ))⁻¹) := by
      rw [← Finset.mul_sum]
      congr 1
      have h := Finset.sum_range_sub' (fun k => ((n : ℝ) + (k : ℝ))⁻¹) m
      simp only [Nat.cast_zero, add_zero] at h
      rw [← h]
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      rw [show (n : ℝ) + ((k : ℝ) + 1) = (n : ℝ) + (k : ℝ) + 1 by ring]
    rw [htele] at hsumle
    rw [htele2] at hsumle
    have hnn1 : (0 : ℝ) ≤ ((n : ℝ) + (m : ℝ))⁻¹ := by positivity
    have hnn2 : (0 : ℝ) ≤ (1 / 12 : ℝ) := by norm_num
    have hle : (1 / 12 : ℝ) * ((n : ℝ)⁻¹ - ((n : ℝ) + (m : ℝ))⁻¹) ≤
        (1 / 12 : ℝ) * (n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (by linarith) hnn2
    have heq : (1 / 12 : ℝ) * (n : ℝ)⁻¹ = 1 / (12 * (n : ℝ)) := by
      field_simp
    linarith [hsumle, hle, heq.le]
  have hlim : Tendsto (fun m => Real.log (Stirling.stirlingSeq (n + m))) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    have h1 : Tendsto (fun m => Stirling.stirlingSeq (n + m)) atTop
        (𝓝 (Real.sqrt Real.pi)) := by
      apply Stirling.tendsto_stirlingSeq_sqrt_pi.comp
      have h2 := tendsto_add_atTop_nat n
      apply h2.congr
      intro m
      rw [add_comm]
    have hne : Real.sqrt Real.pi ≠ 0 := by
      have h := Real.sqrt_pos.mpr Real.pi_pos
      exact ne_of_gt h
    exact (Real.continuousAt_log hne).tendsto.comp h1
  have hbound : Real.log (Stirling.stirlingSeq n) ≤
      Real.log (Real.sqrt Real.pi) + 1 / (12 * (n : ℝ)) := by
    have hle : Real.log (Stirling.stirlingSeq n) - 1 / (12 * (n : ℝ)) ≤
        Real.log (Real.sqrt Real.pi) :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun m => by
        have h := htel m
        linarith)
    linarith
  have hseqle : Stirling.stirlingSeq n ≤
      Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ))) := by
    have h1 := Real.exp_le_exp.mpr hbound
    rw [Real.exp_log hseqpos, Real.exp_add,
      Real.exp_log (Real.sqrt_pos.mpr Real.pi_pos)] at h1
    exact h1
  have hdenpos : (0 : ℝ) < Real.sqrt (2 * (n : ℝ)) * (((n : ℝ) / Real.exp 1) ^ n) := by
    apply mul_pos
    · rw [Real.sqrt_pos]
      positivity
    · apply pow_pos
      exact div_pos hnR (Real.exp_pos 1)
  have hfact : ((Nat.factorial n : ℕ) : ℝ) =
      Stirling.stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * (((n : ℝ) / Real.exp 1) ^ n)) := by
    rw [Stirling.stirlingSeq, div_mul_cancel₀ _ hdenpos.ne']
  have hsqrt : Real.sqrt (2 * Real.pi * (n : ℝ)) =
      Real.sqrt Real.pi * Real.sqrt (2 * (n : ℝ)) := by
    rw [← Real.sqrt_mul (le_of_lt Real.pi_pos)]
    congr 1
    ring
  rw [hfact, hsqrt]
  calc Stirling.stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * (((n : ℝ) / Real.exp 1) ^ n))
      ≤ (Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ)))) *
          (Real.sqrt (2 * (n : ℝ)) * (((n : ℝ) / Real.exp 1) ^ n)) :=
        mul_le_mul_of_nonneg_right hseqle hdenpos.le
    _ = Real.exp (1 / (12 * (n : ℝ))) * (Real.sqrt Real.pi * Real.sqrt (2 * (n : ℝ))) *
          (((n : ℝ) / Real.exp 1) ^ n) := by ring

theorem auxFactorial600 : ((Nat.factorial 600 : ℕ) : ℝ) ≤ 196 * (223 : ℝ) ^ 600 := by
  have hup := auxStirlingUpper 600 (by norm_num)
  have hexpfac : Real.exp (1 / (12 * ((600 : ℕ) : ℝ))) ≤ 2.8 := by
    have h1 : (1 : ℝ) / (12 * ((600 : ℕ) : ℝ)) ≤ 1 := by norm_num
    have h2 := Real.exp_le_exp.mpr h1
    have h3 : Real.exp (1 : ℝ) < 2.8 := by linarith [Real.exp_one_lt_d9]
    rw [show ((600 : ℕ) : ℝ) = 600 by norm_num] at h2 ⊢
    linarith [h2, h3.le]
  have hsqrtfac : Real.sqrt (2 * Real.pi * ((600 : ℕ) : ℝ)) ≤ 70 := by
    have h1 : Real.sqrt (2 * Real.pi * ((600 : ℕ) : ℝ)) ≤ Real.sqrt ((70 : ℝ) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      rw [show ((600 : ℕ) : ℝ) = 600 by norm_num]
      nlinarith
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 70)] at h1
  have hbasefac : (((600 : ℕ) : ℝ) / Real.exp 1) ^ 600 ≤ (223 : ℝ) ^ 600 := by
    apply pow_le_pow_left₀
    · positivity
    · rw [div_le_iff₀ (Real.exp_pos 1)]
      have h3 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show ((600 : ℕ) : ℝ) = 600 by norm_num]
      nlinarith
  have hnn1 : (0 : ℝ) ≤ Real.exp (1 / (12 * ((600 : ℕ) : ℝ))) := (Real.exp_pos _).le
  have hnn2 : (0 : ℝ) ≤ Real.sqrt (2 * Real.pi * ((600 : ℕ) : ℝ)) := Real.sqrt_nonneg _
  have hnn3 : (0 : ℝ) ≤ (((600 : ℕ) : ℝ) / Real.exp 1) ^ 600 := by positivity
  calc ((Nat.factorial 600 : ℕ) : ℝ)
      ≤ Real.exp (1 / (12 * ((600 : ℕ) : ℝ))) *
          Real.sqrt (2 * Real.pi * ((600 : ℕ) : ℝ)) *
          ((((600 : ℕ) : ℝ) / Real.exp 1) ^ 600) := hup
    _ ≤ 2.8 * 70 * (223 : ℝ) ^ 600 := by
        apply mul_le_mul
        · apply mul_le_mul hexpfac hsqrtfac hnn2 (by linarith [hexpfac, hnn1])
        · exact hbasefac
        · exact hnn3
        · positivity
    _ = 196 * (223 : ℝ) ^ 600 := by ring

set_option maxRecDepth 1000000 in
theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  have hspec := h 4000 (1 / 20) 2 (by norm_num) (by norm_num) (by norm_num)
  have hmu : ((4000 : ℕ) : ℝ) * (1 / 20 : ℝ) = 200 := by norm_num
  rw [hmu] at hspec
  have hexpEq : -((2 : ℝ) ^ 2 * (200 : ℝ)) / 2 = -400 := by norm_num
  rw [hexpEq] at hspec
  have hchoose : ((3401 : ℝ) ^ 600) / ((Nat.factorial 600 : ℕ) : ℝ) ≤
      (Nat.choose 4000 600 : ℝ) := by
    have hh := Nat.pow_le_choose (α := ℝ) 600 4000
    norm_num only [show (4000 + 1 - 600 : ℕ) = 3401 from rfl] at hh
    exact hh
  have hfactpos : (0 : ℝ) < ((Nat.factorial 600 : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos 600
  have hBnn : (0 : ℝ) ≤ (1 / 20 : ℝ) ^ 600 * (19 / 20 : ℝ) ^ 3400 := by positivity
  have hCnn : (0 : ℝ) ≤ (Nat.choose 4000 600 : ℝ) := Nat.cast_nonneg _
  have hterm600 : (3401 : ℝ) ^ 600 * (1 / 20 : ℝ) ^ 600 * (19 / 20 : ℝ) ^ 3400 /
        (196 * (223 : ℝ) ^ 600) ≤ binomProb 4000 (1 / 20) 600 := by
    have h1 : (3401 : ℝ) ^ 600 ≤
        (Nat.choose 4000 600 : ℝ) * ((Nat.factorial 600 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hfactpos] at hchoose
      linarith [hchoose]
    unfold binomProb
    have hsub : (4000 - 600 : ℕ) = 3400 := by norm_num
    rw [hsub]
    have h19 : (1 : ℝ) - 1 / 20 = 19 / 20 := by norm_num
    rw [h19]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 196 * (223 : ℝ) ^ 600)]
    calc (3401 : ℝ) ^ 600 * (1 / 20) ^ 600 * (19 / 20) ^ 3400
        = (3401 : ℝ) ^ 600 * ((1 / 20) ^ 600 * (19 / 20) ^ 3400) := by ring
      _ ≤ ((Nat.choose 4000 600 : ℝ) * ((Nat.factorial 600 : ℕ) : ℝ)) *
            ((1 / 20) ^ 600 * (19 / 20) ^ 3400) :=
          mul_le_mul_of_nonneg_right h1 hBnn
      _ = ((Nat.choose 4000 600 : ℝ) * (1 / 20) ^ 600 * (19 / 20) ^ 3400) *
            ((Nat.factorial 600 : ℕ) : ℝ) := by ring
      _ ≤ ((Nat.choose 4000 600 : ℝ) * (1 / 20) ^ 600 * (19 / 20) ^ 3400) *
            (196 * (223 : ℝ) ^ 600) :=
          mul_le_mul_of_nonneg_left auxFactorial600
            (by positivity)
  have hmem : 600 ∈ (Finset.range (4000 + 1)).filter
      (fun j : ℕ => (2 : ℝ) * (200 : ℝ) ≤ |(j : ℝ) - 200|) := by
    rw [Finset.mem_filter]
    constructor
    · rw [Finset.mem_range]; norm_num
    · norm_num
  have hsumge : binomProb 4000 (1 / 20) 600 ≤
      ∑ j ∈ (Finset.range (4000 + 1)).filter
        (fun j : ℕ => (2 : ℝ) * (200 : ℝ) ≤ |(j : ℝ) - 200|), binomProb 4000 (1 / 20) j := by
    apply Finset.single_le_sum _ hmem
    intro j _
    unfold binomProb
    positivity
  have hnum : (392 : ℝ) * (223 : ℝ) ^ 600 * (20 : ℝ) ^ 4000 * (10 : ℝ) ^ 400 <
      (3401 : ℝ) ^ 600 * (19 : ℝ) ^ 3400 * (27 : ℝ) ^ 400 := by
    have hnat : 392 * 223 ^ 600 * 20 ^ 4000 * 10 ^ 400 <
        3401 ^ 600 * 19 ^ 3400 * 27 ^ 400 := by decide
    exact_mod_cast hnat
  have hfinal : 2 * (10 / 27 : ℝ) ^ 400 <
      (3401 : ℝ) ^ 600 * (1 / 20 : ℝ) ^ 600 * (19 / 20 : ℝ) ^ 3400 /
        (196 * (223 : ℝ) ^ 600) := by
    have hA : (3401 : ℝ) ^ 600 * (1 / 20 : ℝ) ^ 600 * (19 / 20 : ℝ) ^ 3400 =
        ((3401 : ℝ) ^ 600 * (19 : ℝ) ^ 3400) / (20 : ℝ) ^ 4000 := by
      rw [div_pow, div_pow, show (4000 : ℕ) = 600 + 3400 from rfl, pow_add]
      have h20a : ((20 : ℝ) ^ 600) ≠ 0 := by positivity
      have h20b : ((20 : ℝ) ^ 3400) ≠ 0 := by positivity
      field_simp
    rw [hA, lt_div_iff₀ (by positivity : (0 : ℝ) < 196 * (223 : ℝ) ^ 600),
      div_pow (10 : ℝ) 27 400,
      lt_div_iff₀ (by positivity : (0 : ℝ) < (20 : ℝ) ^ 4000)]
    have h27 : ((27 : ℝ) ^ 400) ≠ 0 := by positivity
    field_simp
    convert hnum using 1 <;> ring
  have hexp400 : 2 * Real.exp (-(400 : ℝ)) < 2 * (10 / 27 : ℝ) ^ 400 := by
    have hstep1 : (27 / 10 : ℝ) ^ 400 < (Real.exp 1) ^ 400 := by
      apply pow_lt_pow_left₀
      · linarith [Real.exp_one_gt_d9]
      · norm_num
      · norm_num
    have hstep2 : (Real.exp 1) ^ 400 = Real.exp 400 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hstep3 : Real.exp (-(400 : ℝ)) < (10 / 27 : ℝ) ^ 400 := by
      rw [Real.exp_neg, ← hstep2]
      have h4 : ((Real.exp 1) ^ 400)⁻¹ < ((27 / 10 : ℝ) ^ 400)⁻¹ := by
        rw [inv_lt_inv₀ (by positivity) (by positivity)]
        exact hstep1
      have h5 : ((27 / 10 : ℝ) ^ 400)⁻¹ = (10 / 27 : ℝ) ^ 400 := by
        rw [← inv_pow]
        norm_num
      rw [h5] at h4
      exact h4
    have h6 : (2 : ℝ) * Real.exp (-(400 : ℝ)) < 2 * (10 / 27 : ℝ) ^ 400 :=
      mul_lt_mul_of_pos_left hstep3 (by norm_num)
    exact h6
  have hcontra : 2 * (10 / 27 : ℝ) ^ 400 < 2 * Real.exp (-(400 : ℝ)) := by
    calc 2 * (10 / 27 : ℝ) ^ 400
        < (3401 : ℝ) ^ 600 * (1 / 20 : ℝ) ^ 600 * (19 / 20 : ℝ) ^ 3400 /
            (196 * (223 : ℝ) ^ 600) := hfinal
      _ ≤ binomProb 4000 (1 / 20) 600 := hterm600
      _ ≤ ∑ j ∈ (Finset.range (4000 + 1)).filter
            (fun j : ℕ => (2 : ℝ) * (200 : ℝ) ≤ |(j : ℝ) - 200|),
            binomProb 4000 (1 / 20) j := hsumge
      _ ≤ 2 * Real.exp (-(400 : ℝ)) := hspec
  linarith [hexp400, hcontra]

end Audit.A3330
