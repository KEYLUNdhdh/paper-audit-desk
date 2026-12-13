import Mathlib

set_option autoImplicit false

namespace Audit.A3379

/-- 顶点度数：邻居个数（古典判定下计数）。 -/
noncomputable def degOf {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun u => G.Adj v u)).card

theorem degOf_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    degOf G v = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  unfold degOf
  congr 1
  ext w
  simp

theorem degree_sum_tree {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    (∑ v, degOf T v) = 2 * n - 2 := by
  classical
  have h1 : (∑ v, degOf T v) = ∑ v, T.degree v := by
    apply Finset.sum_congr rfl
    intro v _
    exact degOf_eq_degree T v
  rw [h1, T.sum_degrees_eq_twice_card_edges]
  have h2 := hT.card_edgeFinset
  rw [Fintype.card_fin] at h2
  omega

theorem exists_ne_fin {n : ℕ} (hn : 2 ≤ n) (v : Fin n) : ∃ w : Fin n, w ≠ v := by
  by_contra hcon
  push Not at hcon
  have hcard : (Finset.univ : Finset (Fin n)).card ≤ 1 := by
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {v} := by
      intro w _
      simp [hcon w]
    calc (Finset.univ : Finset (Fin n)).card ≤ ({v} : Finset (Fin n)).card :=
          Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton v
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  omega

theorem degree_pos_of_tree {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) (hn : 2 ≤ n)
    (v : Fin n) : 0 < degOf T v := by
  classical
  obtain ⟨w, hw⟩ := exists_ne_fin hn v
  have hreach := hT.connected.preconnected v w
  have hpos := SimpleGraph.Reachable.degree_pos_left (G := T) (u := v) (v := w)
    (Ne.symm hw) hreach
  rw [degOf_eq_degree]
  exact hpos

/-- 最大度数。 -/
noncomputable def maxDeg {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (fun v => degOf G v)

/-- 树 T(n,Δ) 的脊柱点数：n = (Δ-1)·k - r 形式下取 k 为不小于 n/(Δ-1) 的最小整数。 -/
def spineK (n Δ : ℕ) : ℕ := if Δ ≤ 1 then n else (n + (Δ - 2)) / (Δ - 1)

def leafBlock (n Δ : ℕ) (y : ℕ) : ℕ :=
  let k := spineK n Δ
  let d := Δ - 2
  if d = 0 then k - 1 else if y - k < (k - 1) * d then (y - k) / d else k - 1

def spineAdj (n Δ : ℕ) (x y : ℕ) : Prop :=
  (x < spineK n Δ ∧ y < spineK n Δ ∧ (x + 1 = y ∨ y + 1 = x)) ∨
  (x < spineK n Δ ∧ spineK n Δ ≤ y ∧ y < n ∧ leafBlock n Δ y = x) ∨
  (y < spineK n Δ ∧ spineK n Δ ≤ x ∧ x < n ∧ leafBlock n Δ x = y)

/-- 论文中的极值树 T(n,Δ)：脊柱路径加星叶。 -/
def spineTree (n Δ : ℕ) : SimpleGraph (Fin n) where
  Adj x y := spineAdj n Δ x.val y.val
  symm := by
    constructor
    intro x y h
    rcases h with h | h | h
    · exact Or.inl ⟨h.2.1, h.1, h.2.2.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  loopless := by
    constructor
    intro x h
    rcases h with h | h | h
    · omega
    · omega
    · omega

def edgePairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun xy => xy.1 < xy.2)

def graphProb (n : ℕ) (p : ℝ) (B : Fin n → Fin n → Bool) : ℝ :=
  ∏ xy ∈ edgePairs n, (if B xy.1 xy.2 then p else 1 - p)

def isGraphForm {n : ℕ} (B : Fin n → Fin n → Bool) : Prop :=
  (∀ x y, B x y = B y x) ∧ ∀ x, B x x = false

def containsCopy {m n : ℕ} (F : SimpleGraph (Fin m)) (B : Fin n → Fin n → Bool) : Prop :=
  ∃ φ : Fin m → Fin n, Function.Injective φ ∧
    ∀ x y, F.Adj x y → B (φ x) (φ y) = true

noncomputable def gnProb {n : ℕ} (P : (Fin n → Fin n → Bool) → Prop) (p : ℝ) : ℝ := by
  classical
  exact ∑ B ∈ Finset.univ.filter (fun B => isGraphForm B ∧ P B), graphProb n p B

noncomputable def bipProb {k l : ℕ} (P : (Fin k → Fin l → Bool) → Prop) (p : ℝ) : ℝ := by
  classical
  exact ∑ B ∈ Finset.univ.filter P, ∏ a, ∏ b, (if B a b then p else 1 - p)

def barePathSeq {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) (v : Fin (k + 1) → Fin n) : Prop :=
  Function.Injective v ∧
  (∀ i : Fin k, T.Adj (v i.castSucc) (v i.succ)) ∧
  ∀ i, degOf T (v i) = 2

theorem exp_pow_aux (x : ℝ) (m : ℕ) (hx : 0 ≤ 1 - x) :
    (1 - x) ^ m ≤ Real.exp (-((m : ℝ) * x)) := by
  have h1 : (1 - x) ^ m ≤ (Real.exp (-x)) ^ m :=
    pow_le_pow_left₀ hx (Real.one_sub_le_exp_neg x) m
  rw [← Real.exp_nat_mul] at h1
  have h2 : -((m : ℝ) * x) = (m : ℝ) * (-x) := by ring
  rwa [← h2] at h1

/-- Theorem 1：以必然性极限形式编码的 whp 蕴含。 -/
def claim_1 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε < 1 →
  ∀ (Tseq : ∀ n : ℕ, SimpleGraph (Fin n)) (Δ : ℕ → ℕ) (p : ℕ → ℝ),
    (∀ᶠ n in Filter.atTop, (Tseq n).IsTree ∧ maxDeg (Tseq n) = Δ n ∧
      0 ≤ p n ∧ p n ≤ 1 ∧
      (40 / ε) * (Δ n : ℝ) * Real.log (n : ℝ) + (n : ℝ) ^ ε ≤ (n : ℝ) * p n) →
    Filter.Tendsto (fun n : ℕ => gnProb (fun B : Fin n → Fin n → Bool => containsCopy (Tseq n) B) (p n))
      Filter.atTop (nhds 1)

/-- Theorem 2：极值树不含的 whp 极限形式。 -/
def claim_2 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (Δ : ℕ → ℕ) (p : ℕ → ℝ),
      (Filter.Eventually (fun n : ℕ => (n : ℝ) ^ ε ≤ (Δ n : ℝ) ∧
        (Δ n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) ∧
        p n = δ * (Δ n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ∧ 0 ≤ p n ∧ p n ≤ 1) Filter.atTop) →
      Filter.Tendsto (fun n : ℕ => gnProb (fun B : Fin n → Fin n → Bool => ¬ containsCopy (spineTree n (Δ n)) B) (p n))
        Filter.atTop (nhds 1)

/-- Lemma 2.1：依照印刷版的全称形式。 -/
def claim_3 : Prop :=
  ∀ (k l n : ℕ), 0 < k → 0 < l → 0 < n →
    ∀ T : SimpleGraph (Fin n), T.IsTree →
      (Finset.univ.filter (fun v => degOf T v = 1)).card ≤ l →
      ∃ (m : ℕ) (V : Fin m → Fin (k + 1) → Fin n),
        (∀ j, barePathSeq T k (V j)) ∧
        (∀ (j j' : Fin m) (i i' : Fin (k + 1)), V j i = V j' i' → j = j') ∧
        ((n : ℝ) - (2 * (l : ℝ) - 2) * ((k : ℝ) + 1)) / ((k : ℝ) + 1) ≤ (m : ℝ)

/-- Lemma 2.2：贪心嵌入的 whp 极限形式。 -/
def claim_4 : Prop :=
  ∀ (a : ℝ), 0 < a → a < 1 →
    ∀ (ν : ℕ → ℕ) (Fseq : ∀ n : ℕ, SimpleGraph (Fin (ν n))) (Δ : ℕ → ℕ) (p : ℕ → ℝ),
      (∀ᶠ n in Filter.atTop, (Fseq n).IsTree ∧ maxDeg (Fseq n) = Δ n ∧
        ((ν n : ℕ) : ℝ) = (1 - a) * (n : ℝ) ∧
        3 * (Δ n : ℝ) + 5 * Real.log (n : ℝ) ≤ a * (n : ℝ) * p n ∧
        0 ≤ p n ∧ p n ≤ 1) →
      Filter.Tendsto (fun n : ℕ => gnProb (fun B : Fin n → Fin n → Bool => containsCopy (Fseq n) B) (p n))
        Filter.atTop (nhds 1)

/-- Lemma 2.3：二分随机图星形匹配的 whp 极限形式。 -/
def claim_5 : Prop :=
  ∀ (Δ l k : ℕ → ℕ) (d : ∀ n : ℕ, Fin (k n) → ℕ) (p : ℕ → ℝ),
    (∀ᶠ n in Filter.atTop,
      (∀ i, 0 < d n i ∧ d n i ≤ Δ n) ∧ (∑ i, d n i) = l n ∧ 2 ≤ l n ∧
      2 * (Δ n : ℝ) * Real.log (l n : ℝ) / (l n : ℝ) ≤ p n ∧ 0 ≤ p n ∧ p n ≤ 1) →
    Filter.Tendsto (fun n : ℕ => bipProb (k := k n) (l := l n) (fun B => ∃ w : ∀ i, Fin (d n i) → Fin (l n),
        (∀ i j, B i (w i j) = true) ∧
        ∀ (i i' : Fin (k n)) (j : Fin (d n i)) (j' : Fin (d n i')),
          w i j = w i' j' → i = i') (p n))
      Filter.atTop (nhds 1)

/-- Lemma 2.4：二分端点间不交路径族的 whp 极限形式。 -/
def claim_6 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n0 : ℕ → ℕ) (p : ℕ → ℝ) (S T : ∀ n : ℕ, Fin (n0 n) → Fin ((k + 1) * (n0 n))),
      (∀ᶠ n in Filter.atTop, Function.Injective (S n) ∧ Function.Injective (T n) ∧
        (∀ i j, S n i ≠ T n j) ∧ 2 ≤ n0 n ∧ 0 ≤ p n ∧ p n ≤ 1 ∧
        C * ((Real.log (n0 n : ℝ)) / ((n0 n : ℝ) ^ (k - 1))) ^ ((1 : ℝ) / (k : ℝ)) ≤ p n) →
      Filter.Tendsto
        (fun n : ℕ => gnProb (fun B : Fin ((k + 1) * (n0 n)) → Fin ((k + 1) * (n0 n)) → Bool =>
          ∃ u : Fin (n0 n) → Fin (k + 1) → Fin ((k + 1) * (n0 n)),
          (∀ i, u i 0 = S n i) ∧ (∀ i, u i (Fin.last k) = T n i) ∧
          (∀ i (j : Fin k), B (u i j.castSucc) (u i j.succ) = true) ∧
          (∀ (i i' : Fin (n0 n)) (a a' : Fin (k + 1)), u i a = u i' a' → i = i' ∧ a = a')) (p n))
        Filter.atTop (nhds 1)


def claim_7 : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree → (∑ v, degOf T v) = 2 * n - 2

theorem prove_claim_7 : claim_7 := fun n T hT => degree_sum_tree T hT

def claim_8 : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree → 2 ≤ n →
    (Finset.univ.filter (fun v => 3 ≤ degOf T v)).card + 2 ≤
      (Finset.univ.filter (fun v => degOf T v = 1)).card

def claim_9 : Prop :=
  ∀ (k n m U : ℕ) (V : Fin m → Fin (k + 1) → Fin n),
    (∀ j, Function.Injective (V j)) →
    (∀ (j j' : Fin m) (i i' : Fin (k + 1)), V j i = V j' i' → j = j') →
    (n : ℝ) ≤ (m : ℝ) * ((k : ℝ) + 1) + (U : ℝ) →
    ((n : ℝ) - (U : ℝ)) / ((k : ℝ) + 1) ≤ (m : ℝ)

theorem prove_claim_9 : claim_9 := by
  intro k n m U V hinj hdisj hbound
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hk]
  linarith [hbound]

def claim_10 : Prop :=
  ∀ (a : ℝ) (n : ℕ) (p Δ : ℝ), 0 < a → 1 ≤ n → 0 ≤ Δ →
    3 * Δ + 5 * Real.log (n : ℝ) ≤ a * (n : ℝ) * p →
    Real.exp (-(((a * (n : ℝ) * p - Δ) ^ 2) / (2 * (a * (n : ℝ) * p)))) ≤ 1 / (n : ℝ)

def claim_11 : Prop :=
  ∀ (p pi : ℝ) (d : ℕ), 0 ≤ pi → pi ≤ 1 → (1 - pi) ^ d = 1 - p → p ≤ (d : ℝ) * pi

theorem prove_claim_11 : claim_11 := by
  intro p pi d hpi0 hpi1 h
  have hb := one_add_mul_le_pow (a := -pi) (by linarith) d
  rw [show (1 + (-pi)) = 1 - pi by ring, h] at hb
  linarith

def claim_12 : Prop :=
  ∀ (p pi Δ d : ℝ), 0 ≤ p → 0 < d → d ≤ Δ → p ≤ d * pi → p / Δ ≤ pi

theorem prove_claim_12 : claim_12 := by
  intro p pi Δ d hp hd hdΔ hpd
  have hΔpos : 0 < Δ := lt_of_lt_of_le hd hdΔ
  have hpi : 0 ≤ pi := by
    by_contra hc
    have hc' : pi < 0 := lt_of_not_ge hc
    have hneg := mul_neg_of_pos_of_neg hd hc'
    linarith
  have hΔpi : p ≤ Δ * pi := le_trans hpd (mul_le_mul_of_nonneg_right hdΔ hpi)
  rw [div_le_iff₀ hΔpos]
  linarith [hΔpi]

def claim_13 : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 → p / 2 ≤ 1 - Real.sqrt (1 - p)

theorem prove_claim_13 : claim_13 := by
  intro p hp0 hp1
  have h1 : Real.sqrt (1 - p) ≤ Real.sqrt ((1 - p / 2) ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p / 2)])
  rw [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 1 - p / 2)] at h1
  linarith

def claim_15 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    (2 / ε ≤ (⌈2 / ε⌉₊ : ℝ)) ∧ (1 : ℝ) / (⌈2 / ε⌉₊ : ℝ) < ε

theorem prove_claim_15 : claim_15 := by
  intro ε hε0 hε1
  refine ⟨Nat.le_ceil _, ?_⟩
  have hK := Nat.le_ceil (2 / ε)
  have hKpos : (0 : ℝ) < (⌈2 / ε⌉₊ : ℝ) := lt_of_lt_of_le (by positivity) hK
  rw [div_lt_iff₀ hKpos]
  have h3 : ε * (2 / ε) ≤ ε * (⌈2 / ε⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hK hε0.le
  have h4 : ε * (2 / ε) = 2 := by field_simp
  linarith

def claim_16 : Prop :=
  ∀ (x : ℝ) (m : ℕ), 0 ≤ 1 - x → (1 - x) ^ m ≤ Real.exp (-((m : ℝ) * x))

theorem prove_claim_16 : claim_16 := fun x m hx => exp_pow_aux x m hx

def claim_17 : Prop :=
  ∀ (p : ℝ) (k n : ℕ), 0 ≤ p → p ≤ 1 →
    (1 - (1 - p) ^ k) ^ (n - k) ≤ Real.exp (-(((n - k : ℕ) : ℝ) * (1 - p) ^ k))

theorem prove_claim_17 : claim_17 := by
  intro p k n hp0 hp1
  have hy : (0 : ℝ) ≤ 1 - (1 - p) ^ k := by
    have h1 : (1 - p) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  exact exp_pow_aux ((1 - p) ^ k) (n - k) hy
def claim_14 : Prop :=
  ∀ (ε p Δ : ℝ) (n : ℕ), 0 < ε → ε < 1 → 0 ≤ Δ → 1 ≤ n →
    (40 / ε) * Δ * Real.log (n : ℝ) + (n : ℝ) ^ ε ≤ (n : ℝ) * p →
    2 * Δ * Real.log ((ε / 10) * (n : ℝ)) / ((ε / 10) * (n : ℝ)) ≤ p / 2

theorem prove_claim_14 : claim_14 := by
  intro ε p Δ n hε0 hε1 hΔ hn hcond
  have hnR : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hδpos : (0 : ℝ) < ε / 10 := by linarith
  have hlogmono : Real.log ((ε / 10) * (n : ℝ)) ≤ Real.log (n : ℝ) := by
    apply Real.log_le_log (by positivity)
    have h1 : (ε / 10) * (n : ℝ) ≤ 1 * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hnR.le
    simpa using h1
  have hrpow : 0 ≤ (n : ℝ) ^ ε := Real.rpow_nonneg hnR.le _
  have hmain : (40 / ε) * Δ * Real.log (n : ℝ) ≤ (n : ℝ) * p := by
    linarith [hcond, hrpow]
  have hden : (0 : ℝ) < (ε / 10) * (n : ℝ) := by positivity
  calc 2 * Δ * Real.log ((ε / 10) * (n : ℝ)) / ((ε / 10) * (n : ℝ))
      ≤ 2 * Δ * Real.log (n : ℝ) / ((ε / 10) * (n : ℝ)) := by
        have hnum : 2 * Δ * Real.log ((ε / 10) * (n : ℝ)) ≤ 2 * Δ * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlogmono (by linarith)
        exact div_le_div_of_nonneg_right hnum hden.le
    _ = (20 / ε) * Δ * Real.log (n : ℝ) / (n : ℝ) := by
        field_simp
        ring
    _ ≤ p / 2 := by
        rw [div_le_iff₀ hnR]
        have h2 : (20 / ε) * Δ * Real.log (n : ℝ) =
            ((40 / ε) * Δ * Real.log (n : ℝ)) / 2 := by
          field_simp
          ring
        rw [h2]
        linarith [hmain]

def claim_18 : Prop :=
  ∀ (δ Δ p : ℝ) (n k : ℕ), 0 < δ → 1 ≤ n → 1 < Δ →
    (n : ℝ) / (Δ - 1) ≤ (k : ℝ) → p = δ * Δ * Real.log (n : ℝ) / (n : ℝ) →
    δ * Real.log (n : ℝ) ≤ p * (k : ℝ)

theorem prove_claim_18 : claim_18 := by
  intro δ Δ p n k hδ hn hΔ hk hp
  have hnR : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hlognn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hΔ1 : (1 : ℝ) ≤ Δ / (Δ - 1) := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < Δ - 1)]
    linarith
  have hpnn : 0 ≤ p := by
    rw [hp]
    apply div_nonneg _ hnR.le
    exact mul_nonneg (mul_nonneg hδ.le (by linarith)) hlognn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hΔ0 : Δ - 1 ≠ 0 := by linarith
  calc δ * Real.log (n : ℝ) ≤ δ * Real.log (n : ℝ) * (Δ / (Δ - 1)) := by
        have h := mul_le_mul_of_nonneg_left hΔ1 (mul_nonneg hδ.le hlognn)
        simpa using h
    _ = p * ((n : ℝ) / (Δ - 1)) := by
        rw [hp]
        field_simp [hn0, hΔ0]
    _ ≤ p * (k : ℝ) := mul_le_mul_of_nonneg_left hk hpnn

def claim_19 : Prop :=
  ∀ (N : ℕ) (p : ℝ), (∑ t : Finset (Fin N), p ^ t.card * (1 - p) ^ (N - t.card)) = 1

theorem prove_claim_19 : claim_19 := by
  intro N p
  have h := Finset.prod_add (fun _ : Fin N => p) (fun _ : Fin N => (1 - p)) Finset.univ
  rw [Finset.powerset_univ] at h
  have hterm : ∀ t : Finset (Fin N),
      (∏ i ∈ t, p) * (∏ i ∈ Finset.univ \ t, (1 - p)) =
        p ^ t.card * (1 - p) ^ (N - t.card) := by
    intro t
    rw [Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun t _ => hterm t)] at h
  rw [← h]
  simp

def claim_20 : Prop :=
  ∀ (n k : ℕ), 0 < k → k ≤ n →
    ((n.choose k : ℕ) : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k

theorem prove_claim_20 : claim_20 := by
  intro n k hk hkn
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : ((n.choose k : ℕ) : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
    have h := Nat.choose_le_pow_div (α := ℝ) k n
    push_cast at h
    exact h
  have h2 : ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
    have hs := Stirling.le_factorial_stirling k
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (k : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have hpi := Real.pi_gt_three
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hpos : (0 : ℝ) ≤ ((k : ℝ) / Real.exp 1) ^ k := by positivity
    calc ((k : ℝ) / Real.exp 1) ^ k = 1 * ((k : ℝ) / Real.exp 1) ^ k := (one_mul _).symm
      _ ≤ Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k :=
          mul_le_mul_of_nonneg_right hsqrt hpos
      _ ≤ (k.factorial : ℝ) := hs
  calc ((n.choose k : ℕ) : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := h1
    _ ≤ (n : ℝ) ^ k / ((k : ℝ) / Real.exp 1) ^ k :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
        rw [div_pow, div_pow, mul_pow]
        field_simp
theorem prove_claim_10 : claim_10 := by
  intro a n p Δ ha hn hΔ hcond
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hlognn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR1
  set μ : ℝ := a * (n : ℝ) * p with hμdef
  have hμge : 5 * Real.log (n : ℝ) ≤ μ := by linarith [hcond, hΔ]
  by_cases hμ0 : μ = 0
  · have hlog0 : Real.log (n : ℝ) = 0 := by linarith [hμge, hlognn, hμ0]
    have hΔ0 : Δ = 0 := by linarith [hcond, hlog0, hμ0, hΔ]
    have hn_eq : n = 1 := by
      have h := Real.log_eq_zero.mp hlog0
      rcases h with h | h | h
      · exact absurd h (ne_of_gt hnR)
      · exact_mod_cast h
      · have hnn : (0 : ℝ) ≤ (n : ℝ) := hnR.le
        linarith
    rw [hn_eq]
    simp [hμ0, hΔ0]
  · have hμpos : 0 < μ := by
      have h1 : (0 : ℝ) ≤ μ := le_trans (by linarith [hlognn] :
        (0 : ℝ) ≤ 5 * Real.log (n : ℝ)) hμge
      exact lt_of_le_of_ne h1 (Ne.symm hμ0)
    have hexp : (10 / 9) * Real.log (n : ℝ) ≤ ((μ - Δ) ^ 2) / (2 * μ) := by
      have hΔle3 : Δ ≤ μ / 3 := by linarith [hcond, hlognn]
      have h1 : (2 * μ / 3) ≤ μ - Δ := by linarith
      have h2 : (2 * μ / 3) ^ 2 ≤ (μ - Δ) ^ 2 :=
        pow_le_pow_left₀ (by linarith [hμpos]) h1 2
      rw [le_div_iff₀ (by linarith [hμpos] : (0 : ℝ) < 2 * μ)]
      have h3 : (10 / 9) * Real.log (n : ℝ) * (2 * μ) ≤ (2 * μ / 3) ^ 2 := by
        have h4 : (0 : ℝ) ≤ (μ - 5 * Real.log (n : ℝ)) * μ :=
          mul_nonneg (by linarith [hμge]) hμpos.le
        nlinarith [h4]
      linarith [h2, h3]
    calc Real.exp (-(((μ - Δ) ^ 2) / (2 * μ)))
        ≤ Real.exp (-((10 / 9) * Real.log (n : ℝ))) := by
          rw [Real.exp_le_exp]
          linarith [hexp]
      _ = (n : ℝ) ^ ((-10 / 9) : ℝ) := by
          rw [Real.rpow_def_of_pos hnR]
          congr 1
          ring
      _ ≤ (n : ℝ) ^ ((-1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hnR1 (by norm_num)
      _ = 1 / (n : ℝ) := by rw [Real.rpow_neg_one, one_div]

theorem prove_claim_8 : claim_8 := by
  intro n T hT hn
  have hsum : (∑ v, degOf T v) = 2 * n - 2 := degree_sum_tree T hT
  have hclass : ∀ v : Fin n, degOf T v = 1 ∨ degOf T v = 2 ∨ 3 ≤ degOf T v := by
    intro v
    have hpos := degree_pos_of_tree T hT hn v
    omega
  have hunion : (Finset.univ.filter (fun v => degOf T v = 1)) ∪
        (Finset.univ.filter (fun v => degOf T v = 2)) ∪
        (Finset.univ.filter (fun v => 3 ≤ degOf T v)) = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => by have hv := hclass v; tauto⟩
  have hd12 : Disjoint (Finset.univ.filter (fun v => degOf T v = 1))
      (Finset.univ.filter (fun v => degOf T v = 2)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have e1 := (Finset.mem_filter.mp hv1).2
    have e2 := (Finset.mem_filter.mp hv2).2
    omega
  have hd13 : Disjoint (Finset.univ.filter (fun v => degOf T v = 1))
      (Finset.univ.filter (fun v => 3 ≤ degOf T v)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have e1 := (Finset.mem_filter.mp hv1).2
    have e2 := (Finset.mem_filter.mp hv2).2
    omega
  have hd23 : Disjoint (Finset.univ.filter (fun v => degOf T v = 2))
      (Finset.univ.filter (fun v => 3 ≤ degOf T v)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have e1 := (Finset.mem_filter.mp hv1).2
    have e2 := (Finset.mem_filter.mp hv2).2
    omega
  have hd123 : Disjoint ((Finset.univ.filter (fun v => degOf T v = 1)) ∪
      (Finset.univ.filter (fun v => degOf T v = 2)))
      (Finset.univ.filter (fun v => 3 ≤ degOf T v)) :=
    Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
  have hcard : (Finset.univ.filter (fun v => degOf T v = 1)).card +
      (Finset.univ.filter (fun v => degOf T v = 2)).card +
      (Finset.univ.filter (fun v => 3 ≤ degOf T v)).card = n := by
    have h := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
      Finset.card_univ, Fintype.card_fin] at h
    omega
  have hsumge : (Finset.univ.filter (fun v => degOf T v = 1)).card +
      2 * (Finset.univ.filter (fun v => degOf T v = 2)).card +
      3 * (Finset.univ.filter (fun v => 3 ≤ degOf T v)).card ≤
      ∑ v, degOf T v := by
    have hpart : (∑ v, degOf T v) =
        (∑ v ∈ Finset.univ.filter (fun v => degOf T v = 1), degOf T v) +
        (∑ v ∈ Finset.univ.filter (fun v => degOf T v = 2), degOf T v) +
        (∑ v ∈ Finset.univ.filter (fun v => 3 ≤ degOf T v), degOf T v) := by
      conv_lhs => rw [← hunion]
      rw [Finset.sum_union hd123, Finset.sum_union hd12]
    have h1 : (Finset.univ.filter (fun v => degOf T v = 1)).card ≤
        ∑ v ∈ Finset.univ.filter (fun v => degOf T v = 1), degOf T v := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_le_sum
      intro v hv
      have e := (Finset.mem_filter.mp hv).2
      omega
    have h2 : 2 * (Finset.univ.filter (fun v => degOf T v = 2)).card ≤
        ∑ v ∈ Finset.univ.filter (fun v => degOf T v = 2), degOf T v := by
      have hle : (∑ v ∈ Finset.univ.filter (fun v => degOf T v = 2), 2) ≤
          ∑ v ∈ Finset.univ.filter (fun v => degOf T v = 2), degOf T v := by
        apply Finset.sum_le_sum
        intro v hv
        have e := (Finset.mem_filter.mp hv).2
        omega
      simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hle
    have h3 : 3 * (Finset.univ.filter (fun v => 3 ≤ degOf T v)).card ≤
        ∑ v ∈ Finset.univ.filter (fun v => 3 ≤ degOf T v), degOf T v := by
      have hle : (∑ v ∈ Finset.univ.filter (fun v => 3 ≤ degOf T v), 3) ≤
          ∑ v ∈ Finset.univ.filter (fun v => 3 ≤ degOf T v), degOf T v := by
        apply Finset.sum_le_sum
        intro v hv
        exact (Finset.mem_filter.mp hv).2
      simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hle
    linarith [hpart, h1, h2, h3]
  omega

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have htree : (⊥ : SimpleGraph (Fin 1)).IsTree :=
    ⟨⟨fun u v => by rw [Subsingleton.elim u v]⟩, SimpleGraph.isAcyclic_bot⟩
  have hleaves : (Finset.univ.filter
      (fun v => degOf (⊥ : SimpleGraph (Fin 1)) v = 1)).card ≤ 1 := by
    have h0 : ∀ v : Fin 1, degOf (⊥ : SimpleGraph (Fin 1)) v = 0 := by
      intro v
      unfold degOf
      simp
    simp [h0]
  obtain ⟨m, V, hbare, hdisj, hm⟩ :=
    h 1 1 1 one_pos one_pos one_pos ⊥ htree hleaves
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hm
      norm_num at hm
    · exact h0
  let j : Fin m := ⟨0, hmpos⟩
  obtain ⟨hinj, hadj, hdeg⟩ := hbare j
  have hne : (0 : Fin (1 + 1)) ≠ 1 := by decide
  have heq : V j 0 = V j 1 := Subsingleton.elim _ _
  exact hinj.ne hne heq

def claim_21 : Prop :=
  ∀ (k l n : ℕ), 0 < k → 0 < l → 2 ≤ n →
    ∀ T : SimpleGraph (Fin n), T.IsTree →
      (Finset.univ.filter (fun v => degOf T v = 1)).card ≤ l →
      ∃ (m : ℕ) (V : Fin m → Fin (k + 1) → Fin n),
        (∀ j, barePathSeq T k (V j)) ∧
        (∀ (j j' : Fin m) (i i' : Fin (k + 1)), V j i = V j' i' → j = j') ∧
        ((n : ℝ) - (2 * (l : ℝ) - 2) * ((k : ℝ) + 1)) / ((k : ℝ) + 1) ≤ (m : ℝ)

end Audit.A3379
