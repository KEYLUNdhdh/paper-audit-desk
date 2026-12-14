import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3594

open Filter
open scoped Topology

/-- Kneser 图的顶点集：\(n\) 元集的 \(r\) 元子集族。 -/
def kneserVerts (n r : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.powersetCard r

/-- Kneser 图的边集：顶点族中两两不交的二元子族。 -/
def kneserEdges (n r : ℕ) : Finset (Finset (Finset (Fin n))) :=
  ((kneserVerts n r).powersetCard 2).filter (fun e => ∃ s ∈ e, ∃ t ∈ e, s ≠ t ∧ Disjoint s t)

/-- 族 \(A\) 在边集 \(S\) 的随机子图里独立（无边两端都在 \(A\) 内）。 -/
def indepIn {n : ℕ} (A : Finset (Finset (Fin n))) (S : Finset (Finset (Finset (Fin n)))) : Prop :=
  ∀ e ∈ S, ¬ e ⊆ A

/-- 随机子图的独立数：独立族最大基数。 -/
noncomputable def kneserAlpha (n r : ℕ) (S : Finset (Finset (Finset (Fin n)))) : ℕ := by
  classical
  exact ((kneserVerts n r).powerset).sup (fun A => if indepIn A S then A.card else 0)

/-- 星族：所有含固定中心元的 \(r\) 元集。 -/
def isStarFam (n r : ℕ) (A : Finset (Finset (Fin n))) : Prop :=
  ∃ x : Fin n, A = (kneserVerts n r).filter (fun s => x ∈ s)

/-- 临界概率：\(p_c(n,r)\)。 -/
noncomputable def pcFun (n r : ℕ) : ℝ :=
  (((r : ℝ) + 1) * Real.log (n : ℝ) - (r : ℝ) * Real.log (r : ℝ)) / (((n - 1).choose (r - 1) : ℕ) : ℝ)

/-- 独立数等于 \(m\) 的概率（对全部保留边子集按 \(p\) 加权求和）。 -/
noncomputable def probAlphaEq (n r : ℕ) (p : ℝ) (m : ℕ) : ℝ :=
  ∑ S ∈ (kneserEdges n r).powerset,
    if kneserAlpha n r S = m then p ^ S.card * (1 - p) ^ ((kneserEdges n r).card - S.card) else 0

/-- 全部最大独立集都是星族的概率。 -/
noncomputable def probAllStars (n r : ℕ) (p : ℝ) (m : ℕ) : ℝ := by
  classical
  exact ∑ S ∈ (kneserEdges n r).powerset,
    if kneserAlpha n r S = m ∧
        ∀ A ∈ (kneserVerts n r).powerset, indepIn A S → A.card = m → isStarFam n r A
    then p ^ S.card * (1 - p) ^ ((kneserEdges n r).card - S.card) else 0

/-- Theorem 1.2（主定理）：Kneser 图随机删边后独立数的尖锐阈值。 -/
def claim_1 : Prop :=
  ∀ (ε : ℝ) (rseq : ℕ → ℕ) (pseq : ℕ → ℝ), 0 < ε →
    (∀ᶠ n in atTop, 2 ≤ rseq n) →
    Asymptotics.IsLittleO atTop (fun n => ((rseq n : ℕ) : ℝ)) (fun n => ((n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) →
    (∀ n, pseq n ∈ Set.Icc (0 : ℝ) 1) →
    ((∀ᶠ n in atTop, (1 + ε) * pcFun n (rseq n) ≤ pseq n) →
      Tendsto (fun n => probAlphaEq n (rseq n) (pseq n) ((n - 1).choose ((rseq n) - 1))) atTop (𝓝 1)) ∧
    ((∀ᶠ n in atTop, pseq n ≤ (1 - ε) * pcFun n (rseq n)) →
      Tendsto (fun n => probAlphaEq n (rseq n) (pseq n) ((n - 1).choose ((rseq n) - 1))) atTop (𝓝 0)) ∧
    ((∀ᶠ n in atTop, (1 + ε) * pcFun n (rseq n) ≤ pseq n) →
      Tendsto (fun n => probAllStars n (rseq n) (pseq n) ((n - 1).choose ((rseq n) - 1))) atTop (𝓝 1))

/-- Proposition 2.1：诱导边数的下界（计数形式，避免自然数减法截断）。 -/
def claim_2 : Prop :=
  ∀ (n r : ℕ) (A : Finset (Finset (Fin n))), A ⊆ kneserVerts n r →
    A.card.choose 2 ≤
      ((A.powersetCard 2).filter (fun e => ∃ s ∈ e, ∃ t ∈ e, s ≠ t ∧ Disjoint s t)).card +
      ∑ x : Fin n, ((A.filter (fun s => x ∈ s)).card).choose 2

/-- Proposition 2.2：Stirling 公式双侧界（\(n\) 为正整数，照本文自然数约定）。 -/
def claim_3 : Prop :=
  ∀ n : ℕ, 0 < n →
    Real.sqrt (2 * Real.pi * (n : ℝ)) * (((n : ℝ) / Real.exp 1) ^ n) ≤ ((Nat.factorial n : ℕ) : ℝ) ∧
    ((Nat.factorial n : ℕ) : ℝ) ≤
      Real.exp (1 / (12 * (n : ℝ))) * Real.sqrt (2 * Real.pi * (n : ℝ)) * (((n : ℝ) / Real.exp 1) ^ n)

/-- Proposition 2.3 照印刷版（对全部正整数 \(n,r\)，无 \(r≤n\) 限定）。 -/
def claim_4 : Prop :=
  ∀ n r : ℕ,
    (((n : ℝ) / (r : ℝ)) ^ r ≤ ((n.choose r : ℕ) : ℝ)) ∧
    (((n.choose r : ℕ) : ℝ) ≤ ((n : ℝ) ^ r) / ((Nat.factorial r : ℕ) : ℝ)) ∧
    ((((n : ℝ) ^ r) / ((Nat.factorial r : ℕ) : ℝ)) ≤ (((Real.exp 1 * (n : ℝ)) / (r : ℝ)) ^ r))

/-- Proposition 2.3 本意（补 \(r≤n\)，参数在通常组合区间内）。 -/
def claim_5 : Prop :=
  ∀ n r : ℕ, 0 < r → r ≤ n →
    (((n : ℝ) / (r : ℝ)) ^ r ≤ ((n.choose r : ℕ) : ℝ)) ∧
    (((n.choose r : ℕ) : ℝ) ≤ ((n : ℝ) ^ r) / ((Nat.factorial r : ℕ) : ℝ)) ∧
    ((((n : ℝ) ^ r) / ((Nat.factorial r : ℕ) : ℝ)) ≤ (((Real.exp 1 * (n : ℝ)) / (r : ℝ)) ^ r))

/-- Proposition 2.4：指数函数的初等界。 -/
def claim_6 : Prop :=
  ∀ x : ℝ, |x| ≤ 1 / 2 → Real.exp (x - x ^ 2) ≤ 1 + x ∧ 1 + x ≤ Real.exp x

/-- Proposition 2.5：星数与小量 \(M\) 之差的渐近小量结论。 -/
def claim_7 : Prop :=
  ∀ rseq : ℕ → ℕ,
    Asymptotics.IsLittleO atTop (fun n => ((rseq n : ℕ) : ℝ)) (fun n => ((n : ℕ) : ℝ) ^ (1 / 2 : ℝ)) →
    (Asymptotics.IsLittleO atTop
      (fun n => (((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ) - (((n - (rseq n) - 1).choose ((rseq n) - 1) : ℕ) : ℝ))
      (fun n => (((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ))) ∧
    (Asymptotics.IsLittleO atTop (fun n => ((rseq n : ℕ) : ℝ)) (fun n => ((n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) →
      Asymptotics.IsLittleO atTop
        (fun n => (((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ) - (((n - (rseq n) - 1).choose ((rseq n) - 1) : ℕ) : ℝ))
        (fun n => (((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ) / ((rseq n : ℕ) : ℝ)))

/-- 证明步：有限概率总和为 \(1\)（\(p\) 的二项加权归一化）。 -/
def claim_8 : Prop :=
  ∀ (α : Type) [DecidableEq α] (E : Finset α) (p : ℝ),
    ∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ (E.card - S.card) = 1

/-- 证明步：计数版 Markov 界（正权下事件概率不超过期望）。 -/
def claim_9 : Prop :=
  ∀ (β : Type) (w : β → ℝ), (∀ S, 0 ≤ w S) → ∀ (Y : β → ℕ) (U : Finset β),
    ∑ S ∈ U.filter (fun S => 0 < Y S), w S ≤ ∑ S ∈ U, w S * ((Y S : ℕ) : ℝ)

/-- 证明步：与给定 \(r\) 元集不交且含中心元的 \(r\) 元集计数。 -/
def claim_10 : Prop :=
  ∀ (n r : ℕ) (x : Fin n) (A : Finset (Fin n)), 0 < r → A.card = r → x ∉ A →
    ((kneserVerts n r).filter (fun B => x ∈ B ∧ Disjoint A B)).card = (n - r - 1).choose (r - 1)

/-- 证明步：Proposition 2.5 证明中的望远镜恒等式。 -/
def claim_11 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → r + 1 ≤ n →
    (∑ j ∈ Finset.range r, (((n - j - 2).choose (r - 2) : ℕ) : ℤ)) =
      (((n - 1).choose (r - 1) : ℕ) : ℤ) - (((n - r - 1).choose (r - 1) : ℕ) : ℤ)

/-- 证明步：星数差的有限上界（望远镜和逐项估计）。 -/
def claim_12 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → r + 1 ≤ n →
    (((n - 1).choose (r - 1) : ℕ) : ℤ) - (((n - r - 1).choose (r - 1) : ℕ) : ℤ) ≤
      (r : ℤ) * (((n - 2).choose (r - 2) : ℕ) : ℤ)

/-- 证明步：二项系数的吸收恒等式。 -/
def claim_13 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → r ≤ n →
    (n - 1) * ((n - 2).choose (r - 2)) = (r - 1) * ((n - 1).choose (r - 1))

/-- 证明步：阶乘下界 \((r/e)^r ≤ r!\)（由 Stirling 下界得）。 -/
def claim_14 : Prop :=
  ∀ r : ℕ, 1 ≤ r → (((r : ℝ) / Real.exp 1) ^ r) ≤ ((Nat.factorial r : ℕ) : ℝ)

/-- 证明步：Lemma 3.1 证明中补集上权重平方和的估计。 -/
def claim_15 : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℝ), (∀ x, 0 ≤ α x) → ∀ (D : Finset (Fin n)) (β : ℝ),
    (∀ x ∉ D, α x ≤ β) →
    ∑ x ∈ Finset.univ \ D, (α x) ^ 2 ≤ β * ∑ x ∈ Finset.univ \ D, α x

/-- 证明步：双计数 \(∑_x |A_x| = r|A|\)。 -/
def claim_16 : Prop :=
  ∀ (n r : ℕ) (A : Finset (Finset (Fin n))), (∀ s ∈ A, s.card = r) →
    ∑ x : Fin n, (A.filter (fun s => x ∈ s)).card = r * A.card
theorem prove_claim_2 : claim_2 := by
  intro n r A hA
  have hsub : (A.powersetCard 2).filter (fun e => ¬ (∃ s ∈ e, ∃ t ∈ e, s ≠ t ∧ Disjoint s t)) ⊆
      Finset.univ.biUnion (fun x => (A.filter (fun s => x ∈ s)).powersetCard 2) := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨he2, hnot⟩ := he
    rw [Finset.mem_powersetCard] at he2
    obtain ⟨hesub, hecard⟩ := he2
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hecard
    have haA : a ∈ A := hesub (by rw [heq]; simp)
    have hbA : b ∈ A := hesub (by rw [heq]; simp)
    have hnd : ¬ Disjoint a b := by
      intro hd
      exact hnot ⟨a, by rw [heq]; simp, b, by rw [heq]; simp, hab, hd⟩
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨x, hxa, hxb⟩ := hnd
    rw [Finset.mem_biUnion]
    refine ⟨x, Finset.mem_univ x, Finset.mem_powersetCard.mpr ⟨?_, hecard⟩⟩
    intro s hs
    rw [heq] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨haA, hxa⟩
    · exact Finset.mem_filter.mpr ⟨hbA, hxb⟩
  have hRest : ((A.powersetCard 2).filter (fun e => ¬ (∃ s ∈ e, ∃ t ∈ e, s ≠ t ∧ Disjoint s t))).card ≤
      ∑ x : Fin n, ((A.filter (fun s => x ∈ s)).card).choose 2 := by
    calc ((A.powersetCard 2).filter (fun e => ¬ (∃ s ∈ e, ∃ t ∈ e, s ≠ t ∧ Disjoint s t))).card
        ≤ (Finset.univ.biUnion (fun x => (A.filter (fun s => x ∈ s)).powersetCard 2)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ x : Fin n, ((A.filter (fun s => x ∈ s)).powersetCard 2).card := Finset.card_biUnion_le
      _ = ∑ x : Fin n, ((A.filter (fun s => x ∈ s)).card).choose 2 :=
          Finset.sum_congr rfl (fun x _ => Finset.card_powersetCard 2 _)
  have hcard : ((A.powersetCard 2).filter (fun e => ∃ s ∈ e, ∃ t ∈ e, s ≠ t ∧ Disjoint s t)).card +
      ((A.powersetCard 2).filter (fun e => ¬ (∃ s ∈ e, ∃ t ∈ e, s ≠ t ∧ Disjoint s t))).card =
      (A.powersetCard 2).card :=
    Finset.card_filter_add_card_filter_not _
  have hpairs : (A.powersetCard 2).card = A.card.choose 2 := Finset.card_powersetCard 2 A
  omega

theorem prove_claim_10 : claim_10 := by
  intro n r x A hr hAcard hxA
  have hcardD : (Finset.univ \ insert x A).card = n - r - 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem hxA, hAcard]
    omega
  have hbij : ((kneserVerts n r).filter (fun B => x ∈ B ∧ Disjoint A B)).card =
      ((Finset.univ \ insert x A).powersetCard (r - 1)).card := by
    apply Finset.card_bij (fun B _ => B.erase x)
    · intro B hB
      rw [Finset.mem_filter] at hB
      obtain ⟨hBv, hxB, hdisj⟩ := hB
      rw [kneserVerts, Finset.mem_powersetCard] at hBv
      obtain ⟨-, hBcard⟩ := hBv
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro y hy
        rw [Finset.mem_erase] at hy
        obtain ⟨hyx, hyB⟩ := hy
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ y, fun hmem => ?_⟩
        rw [Finset.mem_insert] at hmem
        rcases hmem with rfl | hyA
        · exact hyx rfl
        · exact (Finset.disjoint_right.mp hdisj) hyB hyA
      · rw [Finset.card_erase_of_mem hxB, hBcard]
    · intro B1 hB1 B2 hB2 heq
      rw [Finset.mem_filter] at hB1 hB2
      ext y
      by_cases hy : y = x
      · subst hy
        exact ⟨fun _ => hB2.2.1, fun _ => hB1.2.1⟩
      · have h1 : y ∈ B1 ↔ y ∈ B1.erase x :=
          ⟨fun h => Finset.mem_erase.mpr ⟨hy, h⟩, fun h => (Finset.mem_erase.mp h).2⟩
        have h2 : y ∈ B2 ↔ y ∈ B2.erase x :=
          ⟨fun h => Finset.mem_erase.mpr ⟨hy, h⟩, fun h => (Finset.mem_erase.mp h).2⟩
        rw [h1, h2, heq]
    · intro C hC
      rw [Finset.mem_powersetCard] at hC
      obtain ⟨hCsub, hCcard⟩ := hC
      have hxC : x ∉ C := by
        intro hxmem
        have hmem := hCsub hxmem
        rw [Finset.mem_sdiff] at hmem
        exact hmem.2 (Finset.mem_insert_self x A)
      refine ⟨insert x C, ?_, Finset.erase_insert hxC⟩
      rw [Finset.mem_filter]
      refine ⟨?_, Finset.mem_insert_self x C, ?_⟩
      · rw [kneserVerts, Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_insert_of_notMem hxC, hCcard]
        omega
      · rw [Finset.disjoint_insert_right]
        refine ⟨hxA, ?_⟩
        rw [Finset.disjoint_left]
        intro a haA haC
        have hmem := hCsub haC
        rw [Finset.mem_sdiff] at hmem
        exact hmem.2 (Finset.mem_insert_of_mem haA)
  rw [hbij, Finset.card_powersetCard, hcardD]

theorem prove_claim_8 : claim_8 := by
  intro α inst E p
  induction E using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT hT2
      rw [Finset.mem_powerset] at hT
      rw [Finset.mem_image] at hT2
      obtain ⟨U, -, hU⟩ := hT2
      have haT : a ∈ T := by
        rw [← hU]
        exact Finset.mem_insert_self a U
      exact ha (hT haT)
    have hinj : ∀ S ∈ s.powerset, ∀ T ∈ s.powerset, insert a S = insert a T → S = T := by
      intro S hS T hT hEq
      rw [Finset.mem_powerset] at hS hT
      ext y
      constructor
      · intro hy
        have hy2 : y ∈ insert a T := by
          rw [← hEq]
          exact Finset.mem_insert_of_mem hy
        rw [Finset.mem_insert] at hy2
        rcases hy2 with rfl | h
        · exact absurd (hS hy) ha
        · exact h
      · intro hy
        have hy2 : y ∈ insert a S := by
          rw [hEq]
          exact Finset.mem_insert_of_mem hy
        rw [Finset.mem_insert] at hy2
        rcases hy2 with rfl | h
        · exact absurd (hT hy) ha
        · exact h
    have h1 : ∀ S ∈ s.powerset, p ^ S.card * (1 - p) ^ (s.card + 1 - S.card) =
        (1 - p) * (p ^ S.card * (1 - p) ^ (s.card - S.card)) := by
      intro S hS
      rw [Finset.mem_powerset] at hS
      have hk : S.card ≤ s.card := Finset.card_le_card hS
      have hexp : s.card + 1 - S.card = (s.card - S.card) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have h2 : ∀ S ∈ s.powerset,
        p ^ (insert a S).card * (1 - p) ^ (s.card + 1 - (insert a S).card) =
        p * (p ^ S.card * (1 - p) ^ (s.card - S.card)) := by
      intro S hS
      rw [Finset.mem_powerset] at hS
      have haS : a ∉ S := fun h => ha (hS h)
      have hk : S.card ≤ s.card := Finset.card_le_card hS
      rw [Finset.card_insert_of_notMem haS]
      have hexp : s.card + 1 - (S.card + 1) = s.card - S.card := by omega
      rw [hexp, pow_succ]
      ring
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
      Finset.card_insert_of_notMem ha, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
      ← Finset.mul_sum, ← Finset.mul_sum, ih]
    ring

theorem prove_claim_9 : claim_9 := by
  intro β w hw Y U
  calc ∑ S ∈ U.filter (fun S => 0 < Y S), w S
      ≤ ∑ S ∈ U.filter (fun S => 0 < Y S), w S * ((Y S : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro S hS
        rw [Finset.mem_filter] at hS
        have hle : 1 ≤ Y S := hS.2
        have h1 : (1 : ℝ) ≤ ((Y S : ℕ) : ℝ) := by exact_mod_cast hle
        calc w S = w S * 1 := (mul_one _).symm
          _ ≤ w S * ((Y S : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h1 (hw S)
    _ ≤ ∑ S ∈ U, w S * ((Y S : ℕ) : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro S _ _
        exact mul_nonneg (hw S) (Nat.cast_nonneg _)

theorem prove_claim_15 : claim_15 := by
  intro n α hα D β hβ
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  rw [Finset.mem_sdiff] at hx
  have h1 : α x * α x ≤ β * α x := mul_le_mul_of_nonneg_right (hβ x hx.2) (hα x)
  have h2 : (α x) ^ 2 = α x * α x := by ring
  rw [h2]
  exact h1

theorem prove_claim_16 : claim_16 := by
  intro n r A hA
  have step1 : ∀ x : Fin n, (A.filter (fun s => x ∈ s)).card =
      ∑ s ∈ A, (if x ∈ s then 1 else 0) :=
    fun x => Finset.card_filter _ _
  rw [Finset.sum_congr rfl (fun x _ => step1 x), Finset.sum_comm]
  have step2 : ∀ s ∈ A, (∑ x : Fin n, (if x ∈ s then 1 else 0)) = r := by
    intro s hs
    rw [← Finset.card_filter]
    have hfil : Finset.univ.filter (fun x => x ∈ s) = s := by
      ext y
      simp
    rw [hfil, hA s hs]
  rw [Finset.sum_congr rfl step2, Finset.sum_const]
  simp [Nat.mul_comm]
theorem prove_claim_14 : claim_14 := by
  intro r hr
  have hn1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (r : ℝ)) := by
    rw [Real.one_le_sqrt]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
    nlinarith
  have hnn : (0 : ℝ) ≤ ((r : ℝ) / Real.exp 1) ^ r :=
    pow_nonneg (div_nonneg (by positivity) (Real.exp_nonneg 1)) r
  calc ((r : ℝ) / Real.exp 1) ^ r = 1 * (((r : ℝ) / Real.exp 1) ^ r) := (one_mul _).symm
    _ ≤ Real.sqrt (2 * Real.pi * (r : ℝ)) * (((r : ℝ) / Real.exp 1) ^ r) :=
        mul_le_mul_of_nonneg_right hsqrt hnn
    _ ≤ ((Nat.factorial r : ℕ) : ℝ) := Stirling.le_factorial_stirling r

theorem prove_claim_3 : claim_3 := by
  intro n hn
  refine ⟨Stirling.le_factorial_stirling n, ?_⟩
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hseqpos : 0 < Stirling.stirlingSeq n := by
    have h := Stirling.stirlingSeq'_pos (n - 1)
    rwa [Nat.sub_add_cancel hn] at h
  have htel : ∀ m : ℕ, Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + m)) ≤
      1 / (12 * (n : ℝ)) := by
    intro m
    have hterm : ∀ k ∈ Finset.range m,
        Real.log (Stirling.stirlingSeq (n + k)) - Real.log (Stirling.stirlingSeq (n + k + 1)) ≤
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
        (Real.log (Stirling.stirlingSeq (n + k)) - Real.log (Stirling.stirlingSeq (n + k + 1)))) =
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
    have hle : (1 / 12 : ℝ) * ((n : ℝ)⁻¹ - ((n : ℝ) + (m : ℝ))⁻¹) ≤ (1 / 12 : ℝ) * (n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (by linarith) hnn2
    have heq : (1 / 12 : ℝ) * (n : ℝ)⁻¹ = 1 / (12 * (n : ℝ)) := by
      field_simp
    linarith [hsumle, hle, heq.le]
  have hlim : Tendsto (fun m => Real.log (Stirling.stirlingSeq (n + m))) atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    have h1 : Tendsto (fun m => Stirling.stirlingSeq (n + m)) atTop (𝓝 (Real.sqrt Real.pi)) := by
      apply Stirling.tendsto_stirlingSeq_sqrt_pi.comp
      have h2 := tendsto_add_atTop_nat n
      apply h2.congr
      intro m
      rw [add_comm]
    have hne : Real.sqrt Real.pi ≠ 0 := by
      have h := Real.sqrt_pos.mpr Real.pi_pos
      exact ne_of_gt h
    exact (Real.continuousAt_log hne).tendsto.comp h1
  have hbound : Real.log (Stirling.stirlingSeq n) ≤ Real.log (Real.sqrt Real.pi) + 1 / (12 * (n : ℝ)) := by
    have hle : Real.log (Stirling.stirlingSeq n) - 1 / (12 * (n : ℝ)) ≤
        Real.log (Real.sqrt Real.pi) :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun m => by
        have h := htel m
        linarith)
    linarith
  have hseqle : Stirling.stirlingSeq n ≤ Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ))) := by
    have h1 := Real.exp_le_exp.mpr hbound
    rw [Real.exp_log hseqpos, Real.exp_add, Real.exp_log (Real.sqrt_pos.mpr Real.pi_pos)] at h1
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
  have hsqrt : Real.sqrt (2 * Real.pi * (n : ℝ)) = Real.sqrt Real.pi * Real.sqrt (2 * (n : ℝ)) := by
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
theorem aux_desc_prod : ∀ (n k : ℕ), n.descFactorial k = ∏ i ∈ Finset.range k, (n - i) := by
  intro n k
  induction k with
  | zero => simp [Nat.descFactorial_zero]
  | succ k ih =>
    rw [Nat.descFactorial_succ, ih, Finset.prod_range_succ]
    ring

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  obtain ⟨h1, -, -⟩ := h 1 2
  have hc : Nat.choose 1 2 = 0 := rfl
  rw [hc] at h1
  norm_num at h1

theorem prove_claim_5 : claim_5 := by
  intro n r hr hrn
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hnR : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hfact15 : ∀ k : ℕ, 1 ≤ k → (((k : ℝ) / Real.exp 1) ^ k) ≤ ((Nat.factorial k : ℕ) : ℝ) :=
    prove_claim_14
  have hfpos : (0 : ℝ) < ((Nat.factorial r : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos r
  refine ⟨?_, ?_, ?_⟩
  · have hdesc : ((n.descFactorial r : ℕ) : ℝ) =
        ((Nat.factorial r : ℕ) : ℝ) * ((n.choose r : ℕ) : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n r
    have hprod : ((n.descFactorial r : ℕ) : ℝ) =
        ∏ i ∈ Finset.range r, ((n : ℝ) - (i : ℝ)) := by
      rw [aux_desc_prod]
      push_cast
      apply Finset.prod_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hle : i ≤ n := le_trans (le_of_lt hi) hrn
      rw [Nat.cast_sub hle]
    have hterm : ∀ i ∈ Finset.range r,
        ((n : ℝ) * ((r : ℝ) - (i : ℝ)) / (r : ℝ)) ≤ ((n : ℝ) - (i : ℝ)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hnr : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
      have hmul : (r : ℝ) * (i : ℝ) ≤ (n : ℝ) * (i : ℝ) :=
        mul_le_mul_of_nonneg_right hnr (by positivity)
      rw [div_le_iff₀ hrR]
      nlinarith [hmul]
    have hprodle : ∏ i ∈ Finset.range r, ((n : ℝ) * ((r : ℝ) - (i : ℝ)) / (r : ℝ)) ≤
        ∏ i ∈ Finset.range r, ((n : ℝ) - (i : ℝ)) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        rw [Finset.mem_range] at hi
        have hir : (i : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_of_lt hi
        exact div_nonneg (mul_nonneg hnR (sub_nonneg.mpr hir)) hrR.le
      · exact hterm
    have hprodEq : ∏ i ∈ Finset.range r, ((n : ℝ) * ((r : ℝ) - (i : ℝ)) / (r : ℝ)) =
        (((n : ℝ) / (r : ℝ)) ^ r) * ((Nat.factorial r : ℕ) : ℝ) := by
      have h1 : ∏ i ∈ Finset.range r, ((n : ℝ) * ((r : ℝ) - (i : ℝ)) / (r : ℝ)) =
          ∏ i ∈ Finset.range r, (((n : ℝ) / (r : ℝ)) * ((r : ℝ) - (i : ℝ))) := by
        apply Finset.prod_congr rfl
        intro i _
        exact (div_mul_eq_mul_div _ _ _).symm
      have h2 : ∏ i ∈ Finset.range r, ((r : ℝ) - (i : ℝ)) =
          ∏ i ∈ Finset.range r, (((r - i : ℕ)) : ℝ) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [Nat.cast_sub (le_of_lt hi)]
      rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, h2,
        ← Nat.cast_prod, ← aux_desc_prod, Nat.descFactorial_self]
    have hle : (((n : ℝ) / (r : ℝ)) ^ r) * ((Nat.factorial r : ℕ) : ℝ) ≤
        ((n.choose r : ℕ) : ℝ) * ((Nat.factorial r : ℕ) : ℝ) := by
      calc (((n : ℝ) / (r : ℝ)) ^ r) * ((Nat.factorial r : ℕ) : ℝ)
          = ∏ i ∈ Finset.range r, ((n : ℝ) * ((r : ℝ) - (i : ℝ)) / (r : ℝ)) := hprodEq.symm
        _ ≤ ∏ i ∈ Finset.range r, ((n : ℝ) - (i : ℝ)) := hprodle
        _ = ((Nat.factorial r : ℕ) : ℝ) * ((n.choose r : ℕ) : ℝ) := by rw [← hprod, hdesc]
        _ = ((n.choose r : ℕ) : ℝ) * ((Nat.factorial r : ℕ) : ℝ) := mul_comm _ _
    exact le_of_mul_le_mul_right hle hfpos
  · exact Nat.choose_le_pow_div r n
  · have h15 := hfact15 r hr
    have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hrr : ((r : ℝ)) ^ r ≤ ((Nat.factorial r : ℕ) : ℝ) * (Real.exp 1) ^ r := by
      rw [div_pow] at h15
      exact (div_le_iff₀ (pow_pos hepos r)).mp h15
    rw [div_pow, div_le_div_iff₀ hfpos (pow_pos hrR r), mul_pow]
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ r := pow_nonneg hnR r
    calc (n : ℝ) ^ r * (r : ℝ) ^ r
        ≤ (n : ℝ) ^ r * (((Nat.factorial r : ℕ) : ℝ) * (Real.exp 1) ^ r) :=
          mul_le_mul_of_nonneg_left hrr hnn
      _ = (Real.exp 1) ^ r * (n : ℝ) ^ r * ((Nat.factorial r : ℕ) : ℝ) := by ring
theorem aux_log_ge : ∀ x : ℝ, |x| ≤ 1 / 2 → x - x ^ 2 ≤ Real.log (1 + x) := by
  intro x hx
  obtain ⟨hxlo, hxhi⟩ := abs_le.mp hx
  have hderiv : ∀ y : ℝ, y ≠ -1 →
      deriv (fun t => Real.log (1 + t) - t + t ^ 2) y = (1 + y)⁻¹ - 1 + 2 * y := by
    intro y hy
    have hy1 : (1 : ℝ) + y ≠ 0 := by
      intro h
      apply hy
      linarith
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 y := by
      simpa using (hasDerivAt_id y).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 + y)⁻¹ y := by
      have h := h1.log hy1
      simpa using h
    have hφ : HasDerivAt (fun t : ℝ => Real.log (1 + t) - t + t ^ 2) ((1 + y)⁻¹ - 1 + 2 * y) y := by
      have h2 := (hlog.sub (hasDerivAt_id y)).add (hasDerivAt_pow 2 y)
      refine h2.congr_deriv ?_
      simp
    exact hφ.deriv
  have hform : ∀ y : ℝ, y ≠ -1 → (1 + y)⁻¹ - 1 + 2 * y = y * (1 + 2 * y) / (1 + y) := by
    intro y hy
    have hy1 : (1 : ℝ) + y ≠ 0 := by
      intro h
      apply hy
      linarith
    field_simp
    ring
  have hcont : ∀ s : Set ℝ, s ⊆ Set.Icc (-1 / 2) (1 / 2) →
      ContinuousOn (fun t => Real.log (1 + t) - t + t ^ 2) s := by
    intro s hs
    apply ContinuousOn.add
    · apply ContinuousOn.sub
      · apply ContinuousOn.log
        · exact continuousOn_const.add continuousOn_id
        · intro t ht
          have ht2 := hs ht
          simp only [Set.mem_Icc] at ht2
          have hpos : (0 : ℝ) < 1 + t := by linarith
          exact ne_of_gt hpos
      · exact continuousOn_id
    · exact continuousOn_id.pow 2
  have hdiff : ∀ s : Set ℝ, s ⊆ Set.Icc (-1 / 2) (1 / 2) →
      DifferentiableOn ℝ (fun t => Real.log (1 + t) - t + t ^ 2) (interior s) := by
    intro s hs t ht
    have htI : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := interior_subset (interior_mono hs ht)
    simp only [Set.mem_Icc] at htI
    have hne : t ≠ -1 := by linarith
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have ht1 : (1 : ℝ) + t ≠ 0 := by
      intro h
      apply hne
      linarith
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 + t)⁻¹ t := by
      simpa using h1.log ht1
    have hφ : HasDerivAt (fun t : ℝ => Real.log (1 + t) - t + t ^ 2) ((1 + t)⁻¹ - 1 + 2 * t) t := by
      have h2 := (hlog.sub (hasDerivAt_id t)).add (hasDerivAt_pow 2 t)
      refine h2.congr_deriv ?_
      simp
    exact hφ.differentiableAt.differentiableWithinAt
  have hsignneg : ∀ y ∈ interior (Set.Icc (-1 / 2 : ℝ) 0),
      deriv (fun t => Real.log (1 + t) - t + t ^ 2) y ≤ 0 := by
    intro y hy
    have hyI : y ∈ Set.Icc (-1 / 2 : ℝ) (0 : ℝ) := interior_subset hy
    simp only [Set.mem_Icc] at hyI
    have hyne : y ≠ -1 := by linarith
    rw [hderiv y hyne, hform y hyne]
    apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonpos_of_nonneg hyI.2 (by linarith)
    · linarith
  have hsignpos : ∀ y ∈ interior (Set.Icc (0 : ℝ) (1 / 2)),
      0 ≤ deriv (fun t => Real.log (1 + t) - t + t ^ 2) y := by
    intro y hy
    have hyI : y ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ) := interior_subset hy
    simp only [Set.mem_Icc] at hyI
    have hyne : y ≠ -1 := by linarith
    rw [hderiv y hyne, hform y hyne]
    apply div_nonneg
    · exact mul_nonneg hyI.1 (by linarith)
    · linarith
  by_cases hx0 : 0 ≤ x
  · have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2))
      (hcont _ (Set.Icc_subset_Icc (by norm_num) (le_refl _)))
      (hdiff _ (Set.Icc_subset_Icc (by norm_num) (le_refl _))) hsignpos
    have hle := hmono (Set.mem_Icc.mpr ⟨le_refl 0, by norm_num⟩)
      (Set.mem_Icc.mpr ⟨hx0, hxhi⟩) hx0
    have hge : (0 : ℝ) ≤ Real.log (1 + x) - x + x ^ 2 := by simpa using hle
    linarith
  · have hx0 : x < 0 := not_le.mp hx0
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (-1 / 2 : ℝ) 0)
      (hcont _ (Set.Icc_subset_Icc (le_refl _) (by norm_num)))
      (hdiff _ (Set.Icc_subset_Icc (le_refl _) (by norm_num))) hsignneg
    have hle := hanti (Set.mem_Icc.mpr ⟨by linarith, le_of_lt hx0⟩)
      (Set.mem_Icc.mpr ⟨by norm_num, le_refl 0⟩) (le_of_lt hx0)
    have hge : (0 : ℝ) ≤ Real.log (1 + x) - x + x ^ 2 := by simpa using hle
    linarith

theorem prove_claim_6 : claim_6 := by
  intro x hx
  obtain ⟨hxlo, hxhi⟩ := abs_le.mp hx
  refine ⟨?_, by linarith [Real.add_one_le_exp x]⟩
  have hlog := aux_log_ge x hx
  have hpos : (0 : ℝ) < 1 + x := by linarith
  calc Real.exp (x - x ^ 2) ≤ Real.exp (Real.log (1 + x)) := Real.exp_le_exp.mpr hlog
    _ = 1 + x := Real.exp_log hpos
theorem aux_telescope : ∀ n r : ℕ, 2 ≤ r → r + 1 ≤ n →
    (∑ j ∈ Finset.range r, (((n - j - 2).choose (r - 2) : ℕ) : ℤ)) =
      (((n - 1).choose (r - 1) : ℕ) : ℤ) - (((n - r - 1).choose (r - 1) : ℕ) : ℤ) := by
  intro n r hr hrn
  have hterm : ∀ j ∈ Finset.range r,
      (((n - j - 2).choose (r - 2) : ℕ) : ℤ) =
        (((n - j - 1).choose (r - 1) : ℕ) : ℤ) - (((n - (j + 1) - 1).choose (r - 1) : ℕ) : ℤ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h1 : n - j - 2 + 1 = n - j - 1 := by omega
    have h2 : r - 2 + 1 = r - 1 := by omega
    have hpascal : (n - j - 2).succ.choose (r - 2).succ =
        (n - j - 2).choose (r - 2) + (n - j - 2).choose (r - 2).succ :=
      Nat.choose_succ_succ _ _
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, h1, h2] at hpascal
    have hcast : (((n - j - 1).choose (r - 1) : ℕ) : ℤ) =
        (((n - j - 2).choose (r - 2) : ℕ) : ℤ) + (((n - j - 2).choose (r - 1) : ℕ) : ℤ) := by
      exact_mod_cast hpascal
    rw [show n - (j + 1) - 1 = n - j - 2 by omega]
    linarith [hcast]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub']
  simp only [Nat.sub_zero]

theorem prove_claim_11 : claim_11 := aux_telescope

theorem prove_claim_12 : claim_12 := by
  intro n r hr hrn
  rw [← aux_telescope n r hr hrn]
  calc (∑ j ∈ Finset.range r, (((n - j - 2).choose (r - 2) : ℕ) : ℤ))
      ≤ ∑ j ∈ Finset.range r, (((n - 2).choose (r - 2) : ℕ) : ℤ) := by
        apply Finset.sum_le_sum
        intro j _
        exact_mod_cast Nat.choose_le_choose (r - 2) (by omega : n - j - 2 ≤ n - 2)
    _ = (r : ℤ) * (((n - 2).choose (r - 2) : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem prove_claim_13 : claim_13 := by
  intro n r hr hrn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  rw [Nat.mul_comm (k + 2 - 1) ((m + 2 - 1).choose (k + 2 - 1))]
  exact Nat.add_one_mul_choose_eq m k

theorem prove_claim_7 : claim_7 := by
  intro rseq hsqrt
  have hrr0 : ∀ k : ℕ, (0 : ℝ) ≤ ((k : ℝ)) * (((k : ℝ)) - 1) := by
    intro k
    cases k with
    | zero => norm_num
    | succ k =>
      refine mul_nonneg (by positivity) ?_
      simp only [Nat.cast_add, Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsq2 : ∀ n : ℕ, (((n : ℝ) ^ (1 / 2 : ℝ))) ^ 2 = (n : ℝ) := by
    intro n
    rw [← Real.rpow_natCast (((n : ℝ) ^ (1 / 2 : ℝ))) 2,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (n : ℝ))]
    rw [show (1 / 2 : ℝ) * (((2 : ℕ) : ℝ)) = 1 by norm_num, Real.rpow_one]
  have hsq3 : ∀ n : ℕ, (((n : ℝ) ^ (1 / 3 : ℝ))) ^ 3 = (n : ℝ) := by
    intro n
    rw [← Real.rpow_natCast (((n : ℝ) ^ (1 / 3 : ℝ))) 3,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (n : ℝ))]
    rw [show (1 / 3 : ℝ) * (((3 : ℕ) : ℝ)) = 1 by norm_num, Real.rpow_one]
  have hrat1 : Tendsto (fun n : ℕ => ((n : ℝ)) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    have htop : Tendsto (fun n : ℕ => ((n : ℝ) - 1)) atTop atTop := by
      have h := Filter.tendsto_atTop_add_const_right atTop (-1 : ℝ)
        (tendsto_natCast_atTop_atTop (R := ℝ))
      exact h.congr (fun n => by ring)
    have hinv : Tendsto (fun n : ℕ => (((n : ℝ) - 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp htop
    have h2 : Tendsto (fun n : ℕ => 1 + (((n : ℝ) - 1))⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_atTop.mpr ⟨2, fun n hn => hn⟩] with n hn
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hne : ((n : ℝ) - 1) ≠ 0 := ne_of_gt (by linarith)
    rw [eq_div_iff hne, add_mul, inv_mul_cancel₀ hne, one_mul]
    ring
  have hbound : ∀ᶠ n in atTop,
      ((((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ) - (((n - (rseq n) - 1).choose ((rseq n) - 1) : ℕ) : ℝ) ≤
        (((rseq n : ℝ)) * (((rseq n : ℝ)) - 1) / (((n : ℝ)) - 1)) *
          (((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ)) ∧
      (0 : ℝ) ≤ ((((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ) -
        (((n - (rseq n) - 1).choose ((rseq n) - 1) : ℕ) : ℝ)) := by
    have hle1 : ∀ᶠ n in atTop, ((rseq n : ℕ) : ℝ) ≤ ((n : ℝ) ^ (1 / 2 : ℝ)) := by
      have h := (Asymptotics.isLittleO_iff.mp hsqrt) (show (0 : ℝ) < 1 by norm_num)
      refine h.mono (fun n hn => ?_)
      rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((rseq n : ℕ) : ℝ)),
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) ^ (1 / 2 : ℝ)))] at hn
      simpa using hn
    have hle2 : ∀ᶠ n in atTop, ((rseq n : ℕ) : ℝ) ≤ ((n : ℝ)) - 1 := by
      have hsqrtle : ∀ᶠ (n : ℕ) in atTop, ((n : ℝ) ^ (1 / 2 : ℝ)) ≤ ((n : ℝ)) - 1 := by
        rw [Filter.eventually_atTop]
        refine ⟨4, fun n hn => ?_⟩
        have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h1 : ((n : ℝ) ^ (1 / 2 : ℝ)) ≤ ((n : ℝ)) / 2 := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity : (0 : ℝ) ≤ ((n : ℝ)) / 2)]
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity)
            (show (0 : ℝ) ≤ (n : ℝ) - 4 by linarith)]
        linarith
      filter_upwards [hle1, hsqrtle] with n h1 h2
      linarith
    have hle3 : ∀ᶠ n in atTop, rseq n + 1 ≤ n := by
      filter_upwards [hle2, Filter.eventually_atTop.mpr ⟨1, fun n hn => hn⟩] with n hn hn1
      have hcast : ((rseq n : ℕ) : ℝ) ≤ (((n - 1 : ℕ)) : ℝ) := by
        have e1 : (((n - 1 : ℕ)) : ℝ) = ((n : ℝ)) - 1 := by
          rw [Nat.cast_sub hn1]
          simp
        rw [e1]
        exact hn
      have hle := Nat.cast_le.mp hcast
      omega
    have hlarge : ∀ᶠ n in atTop, n ≥ 4 := Filter.eventually_atTop.mpr ⟨4, fun n hn => hn⟩
    filter_upwards [hle3, hlarge] with n hn hn4
    by_cases hr01 : rseq n ≤ 1
    · have hcases : rseq n = 0 ∨ rseq n = 1 := by omega
      rcases hcases with h0 | h1
      · have hd1 : ((((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ) -
              (((n - (rseq n) - 1).choose ((rseq n) - 1) : ℕ) : ℝ)) = 0 := by
          rw [h0]
          simp [Nat.choose_zero_right]
        have hd2 : (((rseq n : ℝ)) * (((rseq n : ℝ)) - 1) / (((n : ℝ)) - 1)) *
            (((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ) = 0 := by
          rw [h0]
          simp [Nat.choose_zero_right]
        rw [hd1, hd2]
        exact ⟨le_refl 0, le_refl 0⟩
      · have hd1 : ((((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ) -
              (((n - (rseq n) - 1).choose ((rseq n) - 1) : ℕ) : ℝ)) = 0 := by
          rw [h1]
          simp [Nat.choose_zero_right]
        have hd2 : (((rseq n : ℝ)) * (((rseq n : ℝ)) - 1) / (((n : ℝ)) - 1)) *
            (((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ) = 0 := by
          rw [h1]
          simp [Nat.choose_zero_right]
        rw [hd1, hd2]
        exact ⟨le_refl 0, le_refl 0⟩
    · have hr2 : 2 ≤ rseq n := by omega
      have hdiff_int : (((n - 1).choose ((rseq n) - 1) : ℕ) : ℤ) -
          (((n - (rseq n) - 1).choose ((rseq n) - 1) : ℕ) : ℤ) ≤
          ((rseq n : ℕ) : ℤ) * (((n - 2).choose ((rseq n) - 2) : ℕ) : ℤ) :=
        prove_claim_12 n (rseq n) hr2 hn
      have h13 : (n - 1) * ((n - 2).choose ((rseq n) - 2)) =
          ((rseq n) - 1) * ((n - 1).choose ((rseq n) - 1)) :=
        prove_claim_13 n (rseq n) hr2 (by omega)
      have hmono : (n - (rseq n) - 1).choose ((rseq n) - 1) ≤ (n - 1).choose ((rseq n) - 1) :=
        Nat.choose_le_choose _ (by omega)
      have h12R : (((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ) -
          (((n - (rseq n) - 1).choose ((rseq n) - 1) : ℕ) : ℝ) ≤
          ((rseq n : ℕ) : ℝ) * (((n - 2).choose ((rseq n) - 2) : ℕ) : ℝ) := by
        exact_mod_cast hdiff_int
      have h13R : (((n : ℝ)) - 1) * (((n - 2).choose ((rseq n) - 2) : ℕ) : ℝ) =
          (((rseq n : ℝ)) - 1) * (((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ) := by
        have h := congrArg (Nat.cast (R := ℝ)) h13
        simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ n by omega),
          Nat.cast_sub (show 1 ≤ rseq n by omega), Nat.cast_one] at h
        exact h
      have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have hn1R : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hC2 : (((n - 2).choose ((rseq n) - 2) : ℕ) : ℝ) =
          (((rseq n : ℝ)) - 1) * (((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ) / (((n : ℝ)) - 1) := by
        rw [eq_div_iff (ne_of_gt hn1R)]
        linarith [h13R]
      refine ⟨?_, sub_nonneg.mpr (by exact_mod_cast hmono)⟩
      calc ((((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ) -
              (((n - (rseq n) - 1).choose ((rseq n) - 1) : ℕ) : ℝ))
          ≤ ((rseq n : ℕ) : ℝ) * (((n - 2).choose ((rseq n) - 2) : ℕ) : ℝ) := h12R
        _ = (((rseq n : ℝ)) * (((rseq n : ℝ)) - 1) / (((n : ℝ)) - 1)) *
              (((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ) := by
            rw [hC2]
            ring
  constructor
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hcoeff1 : Tendsto (fun n => (((rseq n : ℝ))) ^ 2 / (((n : ℝ)) - 1)) atTop (𝓝 0) := by
      have hratio : Tendsto (fun n => (((rseq n : ℝ))) / (((n : ℝ)) ^ (1 / 2 : ℝ))) atTop (𝓝 0) :=
        hsqrt.tendsto_div_nhds_zero
      have hprod : Tendsto (fun n => ((((rseq n : ℝ))) / (((n : ℝ)) ^ (1 / 2 : ℝ))) ^ 2 *
          (((n : ℝ)) / (((n : ℝ)) - 1))) atTop (𝓝 0) := by
        simpa using (hratio.pow 2).mul hrat1
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_atTop.mpr ⟨2, fun n hn => hn⟩] with n hn
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hne1 : (((n : ℝ)) - 1) ≠ 0 := ne_of_gt (by linarith)
      have hne2 : (((n : ℝ))) ≠ 0 := ne_of_gt (by linarith)
      rw [div_pow, hsq2 n]
      field_simp
    have hcoeff1' : Tendsto (fun n => (((rseq n : ℝ))) * (((rseq n : ℝ)) - 1) / (((n : ℝ)) - 1))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcoeff1 ?_ ?_
      · filter_upwards [Filter.eventually_atTop.mpr ⟨2, fun n hn => hn⟩] with n hn
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact div_nonneg (hrr0 _) (by linarith)
      · filter_upwards [Filter.eventually_atTop.mpr ⟨2, fun n hn => hn⟩] with n hn
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hpos : (0 : ℝ) < ((n : ℝ)) - 1 := by linarith
        exact (div_le_div_iff₀ hpos hpos).mpr (by
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ ((rseq n : ℕ) : ℝ) by positivity) hpos.le])
    have hcev : ∀ᶠ n in atTop, (((rseq n : ℝ))) * (((rseq n : ℝ)) - 1) / (((n : ℝ)) - 1) < c :=
      hcoeff1'.eventually (Iio_mem_nhds hc)
    filter_upwards [hbound, hcev] with n hn hcn
    rw [Real.norm_of_nonneg hn.2,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ))]
    exact hn.1.trans (mul_le_mul_of_nonneg_right hcn.le (by positivity))
  · intro h13hyp
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hcoeff3 : Tendsto (fun n => (((rseq n : ℝ))) ^ 3 / (((n : ℝ)) - 1)) atTop (𝓝 0) := by
      have hratio3 : Tendsto (fun n => (((rseq n : ℝ))) / (((n : ℝ)) ^ (1 / 3 : ℝ))) atTop (𝓝 0) :=
        h13hyp.tendsto_div_nhds_zero
      have hprod : Tendsto (fun n => ((((rseq n : ℝ))) / (((n : ℝ)) ^ (1 / 3 : ℝ))) ^ 3 *
          (((n : ℝ)) / (((n : ℝ)) - 1))) atTop (𝓝 0) := by
        simpa using (hratio3.pow 3).mul hrat1
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_atTop.mpr ⟨2, fun n hn => hn⟩] with n hn
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hne1 : (((n : ℝ)) - 1) ≠ 0 := ne_of_gt (by linarith)
      have hne2 : (((n : ℝ))) ≠ 0 := ne_of_gt (by linarith)
      rw [div_pow, hsq3 n]
      field_simp
    have hcoeff3' : Tendsto (fun n => (((rseq n : ℝ))) *
        ((((rseq n : ℝ))) * (((rseq n : ℝ)) - 1) / (((n : ℝ)) - 1))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcoeff3 ?_ ?_
      · filter_upwards [Filter.eventually_atTop.mpr ⟨2, fun n hn => hn⟩] with n hn
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact mul_nonneg (by positivity) (div_nonneg (hrr0 _) (by linarith))
      · filter_upwards [Filter.eventually_atTop.mpr ⟨2, fun n hn => hn⟩] with n hn
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hpos : (0 : ℝ) < ((n : ℝ)) - 1 := by linarith
        have heqform : (((rseq n : ℝ))) * ((((rseq n : ℝ))) * (((rseq n : ℝ)) - 1) / (((n : ℝ)) - 1)) =
            ((((rseq n : ℝ))) ^ 2 * (((rseq n : ℝ)) - 1)) / (((n : ℝ)) - 1) := by ring
        rw [heqform]
        exact (div_le_div_iff₀ hpos hpos).mpr (by
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ (((rseq n : ℝ))) ^ 2 by positivity) hpos.le])
    have hcev : ∀ᶠ n in atTop, (((rseq n : ℝ))) *
        ((((rseq n : ℝ))) * (((rseq n : ℝ)) - 1) / (((n : ℝ)) - 1)) < c :=
      hcoeff3'.eventually (Iio_mem_nhds hc)
    filter_upwards [hbound, hcev, Filter.eventually_atTop.mpr ⟨2, fun n hn => hn⟩] with n hn hcn hn2
    by_cases hr0 : rseq n = 0
    · rw [hr0]
      simp [Nat.choose_zero_right]
    · have hrpos : (0 : ℝ) < ((rseq n : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hne1 : (((n : ℝ)) - 1) ≠ 0 := ne_of_gt (by linarith)
      have hrne : (((rseq n : ℕ)) : ℝ) ≠ 0 := ne_of_gt hrpos
      rw [Real.norm_of_nonneg hn.2,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤
          ((((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ) / ((rseq n : ℕ) : ℝ)))]
      have heq : ((((rseq n : ℝ)) * (((rseq n : ℝ)) - 1) / (((n : ℝ)) - 1)) *
            (((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ)) =
          ((((rseq n : ℝ))) * ((((rseq n : ℝ))) * (((rseq n : ℝ)) - 1) / (((n : ℝ)) - 1))) *
            ((((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ) / ((rseq n : ℕ) : ℝ)) := by
        field_simp [hrne, hne1]
      calc ((((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ) -
              (((n - (rseq n) - 1).choose ((rseq n) - 1) : ℕ) : ℝ))
          ≤ ((((rseq n : ℝ)) * (((rseq n : ℝ)) - 1) / (((n : ℝ)) - 1)) *
              (((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ)) := hn.1
        _ ≤ c * ((((n - 1).choose ((rseq n) - 1) : ℕ) : ℝ) / ((rseq n : ℕ) : ℝ)) := by
            rw [heq]
            exact mul_le_mul_of_nonneg_right hcn.le (by positivity)

/-- 星的大小 \(N = \binom{n-1}{r-1}\)。 -/
def bigN (n r : ℕ) : ℕ := (n - 1).choose (r - 1)

/-- 族 \(A\) 中以 \(x\) 为元素的集合的个数 \(|A_x|\)。 -/
def starDeg {n : ℕ} (A : Finset (Finset (Fin n))) (x : Fin n) : ℕ :=
  (A.filter (fun s => x ∈ s)).card

/-- \(D_A\)：满足 \(|A_x|/N ≥ (\log n)^{-2}\) 的 \(x\)。 -/
noncomputable def DA (n r : ℕ) (A : Finset (Finset (Fin n))) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun x => Real.rpow (Real.log (n : ℝ)) (-2) ≤ (starDeg A x : ℝ) / (bigN n r : ℝ))

/-- 在 \(K_p(n,r)\) 中、固定 \(D\) 与 \(D\) 上星度的条件下，最大度受限且独立的族的期望个数。 -/
noncomputable def expectedIndepCount (n r : ℕ) (p ε : ℝ) (D : Finset (Fin n)) (d : Fin n → ℕ) : ℝ := by
  classical
  exact ∑ S ∈ (kneserEdges n r).powerset,
    p ^ S.card * (1 - p) ^ ((kneserEdges n r).card - S.card) *
      (((kneserVerts n r).powerset.filter (fun A =>
        indepIn A S ∧
        (∀ x : Fin n, (starDeg A x : ℝ) ≤ (1 - ε / 2) * (bigN n r : ℝ) / ((r : ℝ) + 1)) ∧
        DA n r A = D ∧
        (∀ x ∈ D, starDeg A x = d x))).card : ℝ)

/-- Lemma 3.1：固定 \(D_A\) 与 \(x∈D\) 的 \(|A_x|\)，\(K_p\) 中最大度受限的独立族期望数至多 \((r/n)^{(3/10+o(1))N}\)。
读法：把 \(o(1)\) 读成「对每个 \(δ>0\)，最终不超过 \((r/n)^{3/10-δ}\) 次幂」；条件化写成「对每个满足前提的 \(A\)，固定 \(D_A\) 与其星度」。 -/
def claim_17 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
  ∀ rseq : ℕ → ℕ,
    (∀ᶠ n in atTop, 2 ≤ rseq n ∧ (rseq n : ℝ) ≤ Real.log (n : ℝ) ∧ 2 ≤ n) →
  ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n in atTop,
      ∀ (A : Finset (Finset (Fin n))),
        A ⊆ kneserVerts n (rseq n) →
        A.card = bigN n (rseq n) →
        (∀ x : Fin n, (starDeg A x : ℝ) ≤ (1 - ε / 2) * (bigN n (rseq n) : ℝ) / ((rseq n : ℝ) + 1)) →
        expectedIndepCount n (rseq n) ((1 + ε) * pcFun n (rseq n)) ε (DA n (rseq n) A) (fun x => starDeg A x) ≤
          ((rseq n : ℝ) / (n : ℝ)) ^ ((3 / 10 - δ) * (bigN n (rseq n) : ℝ))

end Audit.A3594
