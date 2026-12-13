import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

namespace Audit.A3382

/-- s-biplex 判据定义。 -/
def IsBiplex {α β : Type} (e : α → β → Bool) (s : ℕ) (X : Finset α) (Y : Finset β) : Prop :=
  (∀ u ∈ X, Y.card - (Y.filter fun v => e u v).card ≤ s) ∧
  (∀ v ∈ Y, X.card - (X.filter fun u => e u v).card ≤ s)

theorem aux_filter_mono {γ : Type} {p : γ → Prop} [DecidablePred p]
    {s t : Finset γ} (h : s ⊆ t) : s.filter p ⊆ t.filter p := by
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨h hx.1, hx.2⟩

/-- 差集过滤的基数关系。 -/
theorem aux_sdiff_filter_card {β : Type} [DecidableEq β] (Y : Finset β)
    (p : β → Prop) [DecidablePred p] :
    (Y \ Y.filter p).card = Y.card - (Y.filter p).card := by
  have hinter : (Y.filter p) ∩ Y = Y.filter p := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter]
    constructor
    · intro h
      exact h.1
    · intro h
      exact ⟨h, h.1⟩
  rw [Finset.card_sdiff, hinter]

/-- 假过滤基数等于总数减真过滤基数。 -/
theorem aux_filter_false_card {β : Type} [DecidableEq β] (Y : Finset β) (p : β → Bool) :
    (Y.filter fun v => p v = false).card =
      Y.card - (Y.filter fun v => p v).card := by
  have hset : Y.filter (fun v => p v = false) =
      Y \ Y.filter (fun v => p v) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hv, hf⟩
      refine ⟨hv, ?_⟩
      rintro ⟨-, ht⟩
      cases h : p v with
      | false =>
        rw [h] at ht
        simp at ht
      | true =>
        rw [h] at hf
        simp at hf
    · rintro ⟨hv, hnot⟩
      refine ⟨hv, ?_⟩
      cases h : p v with
      | false =>
        rfl
      | true =>
        exact False.elim (hnot ⟨hv, h⟩)
  rw [hset]
  exact aux_sdiff_filter_card Y (fun v => p v = true)

/-- 左侧顶点给出对侧基数上界。 -/
theorem aux_bound {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ) (X : Finset α) (Y : Finset β)
    (hb : IsBiplex e s X Y) (u : α) (hu : u ∈ X) :
    Y.card ≤ (Finset.univ.filter fun v => e u v).card + s := by
  have h1 := hb.1 u hu
  have hle : (Y.filter fun v => e u v).card ≤
      (Finset.univ.filter fun v => e u v).card :=
    Finset.card_le_card (aux_filter_mono (Finset.subset_univ Y))
  have hle2 : (Y.filter fun v => e u v).card ≤ Y.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  omega

/-- 整数等式下全部邻居都在对侧解中。 -/
theorem aux_forced {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s lb : ℕ) (X : Finset α) (Y : Finset β)
    (hb : IsBiplex e s X Y) (hlb : lb ≤ Y.card) (u : α) (hu : u ∈ X)
    (hdeg : ((Finset.univ.filter fun v => e u v).card : ℤ) =
      (lb : ℤ) - (s : ℤ)) :
    ∀ v, e u v = true → v ∈ Y := by
  intro v hv
  have hmemU : v ∈ Finset.univ.filter (fun w => e u w) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ v, hv⟩
  by_cases hls : lb ≤ s
  · have hcard0 : (Finset.univ.filter (fun w => e u w)).card = 0 := by omega
    have hpos : 0 < (Finset.univ.filter (fun w => e u w)).card :=
      Finset.card_pos.mpr ⟨v, hmemU⟩
    exact False.elim (by omega)
  · have hanti := hb.1 u hu
    have hle : (Y.filter (fun w => e u w)).card ≤
        (Finset.univ.filter (fun w => e u w)).card :=
      Finset.card_le_card (aux_filter_mono (Finset.subset_univ Y))
    have hleY : (Y.filter (fun w => e u w)).card ≤ Y.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hcard : (Finset.univ.filter (fun w => e u w)).card ≤
        (Y.filter (fun w => e u w)).card := by omega
    have heq : Y.filter (fun w => e u w) =
        Finset.univ.filter (fun w => e u w) :=
      Finset.eq_of_subset_of_card_le
        (aux_filter_mono (Finset.subset_univ Y)) hcard
    have hmemY : v ∈ Y.filter (fun w => e u w) := by
      rw [heq]
      exact hmemU
    rw [Finset.mem_filter] at hmemY
    exact hmemY.1

/-- 在对侧使反邻居过滤含于解中反邻居过滤。 -/
theorem aux_not_mem_of_anti_gt {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ) (Py : Finset β)
    (X : Finset α) (Y : Finset β) (hb : IsBiplex e s X Y) (hPy : Py ⊆ Y)
    (x : α) (hxanti : s < (Py.filter fun v => e x v = false).card) :
    x ∉ X := by
  intro hx
  have h1 := hb.1 x hx
  have hle : (Py.filter fun v => e x v = false).card ≤
      (Y.filter fun v => e x v = false).card :=
    Finset.card_le_card (aux_filter_mono hPy)
  have hantiY : (Y.filter fun v => e x v = false).card =
      Y.card - (Y.filter fun v => e x v).card :=
    aux_filter_false_card Y (fun v => e x v)
  have hle3 : (Y.filter fun v => e x v).card ≤ Y.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  omega

/-- 两左侧顶点共同给出对侧基数上界。 -/
theorem aux_pair_bound {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ) (X : Finset α) (Y : Finset β)
    (hb : IsBiplex e s X Y) (u1 u2 : α) (h1 : u1 ∈ X) (h2 : u2 ∈ X) :
    Y.card ≤ (Y.filter fun v => e u1 v && e u2 v).card + 2 * s := by
  have ha := hb.1 u1 h1
  have hb2 := hb.1 u2 h2
  have hA : (Y.filter fun v => e u1 v).card ≤ Y.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hB : (Y.filter fun v => e u2 v).card ≤ Y.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hsub : Y ⊆ (Y.filter fun v => e u1 v && e u2 v) ∪
      (Y \ Y.filter fun v => e u1 v) ∪ (Y \ Y.filter fun v => e u2 v) := by
    intro v hv
    by_cases h1v : e u1 v = true
    · by_cases h2v : e u2 v = true
      · have hc : (e u1 v && e u2 v) = true := by simp [h1v, h2v]
        exact Finset.mem_union_left _
          (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hv, hc⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨hv,
            fun hmem => h2v (Finset.mem_filter.mp hmem).2⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨hv,
            fun hmem => h1v (Finset.mem_filter.mp hmem).2⟩))
  have hc1 : (Y \ Y.filter fun v => e u1 v).card =
      Y.card - (Y.filter fun v => e u1 v).card :=
    aux_sdiff_filter_card Y (fun v => e u1 v = true)
  have hc2 : (Y \ Y.filter fun v => e u2 v).card =
      Y.card - (Y.filter fun v => e u2 v).card :=
    aux_sdiff_filter_card Y (fun v => e u2 v = true)
  calc Y.card ≤ ((Y.filter fun v => e u1 v && e u2 v) ∪
          (Y \ Y.filter fun v => e u1 v) ∪
          (Y \ Y.filter fun v => e u2 v)).card :=
        Finset.card_le_card hsub
    _ ≤ ((Y.filter fun v => e u1 v && e u2 v) ∪
          (Y \ Y.filter fun v => e u1 v)).card +
          (Y \ Y.filter fun v => e u2 v).card :=
        Finset.card_union_le _ _
    _ ≤ ((Y.filter fun v => e u1 v && e u2 v).card +
          (Y \ Y.filter fun v => e u1 v).card) +
          (Y \ Y.filter fun v => e u2 v).card := by
        have hun : ((Y.filter fun v => e u1 v && e u2 v) ∪
            (Y \ Y.filter fun v => e u1 v)).card ≤
            (Y.filter fun v => e u1 v && e u2 v).card +
            (Y \ Y.filter fun v => e u1 v).card :=
          Finset.card_union_le _ _
        omega
    _ = (Y.filter fun v => e u1 v && e u2 v).card +
          ((Y.card - (Y.filter fun v => e u1 v).card) +
          (Y.card - (Y.filter fun v => e u2 v).card)) := by
        rw [hc1, hc2]
        omega
    _ ≤ (Y.filter fun v => e u1 v && e u2 v).card + 2 * s := by omega

/-- 遗传性：诱导子图仍为 s-biplex。 -/
def claim_1 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ), 0 < s →
    ∀ (X : Finset α) (Y : Finset β),
    IsBiplex e s X Y →
    ∀ (X' : Finset α) (Y' : Finset β), X' ⊆ X → Y' ⊆ Y →
      IsBiplex e s X' Y'

theorem prove_claim_1 : claim_1 := by
  intro α β n1 n2 n3 n4 e s hs X Y hb X' Y' hX' hY'
  constructor
  · intro u hu
    have huX := hX' hu
    have h1 := hb.1 u huX
    have hanti_le : (Y'.filter fun v => e u v = false).card ≤
        (Y.filter fun v => e u v = false).card :=
      Finset.card_le_card (aux_filter_mono hY')
    have hanti'_eq : (Y'.filter fun v => e u v = false).card =
        Y'.card - (Y'.filter fun v => e u v).card :=
      aux_filter_false_card Y' (fun v => e u v)
    have hanti_eq : (Y.filter fun v => e u v = false).card =
        Y.card - (Y.filter fun v => e u v).card :=
      aux_filter_false_card Y (fun v => e u v)
    have hleY : (Y.filter fun v => e u v).card ≤ Y.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    omega
  · intro v hv
    have hvY := hY' hv
    have h2 := hb.2 v hvY
    have hanti_le : (X'.filter fun u => e u v = false).card ≤
        (X.filter fun u => e u v = false).card :=
      Finset.card_le_card (aux_filter_mono hX')
    have hanti'_eq : (X'.filter fun u => e u v = false).card =
        X'.card - (X'.filter fun u => e u v).card :=
      aux_filter_false_card X' (fun u => e u v)
    have hanti_eq : (X.filter fun u => e u v = false).card =
        X.card - (X.filter fun u => e u v).card :=
      aux_filter_false_card X (fun u => e u v)
    have hleX : (X.filter fun u => e u v).card ≤ X.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    omega

/-- Lemma 1 的逐点形式。 -/
def claim_2 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ), 0 < s →
    ∀ (Px : Finset α) (Py : Finset β) (Xb : Finset α) (Yb : Finset β),
    Px ⊆ Xb → Py ⊆ Yb → IsBiplex e s Xb Yb →
    ((∀ v ∈ Py, Xb.card ≤ (Finset.univ.filter fun u => e u v).card + s) ∧
     (∀ u ∈ Px, Yb.card ≤ (Finset.univ.filter fun v => e u v).card + s))

theorem prove_claim_2 : claim_2 := by
  intro α β n1 n2 n3 n4 e s hs Px Py Xb Yb hPx hPy hb
  have hbT : IsBiplex (fun v u => e u v) s Yb Xb := ⟨hb.2, hb.1⟩
  refine ⟨?_, ?_⟩
  · intro v hv
    exact aux_bound (fun v u => e u v) s Yb Xb hbT v (hPy hv)
  · intro u hu
    exact aux_bound e s Xb Yb hb u (hPx hu)

/-- Lemma 2 按印刷版第二求和域为全部左部，整数减法。 -/
def claim_3 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ), 0 < s →
    ∀ (ubL ubR : ℕ)
    (Px : Finset α) (Py : Finset β) (Cx : Finset α) (Cy : Finset β)
    (Xb : Finset α) (Yb : Finset β),
    Px ⊆ Xb → Py ⊆ Yb → Xb ⊆ Px ∪ Cx → Yb ⊆ Py ∪ Cy →
    Px ∩ Cx = ∅ → Py ∩ Cy = ∅ →
    Xb.card ≤ ubL → Yb.card ≤ ubR →
    IsBiplex e s Xb Yb →
    (((Py.card = ubR ∨ Cy = ∅) →
      (Xb.card : ℤ) ≤ (Px.card : ℤ) +
        ((Cx.filter fun u => ∀ v ∈ Py, e u v = true).card : ℤ) +
        (∑ v ∈ Py, min ((s : ℤ) -
          ((Px.filter fun u => e u v = false).card : ℤ))
          ((Cx.filter fun u => e u v = false).card : ℤ))) ∧
     ((Px.card = ubL ∨ Cx = ∅) →
      (Yb.card : ℤ) ≤ (Py.card : ℤ) +
        ((Cy.filter fun v => ∀ u ∈ Px, e u v = true).card : ℤ) +
        (∑ u ∈ Finset.univ, min ((s : ℤ) -
          ((Py.filter fun v => e u v = false).card : ℤ))
          ((Cy.filter fun v => e u v = false).card : ℤ))))

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have hb : IsBiplex (fun u v => decide (u = 0)) 1
      ({0} : Finset (Fin 2)) ({0, 1, 2} : Finset (Fin 3)) := by
    refine ⟨?_, ?_⟩
    · intro u hu
      have hu0 : u = 0 := Finset.mem_singleton.mp hu
      subst hu0
      decide
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · decide
      · decide
      · decide
  have hbound := (h (Fin 2) (Fin 3) (fun u v => decide (u = 0)) 1 (by omega) 1 3
    ({0} : Finset (Fin 2)) ({0, 1} : Finset (Fin 3))
    (∅ : Finset (Fin 2)) ({2} : Finset (Fin 3))
    ({0} : Finset (Fin 2)) ({0, 1, 2} : Finset (Fin 3))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hb).2 (Or.inr rfl)
  change ((3 : ℤ) ≤ 2) at hbound
  omega

/-- Lemma 3 的整数下界形式。 -/
def claim_4 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ), 0 < s →
    ∀ (lb ubL ubR : ℕ), 0 < lb →
    ∀ (Px : Finset α) (Py : Finset β) (Xb : Finset α) (Yb : Finset β),
    Px ⊆ Xb → Py ⊆ Yb → IsBiplex e s Xb Yb →
    Xb.card ≤ ubL → Yb.card ≤ ubR → lb < Xb.card + Yb.card →
    ((lb : ℤ) + 1 - (ubR : ℤ) ≤ (Xb.card : ℤ) ∧
     (lb : ℤ) + 1 - (ubL : ℤ) ≤ (Yb.card : ℤ))

theorem prove_claim_4 : claim_4 := by
  intro α β n1 n2 n3 n4 e s hs lb ubL ubR hlb Px Py Xb Yb hPx hPy hb h1 h2 h3
  refine ⟨?_, ?_⟩ <;> omega

/-- Reduction 1。 -/
def claim_5 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ), 0 < s →
    ∀ (lbL lbR : ℕ) (Cx : Finset α) (Cy : Finset β),
    ((∀ u ∈ Cx, (Finset.univ.filter fun v => e u v).card + s < lbR →
       ∀ (Xb : Finset α) (Yb : Finset β), IsBiplex e s Xb Yb → u ∈ Xb →
       Yb.card < lbR) ∧
     (∀ v ∈ Cy, (Finset.univ.filter fun u => e u v).card + s < lbL →
       ∀ (Xb : Finset α) (Yb : Finset β), IsBiplex e s Xb Yb → v ∈ Yb →
       Xb.card < lbL))

theorem prove_claim_5 : claim_5 := by
  intro α β n1 n2 n3 n4 e s hs lbL lbR Cx Cy
  refine ⟨?_, ?_⟩
  · intro u hu hdeg Xb Yb hb huX
    have hbd := aux_bound e s Xb Yb hb u huX
    omega
  · intro v hv hdeg Xb Yb hb hvY
    have hbT : IsBiplex (fun v u => e u v) s Yb Xb := ⟨hb.2, hb.1⟩
    have hbd := aux_bound (fun v u => e u v) s Yb Xb hbT v hvY
    omega

/-- Reduction 3，每侧只要求对侧下界。 -/
def claim_6 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ), 0 < s →
    ∀ (lbL lbR : ℕ)
    (Px : Finset α) (Py : Finset β) (Cx : Finset α) (Cy : Finset β)
    (Xb : Finset α) (Yb : Finset β),
    Px ⊆ Xb → Py ⊆ Yb → Xb ⊆ Px ∪ Cx → Yb ⊆ Py ∪ Cy →
    Px ∩ Cx = ∅ → Py ∩ Cy = ∅ →
    IsBiplex e s Xb Yb →
    ((lbR ≤ Yb.card → Py.card + Cy.card = lbR →
       ∀ v ∈ Py ∪ Cy, v ∈ Yb) ∧
     (lbL ≤ Xb.card → Px.card + Cx.card = lbL →
       ∀ u ∈ Px ∪ Cx, u ∈ Xb))

theorem prove_claim_6 : claim_6 := by
  intro α β n1 n2 n3 n4 e s hs lbL lbR Px Py Cx Cy Xb Yb hPx hPy hXsub hYsub hdL hdR hb
  refine ⟨?_, ?_⟩
  · intro hlbR heq v hv
    have h1 : (Py ∪ Cy).card ≤ Py.card + Cy.card :=
      Finset.card_union_le _ _
    have hcard : (Py ∪ Cy).card ≤ Yb.card := by omega
    have heqset : Yb = Py ∪ Cy :=
      Finset.eq_of_subset_of_card_le hYsub hcard
    rw [heqset]
    exact hv
  · intro hlbL heq u hu
    have h1 : (Px ∪ Cx).card ≤ Px.card + Cx.card :=
      Finset.card_union_le _ _
    have hcard : (Px ∪ Cx).card ≤ Xb.card := by omega
    have heqset : Xb = Px ∪ Cx :=
      Finset.eq_of_subset_of_card_le hXsub hcard
    rw [heqset]
    exact hu

/-- Reduction 4。 -/
def claim_7 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ), 0 < s →
    ∀ (lbL lbR ubL ubR : ℕ) (Px : Finset α) (Py : Finset β),
    (lbL > ubL ∨ lbR > ubR) →
    ¬ ∃ (Xb : Finset α) (Yb : Finset β),
      IsBiplex e s Xb Yb ∧ Px ⊆ Xb ∧ Py ⊆ Yb ∧
      lbL ≤ Xb.card ∧ Xb.card ≤ ubL ∧ lbR ≤ Yb.card ∧ Yb.card ≤ ubR

theorem prove_claim_7 : claim_7 := by
  intro α β n1 n2 n3 n4 e s hs lbL lbR ubL ubR Px Py hbound hex
  obtain ⟨Xb, Yb, hb, hPx, hPy, h1, h2, h3, h4⟩ := hex
  rcases hbound with h | h <;> omega

/-- Reduction 5，整数严格不等式。 -/
def claim_8 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ), 0 < s →
    ∀ (lbL lbR : ℕ),
    ((∀ u1 u2 : α,
       ((Finset.univ.filter fun w => e u1 w && e u2 w).card : ℤ) <
         (lbR : ℤ) - 2 * (s : ℤ) →
       ∀ (Xb : Finset α) (Yb : Finset β), IsBiplex e s Xb Yb →
       u1 ∈ Xb → u2 ∈ Xb → lbR ≤ Yb.card → False) ∧
     (∀ u1 u2 : β,
       ((Finset.univ.filter fun w => e w u1 && e w u2).card : ℤ) <
         (lbL : ℤ) - 2 * (s : ℤ) →
       ∀ (Xb : Finset α) (Yb : Finset β), IsBiplex e s Xb Yb →
       u1 ∈ Yb → u2 ∈ Yb → lbL ≤ Xb.card → False))

theorem prove_claim_8 : claim_8 := by
  intro α β n1 n2 n3 n4 e s hs lbL lbR
  refine ⟨?_, ?_⟩
  · intro u1 u2 hlt Xb Yb hb hu1 hu2 hlb
    have hpair := aux_pair_bound e s Xb Yb hb u1 u2 hu1 hu2
    have hle : (Yb.filter fun w => e u1 w && e u2 w).card ≤
        (Finset.univ.filter fun w => e u1 w && e u2 w).card :=
      Finset.card_le_card (aux_filter_mono (Finset.subset_univ Yb))
    omega
  · intro u1 u2 hlt Xb Yb hb hu1 hu2 hlb
    have hbT : IsBiplex (fun v u => e u v) s Yb Xb := ⟨hb.2, hb.1⟩
    have hpair := aux_pair_bound (fun v u => e u v) s Yb Xb hbT u1 u2 hu1 hu2
    have hle : (Xb.filter fun w => e w u1 && e w u2).card ≤
        (Finset.univ.filter fun w => e w u1 && e w u2).card :=
      Finset.card_le_card (aux_filter_mono (Finset.subset_univ Xb))
    omega

def Opp9 {α β : Type} (e : α → β → Bool) : α ⊕ β → α ⊕ β → Bool
  | .inl x, .inr y => !e x y
  | .inr y, .inl x => !e x y
  | .inl _, .inl _ => false
  | .inr _, .inr _ => false

/-- Reduction 2 照印版：moreover 保留 u 与 P_R，异侧判据一般定义。 -/
def claim_9 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ), 0 < s →
    ∀ (lbL lbR : ℕ)
    (Px : Finset α) (Py : Finset β) (Cx : Finset α) (Cy : Finset β)
    (Xb : Finset α) (Yb : Finset β),
    Px ⊆ Xb → Py ⊆ Yb → Px ∩ Cx = ∅ → Py ∩ Cy = ∅ →
    IsBiplex e s Xb Yb →
    ((∀ u ∈ Px,
       ((Finset.univ.filter fun v => e u v).card : ℤ) =
         (lbR : ℤ) - (s : ℤ) →
       ((lbR ≤ Yb.card → ∀ v, e u v = true → v ∈ Yb) ∧
        ((∀ v, e u v = true → v ∈ Py) →
         ∀ x : α ⊕ β,
         Sum.elim (fun l => l ∈ Cx) (fun r => r ∈ Cy) x →
         s < (Py.filter fun w =>
           Opp9 e x (.inr w) = true).card →
         ¬ Sum.elim (fun l => l ∈ Xb) (fun r => r ∈ Yb) x))) ∧
     (lbL ≤ Xb.card →
       ∀ v ∈ Py,
       ((Finset.univ.filter fun u => e u v).card : ℤ) =
         (lbL : ℤ) - (s : ℤ) →
       ∀ u, e u v = true → u ∈ Xb))

theorem prove_claim_9 : claim_9 := by
  intro α β n1 n2 n3 n4 e s hs lbL lbR Px Py Cx Cy Xb Yb hPx hPy hdL hdR hb
  have hbT : IsBiplex (fun v u => e u v) s Yb Xb := ⟨hb.2, hb.1⟩
  refine ⟨?_, ?_⟩
  · intro u hu hdeg
    refine ⟨?_, ?_⟩
    · intro hlbR
      exact aux_forced e s lbR Xb Yb hb hlbR u (hPx hu) hdeg
    · intro hPN x hxC hxanti
      cases x with
      | inl l =>
        simp only [Opp9] at hxanti
        exact aux_not_mem_of_anti_gt e s Py Xb Yb hb hPy l hxanti
      | inr r =>
        simp [Opp9] at hxanti
  · intro hlbL v hv hdeg
    exact aux_forced (fun v u => e u v) s lbL Yb Xb hbT hlbL v (hPy hv) hdeg

/-- Reduction 2 (intended)：同步交换 u/v 与 P_R/P_L。 -/
def claim_10 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ), 0 < s →
    ∀ (lbL lbR : ℕ)
    (Px : Finset α) (Py : Finset β) (Cx : Finset α) (Cy : Finset β)
    (Xb : Finset α) (Yb : Finset β),
    Px ⊆ Xb → Py ⊆ Yb → Px ∩ Cx = ∅ → Py ∩ Cy = ∅ →
    IsBiplex e s Xb Yb →
    ((∀ u ∈ Px,
       ((Finset.univ.filter fun v => e u v).card : ℤ) =
         (lbR : ℤ) - (s : ℤ) →
       ((lbR ≤ Yb.card → ∀ v, e u v = true → v ∈ Yb) ∧
        ((∀ v, e u v = true → v ∈ Py) →
         ∀ x ∈ Cx, s < (Py.filter fun v => e x v = false).card →
           x ∉ Xb))) ∧
     (∀ v ∈ Py,
       ((Finset.univ.filter fun u => e u v).card : ℤ) =
         (lbL : ℤ) - (s : ℤ) →
       ((lbL ≤ Xb.card → ∀ u, e u v = true → u ∈ Xb) ∧
        ((∀ u, e u v = true → u ∈ Px) →
         ∀ y ∈ Cy, s < (Px.filter fun u => e u y = false).card →
           y ∉ Yb))))

theorem prove_claim_10 : claim_10 := by
  intro α β n1 n2 n3 n4 e s hs lbL lbR Px Py Cx Cy Xb Yb hPx hPy hdL hdR hb
  have hbT : IsBiplex (fun v u => e u v) s Yb Xb := ⟨hb.2, hb.1⟩
  refine ⟨?_, ?_⟩
  · intro u hu hdeg
    refine ⟨?_, ?_⟩
    · intro hlbR
      exact aux_forced e s lbR Xb Yb hb hlbR u (hPx hu) hdeg
    · intro hPN x hxC hxanti
      exact aux_not_mem_of_anti_gt e s Py Xb Yb hb hPy x hxanti
  · intro v hv hdeg
    refine ⟨?_, ?_⟩
    · intro hlbL
      exact aux_forced (fun v u => e u v) s lbL Yb Xb hbT hlbL v (hPy hv) hdeg
    · intro hPN y hyC hyanti
      exact aux_not_mem_of_anti_gt (fun v u => e u v) s Px Yb Xb hbT hPx y hyanti

/-- 单类型无向模型：异侧且不邻接为反邻居。 -/
def AntiSet {γ : Type} [DecidableEq γ] (side : γ → Bool) (adj : γ → γ → Bool)
    (S : Finset γ) (x : γ) : Finset γ :=
  S.filter fun w => side w ≠ side x ∧ adj x w = false

/-- 单类型 s-biplex。 -/
def IsBipU {γ : Type} [DecidableEq γ] (side : γ → Bool) (adj : γ → γ → Bool)
    (s : ℕ) (B : Finset γ) : Prop :=
  ∀ x ∈ B, (AntiSet side adj B x).card ≤ s

/-- 照印极大：非严格包含，含等号情形。 -/
def IsMaxPrintedU {γ : Type} [DecidableEq γ] (side : γ → Bool) (adj : γ → γ → Bool)
    (s : ℕ) (B : Finset γ) : Prop :=
  IsBipU side adj s B ∧ ∀ B' : Finset γ, B ⊆ B' → ¬ IsBipU side adj s B'

/-- PR1。 -/
def claim_11 : Prop :=
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] (side : γ → Bool) (adj : γ → γ → Bool),
    (∀ x y, adj x y = true → adj y x = true) →
    (∀ x y, adj x y = true → side y ≠ side x) →
    ∀ (s : ℕ), 0 < s →
    ∀ (P C X B : Finset γ),
    P ⊆ B → B ⊆ P ∪ C → P ∩ C = ∅ → P ∩ X = ∅ → C ∩ X = ∅ →
    IsBipU side adj s P → X = ∅ → C = ∅ →
    IsMaxPrintedU side adj s P ∧
    ∀ y : γ, y ∉ P → ¬ IsBipU side adj s (insert y P)

theorem refute_claim_11 : ¬ claim_11 := by
  intro h
  have hm := (h (Fin 1) (fun _ => false) (fun _ _ => false)
    (by simp) (by simp) 1 (by decide) Finset.univ ∅ ∅ Finset.univ
    (by simp) (by simp) (by simp) (by simp) (by simp)
    (by intro x hx; simp [AntiSet]) rfl rfl).1
  exact hm.2 _ (Finset.Subset.refl _) hm.1

/-- PR2。 -/
def claim_12 : Prop :=
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] (side : γ → Bool) (adj : γ → γ → Bool),
    (∀ x y, adj x y = true → adj y x = true) →
    (∀ x y, adj x y = true → side y ≠ side x) →
    ∀ (s k : ℕ), 0 < s → 0 < k →
    ∀ (𝒮 : Finset (Finset γ)) (P C X B : Finset γ),
    𝒮.card = k → (∀ S ∈ 𝒮, IsBipU side adj s S) →
    P ∩ C = ∅ → P ∩ X = ∅ → C ∩ X = ∅ →
    P ⊆ B → B ⊆ P ∪ C → IsBipU side adj s B →
    (∀ S ∈ 𝒮, (P ∪ C).card ≤ S.card) →
    𝒮.card = k ∧ (∀ T ∈ 𝒮, IsBipU side adj s T) ∧
      ∀ T ∈ 𝒮, B.card ≤ T.card

theorem prove_claim_12 : claim_12 := by
  intro γ n1 n2 side adj hsymm hhet s k hs hk 𝒮 P C X B hcard hSbip hd1 hd2 hd3 hPB hBsub hbB hbound
  refine ⟨hcard, hSbip, ?_⟩
  intro T hT
  exact le_trans (Finset.card_le_card hBsub) (hbound T hT)

/-- PR3。 -/
def claim_13 : Prop :=
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] (side : γ → Bool) (adj : γ → γ → Bool),
    (∀ x y, adj x y = true → adj y x = true) →
    (∀ x y, adj x y = true → side y ≠ side x) →
    ∀ (s : ℕ), 0 < s →
    ∀ (P C X B : Finset γ) (u : γ),
    P ∩ C = ∅ → P ∩ X = ∅ → C ∩ X = ∅ →
    P ⊆ B → B ⊆ P ∪ C → IsBipU side adj s B → u ∈ X →
    (((AntiSet side adj (P ∪ C) u).card < s →
      (∀ v ∈ P ∪ C, s ≤ (AntiSet side adj (P ∪ C) v).card → adj u v = true) →
      IsBipU side adj s (insert u B) ∧ ¬ IsMaxPrintedU side adj s B) ∧
     ((AntiSet side adj (P ∪ C) u).card ≤ s →
      (∀ v ∈ P ∪ C, s ≤ (AntiSet side adj (P ∪ C) v).card → adj u v = true) →
      IsBipU side adj s (insert u B) ∧ ¬ IsMaxPrintedU side adj s B))

theorem prove_claim_13 : claim_13 := by
  intro γ ft eq side adj sym het s hs P C X B u hpc hpx hcx hpb hsub hb hu
  have extend : (AntiSet side adj (P ∪ C) u).card ≤ s →
      (∀ v ∈ P ∪ C, s ≤ (AntiSet side adj (P ∪ C) v).card → adj u v = true) →
      IsBipU side adj s (insert u B) ∧ ¬ IsMaxPrintedU side adj s B := by
    intro hdeg hlink
    refine ⟨?_, fun hm => hm.2 B (Finset.Subset.refl _) hb⟩
    intro v hv
    have bound : AntiSet side adj (insert u B) v ⊆ insert u (AntiSet side adj (P ∪ C) v) := by
      intro y hy
      obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
      rcases Finset.mem_insert.mp hy with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hsub h,hy'⟩))
    rcases Finset.mem_insert.mp hv with heq | hv
    · subst v
      apply le_trans (Finset.card_le_card _) hdeg
      intro y hy
      rcases Finset.mem_insert.mp (bound hy) with h | h
      · subst y
        exact False.elim ((Finset.mem_filter.mp hy).2.1 rfl)
      · exact h
    · by_cases ht : s ≤ (AntiSet side adj (P ∪ C) v).card
      · have hed := sym u v (hlink v (hsub hv) ht)
        apply le_trans (Finset.card_le_card _) (hb v hv)
        intro y hy
        obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hy
        rcases Finset.mem_insert.mp hm with he | he
        · subst y
          simp [hed] at hn
        · exact Finset.mem_filter.mpr ⟨he,hn⟩
      · exact le_trans (Finset.card_le_card bound)
          (le_trans (Finset.card_insert_le _ _) (by omega))
  exact ⟨fun h => extend (Nat.le_of_lt h), extend⟩

/-- PR4。 -/
def claim_14 : Prop :=
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] (side : γ → Bool) (adj : γ → γ → Bool),
    (∀ x y, adj x y = true → adj y x = true) →
    (∀ x y, adj x y = true → side y ≠ side x) →
    ∀ (s : ℕ), 0 < s →
    ∀ (P C X B : Finset γ),
    P ∩ C = ∅ → P ∩ X = ∅ → C ∩ X = ∅ →
    P ⊆ B → B ⊆ P ∪ C →
    ((IsBipU side adj s (P ∪ C) →
      ∀ B' : Finset γ, P ⊆ B' → B' ⊂ P ∪ C → ¬ IsMaxPrintedU side adj s B') ∧
     ((¬ ∃ u ∈ X, (AntiSet side adj (P ∪ C) u).card ≤ s ∧
        ∀ v ∈ P ∪ C, s ≤ (AntiSet side adj (P ∪ C) v).card → adj u v = true) →
      IsBipU side adj s (P ∪ C) → IsMaxPrintedU side adj s (P ∪ C)))

theorem refute_claim_14 : ¬ claim_14 := by
  intro h
  have hh := (h (Fin 1) (fun _ => false) (fun _ _ => false)
    (by simp) (by simp) 1 (by decide) ∅ Finset.univ ∅ ∅
    (by simp) (by simp) (by simp) (by simp) (by simp)).2
  have hm := hh (by simp) (by intro x hx; simp [AntiSet])
  exact hm.2 _ (Finset.Subset.refl _) hm.1

/-- PR5。 -/
def claim_15 : Prop :=
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] (side : γ → Bool) (_adj : γ → γ → Bool)
    (lbL lbR : ℕ) (P C B : Finset γ),
    P ⊆ B → B ⊆ P ∪ C →
    (((P ∪ C).filter fun w => side w = false).card < lbL ∨
     ((P ∪ C).filter fun w => side w = true).card < lbR) →
    ¬ (lbL ≤ (B.filter fun w => side w = false).card ∧
       lbR ≤ (B.filter fun w => side w = true).card)

theorem prove_claim_15 : claim_15 := by
  intro γ n1 n2 side adj lbL lbR P C B hPB hBsub hsmall hcon
  have hleL : (B.filter fun w => side w = false).card ≤
      ((P ∪ C).filter fun w => side w = false).card :=
    Finset.card_le_card (aux_filter_mono hBsub)
  have hleR : (B.filter fun w => side w = true).card ≤
      ((P ∪ C).filter fun w => side w = true).card :=
    Finset.card_le_card (aux_filter_mono hBsub)
  rcases hsmall with h | h <;> omega

/-- PR6。 -/
def claim_16 : Prop :=
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] (side : γ → Bool) (adj : γ → γ → Bool),
    (∀ x y, adj x y = true → adj y x = true) →
    (∀ x y, adj x y = true → side y ≠ side x) →
    ∀ (s : ℕ), 0 < s →
    ∀ (P C X : Finset γ) (up : γ),
    P ∩ C = ∅ → P ∩ X = ∅ → C ∩ X = ∅ → up ∈ C →
    (∀ u ∈ P, (AntiSet side adj (P ∪ C) u).card ≤ s) →
    (∀ v ∈ C, (AntiSet side adj (P ∪ C) v).card ≤ (AntiSet side adj (P ∪ C) up).card) →
    (AntiSet side adj P up).card = 0 →
    (AntiSet side adj C up).card = s + 1 →
    ((∀ y ∈ AntiSet side adj C up,
      (AntiSet side adj (P ∪ C) y).card ≤ s + 1 ∧
      (AntiSet side adj ((P ∪ C) \ {up}) y).card ≤ s) ∧
     (∀ B : Finset γ, P ⊆ B → B ⊆ P ∪ C → up ∉ B →
       IsMaxPrintedU side adj s B → AntiSet side adj C up ⊆ B))

theorem prove_claim_16 : claim_16 := by
  intro γ ft eq side adj sym het s hs P C X up hpc hpx hcx hup hp hmax hzero hexact
  have hpiv : (AntiSet side adj (P ∪ C) up).card = s + 1 := by
    have he : AntiSet side adj (P ∪ C) up = AntiSet side adj C up := by
      unfold AntiSet at *
      rw [Finset.filter_union, Finset.card_eq_zero.mp hzero, Finset.empty_union]
    rw [he,hexact]
  refine ⟨?_, fun B _ _ _ hm => False.elim (hm.2 B (Finset.Subset.refl _) hm.1)⟩
  intro y hy
  obtain ⟨hyC,hside,hn⟩ := Finset.mem_filter.mp hy
  have h1 := hmax y hyC
  rw [hpiv] at h1
  refine ⟨h1, ?_⟩
  have hnot : adj y up = false := by
    cases h : adj y up with
    | false => rfl
    | true => have hf := sym y up h; simp [hn] at hf
  have hlt : AntiSet side adj ((P ∪ C) \ {up}) y ⊂ AntiSet side adj (P ∪ C) y := by
    constructor
    · exact aux_filter_mono Finset.sdiff_subset
    · intro h
      have hmem : up ∈ AntiSet side adj (P ∪ C) y :=
        Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr hup), Ne.symm hside,hnot⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (h hmem)).1).2 (Finset.mem_singleton_self _)
  have hcard := Finset.card_lt_card hlt
  omega

/-- BR1。 -/
def claim_17 : Prop :=
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] (side : γ → Bool) (adj : γ → γ → Bool),
    (∀ x y, adj x y = true → adj y x = true) →
    (∀ x y, adj x y = true → side y ≠ side x) →
    ∀ (s s' : ℕ), 0 < s →
    ∀ (P C X : Finset γ) (up : γ) (rank : γ → ℕ),
    P ∩ C = ∅ → P ∩ X = ∅ → C ∩ X = ∅ → up ∈ P →
    IsBipU side adj s P →
    (∀ v ∈ P, (AntiSet side adj (P ∪ C) v).card ≤ (AntiSet side adj (P ∪ C) up).card) →
    s < (AntiSet side adj (P ∪ C) up).card →
    s' + (AntiSet side adj P up).card = s →
    (∀ y ∈ AntiSet side adj C up, ∀ z ∈ AntiSet side adj C up, rank y = rank z → y = z) →
    (∀ y ∈ AntiSet side adj C up, rank y < (AntiSet side adj C up).card) →
    (s' + 1 ≤ (AntiSet side adj C up).card ∧
     (AntiSet side adj (P ∪ C) up).card =
       (AntiSet side adj P up).card + (AntiSet side adj C up).card) ∧
    ∀ B : Finset γ, P ⊆ B → B ⊆ P ∪ C → IsBipU side adj s B →
    ((AntiSet side adj C up) ∩ B).card ≤ s' ∧
    ∃! i : ℕ, i ≤ s' ∧
      (∀ y ∈ AntiSet side adj C up, rank y < i → y ∈ B) ∧
      (i < s' → ∀ y ∈ AntiSet side adj C up, rank y = i → y ∉ B) ∧
      (i = s' → ∀ y ∈ AntiSet side adj C up, s' ≤ rank y → y ∉ B)

/-- BR2。 -/
def claim_18 : Prop :=
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] (side : γ → Bool) (adj : γ → γ → Bool),
    (∀ x y, adj x y = true → adj y x = true) →
    (∀ x y, adj x y = true → side y ≠ side x) →
    ∀ (s : ℕ), 0 < s →
    ∀ (P C X B : Finset γ) (up : γ),
    P ∩ C = ∅ → P ∩ X = ∅ → C ∩ X = ∅ →
    P ⊆ B → B ⊆ P ∪ C → IsBipU side adj s B → up ∈ C →
    (∀ u ∈ P, (AntiSet side adj (P ∪ C) u).card ≤ s) →
    (∀ v ∈ C, (AntiSet side adj (P ∪ C) v).card ≤ (AntiSet side adj (P ∪ C) up).card) →
    (∃ v ∈ P ∪ C, s < (AntiSet side adj (P ∪ C) v).card) →
    (∀ v ∈ P ∪ C, (AntiSet side adj (P ∪ C) v).card ≤ (AntiSet side adj (P ∪ C) up).card) ∧
    ((insert up P ⊆ B) ∨ (up ∉ B)) ∧
    ¬ (insert up P ⊆ B ∧ up ∉ B)

theorem prove_claim_18 : claim_18 := by
  intro γ n1 n2 side adj hsymm hhet s hs P C X B up hd1 hd2 hd3 hPB hBsub hbB hupC hPC hmax hbad
  obtain ⟨w,hw,hwbad⟩ := hbad
  have hwC : w ∈ C := (Finset.mem_union.mp hw).resolve_left (fun hwP => (Nat.not_le_of_lt hwbad) (hPC w hwP))
  constructor
  · intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact le_trans (hPC v h) (le_trans (Nat.le_of_lt hwbad) (hmax w hwC))
    · exact hmax v h
  by_cases hup : up ∈ B
  · refine ⟨Or.inl ?_, ?_⟩
    · intro y hy
      simp only [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact hup
      · exact hPB hy
    · rintro ⟨h1, h2⟩
      exact h2 (h1 (Finset.mem_insert_self up P))
  · refine ⟨Or.inr hup, ?_⟩
    rintro ⟨h1, h2⟩
    exact h2 (h1 (Finset.mem_insert_self up P))

end Audit.A3382
