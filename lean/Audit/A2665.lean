import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A2665

def IsLine (F : Type) [Field F] (l : Set (F × F)) : Prop :=
  ∃ a b c : F, (a ≠ 0 ∨ b ≠ 0) ∧ l = {p : F × F | a * p.1 + b * p.2 = c}

def lineThrough (F : Type) [Field F] (p q : F × F) : Set (F × F) :=
  {r : F × F | (q.2 - p.2) * (r.1 - p.1) = (q.1 - p.1) * (r.2 - p.2)}

noncomputable def incidences (F : Type) (P : Finset (F × F)) (L : Finset (Set (F × F))) : ℕ :=
  Set.ncard {ql : (F × F) × Set (F × F) | ql.1 ∈ P ∧ ql.2 ∈ L ∧ ql.1 ∈ ql.2}

noncomputable def sumProdCard (F : Type) [Field F] (A B C : Finset F) : ℕ :=
  Set.ncard {x : F | ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, x = a + b * c}

noncomputable def prodSumCard (F : Type) [Field F] (A B C : Finset F) : ℕ :=
  Set.ncard {x : F | ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, x = a * (b + c)}

/-- Lemma 1: combinatorial point-line incidence bound over arbitrary fields. -/
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] (P : Finset (F × F)) (L : Finset (Set (F × F))),
    (∀ l ∈ L, IsLine F l) →
    (incidences F P L : ℝ) ≤
      min ((P.card : ℝ) ^ ((1 : ℝ) / 2) * (L.card : ℝ) + (P.card : ℝ))
          ((P.card : ℝ) * (L.card : ℝ) ^ ((1 : ℝ) / 2) + (L.card : ℝ))

/-- Lemma 7: Cauchy-Schwarz collision bound for a map on finite sets. -/
def claim_2 : Prop :=
  ∀ (α Z : Type) (X : Finset α) (Y : Finset Z) (φ : α → Z),
    (Set.ncard {xy : α × Z | xy.1 ∈ X ∧ xy.2 ∈ Y ∧ φ xy.1 = xy.2} : ℝ) ≤
      (Y.card : ℝ) ^ ((1 : ℝ) / 2) *
        (Set.ncard {xx : α × α | xx.1 ∈ X ∧ xx.2 ∈ X ∧ φ xx.1 = φ xx.2} : ℝ) ^ ((1 : ℝ) / 2)

/-- Lemma 8: finding a large subset covered by two small pencils. -/
def claim_3 : Prop :=
  ∀ (F : Type) [Field F] (c₁ c₂ K : ℝ),
    0 < c₁ → c₁ < c₂ →
    ∀ (P : Finset (F × F)) (L : Finset (Set (F × F))),
      (∀ l ∈ L, IsLine F l) →
      0 < P.card →
      (∀ p ∈ P,
        c₁ * K ≤ (Set.ncard {l : Set (F × F) | l ∈ L ∧ p ∈ l} : ℝ) ∧
        (Set.ncard {l : Set (F × F) | l ∈ L ∧ p ∈ l} : ℝ) ≤ c₂ * K) →
      K ≥ 4 * (L.card : ℝ) / (c₁ * (P.card : ℝ)) →
      K ≥ 8 / c₁ →
      K ^ 3 ≥ (2 : ℝ) ^ 6 * (L.card : ℝ) ^ 2 / (c₁ ^ 3 * (P.card : ℝ)) →
      ∃ p₁ ∈ P, ∃ q₁ ∈ P, p₁ ≠ q₁ ∧
        ∃ G : Finset (F × F),
          (∀ g ∈ G, g ∈ P ∧ g ∉ lineThrough F p₁ q₁) ∧
          (G.card : ℝ) ≥
            c₁ ^ 4 * K ^ 4 * (P.card : ℝ) / ((2 : ℝ) ^ 9 * (L.card : ℝ) ^ 2) ∧
          (∃ L₁ : Finset (Set (F × F)),
            L₁ ⊆ L ∧ (∀ l ∈ L₁, p₁ ∈ l) ∧ (L₁.card : ℝ) ≤ c₂ * K ∧
            (∀ g ∈ G, ∃ l ∈ L₁, g ∈ l)) ∧
          (∃ L₂ : Finset (Set (F × F)),
            L₂ ⊆ L ∧ (∀ l ∈ L₂, q₁ ∈ l) ∧ (L₂.card : ℝ) ≤ c₂ * K ∧
            (∀ g ∈ G, ∃ l ∈ L₂, g ∈ l))

/-- Corollary 11 (as printed): lower bounds for A + BC and A(B + C). -/
def claim_4 : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ →
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type) [Field F] (A B C : Finset F),
        A ≠ {0} → B ≠ {0} → C ≠ {0} →
        (ringChar F ≠ 0 →
          (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) ≤ C₀ * (ringChar F : ℝ) ^ 2) →
        c * ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) ^ ((1 : ℝ) / 2) ≤
            (sumProdCard F A B C : ℝ) ∧
        c * ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) ^ ((1 : ℝ) / 2) ≤
            (prodSumCard F A B C : ℝ)

/-- Theorem 3: improved point-line incidence bound over arbitrary fields. -/
def claim_5 : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type) [Field F] (P : Finset (F × F)) (L : Finset (Set (F × F))),
        (∀ l ∈ L, IsLine F l) →
        (P.card : ℝ) ^ ((7 : ℝ) / 8) < (L.card : ℝ) →
        (L.card : ℝ) < (P.card : ℝ) ^ ((8 : ℝ) / 7) →
        (ringChar F ≠ 0 →
          (P.card : ℝ) ^ (-2 : ℝ) * (L.card : ℝ) ^ 13 ≤ C₀ * (ringChar F : ℝ) ^ 15) →
        (incidences F P L : ℝ) ≤
          C * ((P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15))

/-- Theorem 4: point-line incidence bound on Cartesian products. -/
def claim_6 : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type) [Field F] (A B : Finset F) (L : Finset (Set (F × F))),
        (∀ l ∈ L, IsLine F l) →
        A.card ≤ B.card →
        A.card * B.card ^ 2 ≤ L.card ^ 3 →
        (ringChar F ≠ 0 →
          (A.card : ℝ) * (L.card : ℝ) ≤ C₀ * (ringChar F : ℝ) ^ 2) →
        (incidences F (A ×ˢ B) L : ℝ) ≤
          C * ((A.card : ℝ) ^ ((3 : ℝ) / 4) * (B.card : ℝ) ^ ((1 : ℝ) / 2) *
                (L.card : ℝ) ^ ((3 : ℝ) / 4) + (L.card : ℝ))

private theorem line_eq_lineThrough {F : Type} [Field F] {l : Set (F × F)}
    (hl : IsLine F l) {p q : F × F} (hpq : p ≠ q) (hp : p ∈ l) (hq : q ∈ l) :
    l = lineThrough F p q := by
  rcases hl with ⟨a, b, c, hab, rfl⟩
  have hp' : a * p.1 + b * p.2 = c := hp
  have hq' : a * q.1 + b * q.2 = c := hq
  have hdiff : a * (q.1 - p.1) + b * (q.2 - p.2) = 0 := by
    linear_combination hq' - hp'
  ext r
  show a * r.1 + b * r.2 = c ↔ (q.2 - p.2) * (r.1 - p.1) = (q.1 - p.1) * (r.2 - p.2)
  constructor
  · intro hr
    have hr' : a * (r.1 - p.1) + b * (r.2 - p.2) = 0 := by
      linear_combination hr - hp'
    have h1 : a * ((q.2 - p.2) * (r.1 - p.1) - (q.1 - p.1) * (r.2 - p.2)) = 0 := by
      linear_combination (q.2 - p.2) * hr' - (r.2 - p.2) * hdiff
    have h2 : b * ((q.2 - p.2) * (r.1 - p.1) - (q.1 - p.1) * (r.2 - p.2)) = 0 := by
      linear_combination -(q.1 - p.1) * hr' + (r.1 - p.1) * hdiff
    have hdet : (q.2 - p.2) * (r.1 - p.1) - (q.1 - p.1) * (r.2 - p.2) = 0 := by
      rcases hab with ha | hb
      · exact (mul_eq_zero.mp h1).resolve_left ha
      · exact (mul_eq_zero.mp h2).resolve_left hb
    linear_combination hdet
  · intro hr
    have hdet : (q.2 - p.2) * (r.1 - p.1) - (q.1 - p.1) * (r.2 - p.2) = 0 := by
      linear_combination hr
    have h1 : (q.1 - p.1) * (a * (r.1 - p.1) + b * (r.2 - p.2)) = 0 := by
      linear_combination (r.1 - p.1) * hdiff - b * hdet
    have h2 : (q.2 - p.2) * (a * (r.1 - p.1) + b * (r.2 - p.2)) = 0 := by
      linear_combination (r.2 - p.2) * hdiff + a * hdet
    have hne : q.1 - p.1 ≠ 0 ∨ q.2 - p.2 ≠ 0 := by
      by_contra h
      push_neg at h
      apply hpq
      ext
      · exact (sub_eq_zero.mp h.1).symm
      · exact (sub_eq_zero.mp h.2).symm
    have hr' : a * (r.1 - p.1) + b * (r.2 - p.2) = 0 := by
      rcases hne with hx | hy
      · exact (mul_eq_zero.mp h1).resolve_left hx
      · exact (mul_eq_zero.mp h2).resolve_left hy
    linear_combination hr' + hp'

private theorem line_unique_of_two_pts {F : Type} [Field F] {l₁ l₂ : Set (F × F)}
    (hl₁ : IsLine F l₁) (hl₂ : IsLine F l₂) {p q : F × F} (hpq : p ≠ q)
    (hp₁ : p ∈ l₁) (hq₁ : q ∈ l₁) (hp₂ : p ∈ l₂) (hq₂ : q ∈ l₂) : l₁ = l₂ := by
  rw [line_eq_lineThrough hl₁ hpq hp₁ hq₁, line_eq_lineThrough hl₂ hpq hp₂ hq₂]

private theorem ncard_filter_eq_card {α : Type} (S : Finset α) (P : α → Prop)
    [DecidablePred P] :
    Set.ncard {x : α | x ∈ S ∧ P x} = (S.filter P).card := by
  have hset : {x : α | x ∈ S ∧ P x} = ((S.filter P : Finset α) : Set α) := by
    ext x
    exact (Finset.mem_filter (s := S) (p := P) (a := x)).symm
  rw [hset, Set.ncard_coe_finset]

private theorem ncard_filter_prod_eq_card {α β : Type} (U : Finset α) (V : Finset β)
    (R : α → β → Prop) [DecidablePred (fun uv : α × β => R uv.1 uv.2)] :
    Set.ncard {uv : α × β | uv.1 ∈ U ∧ uv.2 ∈ V ∧ R uv.1 uv.2} =
      ((U ×ˢ V).filter (fun uv => R uv.1 uv.2)).card := by
  have hset : {uv : α × β | uv.1 ∈ U ∧ uv.2 ∈ V ∧ R uv.1 uv.2} =
      (((U ×ˢ V).filter (fun uv => R uv.1 uv.2) : Finset (α × β)) : Set (α × β)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, and_assoc]
    rfl
  rw [hset, Set.ncard_coe_finset]

private theorem sq_sum_le_card_mul_sum_sq {α : Type} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      have : ∀ j ∈ s, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := fun j _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ s, 2 * f i = 2 * ∑ i ∈ s, f i := (Finset.mul_sum s f 2).symm
    rw [h2]
    ring
  linarith

private theorem bipartite_no_K22_bound {α β : Type} (U : Finset α) (V : Finset β)
    (R : α → β → Prop)
    (hK22 : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → ∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ →
      R u₁ v₁ → R u₁ v₂ → R u₂ v₁ → ¬ R u₂ v₂) :
    (Set.ncard {uv : α × β | uv.1 ∈ U ∧ uv.2 ∈ V ∧ R uv.1 uv.2} : ℝ) ≤
      (U.card : ℝ) * (V.card : ℝ) ^ ((1 : ℝ) / 2) + (V.card : ℝ) := by
  classical
  set I : ℕ := ((U ×ˢ V).filter (fun uv => R uv.1 uv.2)).card
  have hI_eq : Set.ncard {uv : α × β | uv.1 ∈ U ∧ uv.2 ∈ V ∧ R uv.1 uv.2} = I :=
    ncard_filter_prod_eq_card U V R
  rw [hI_eq]
  let d : β → ℕ := fun v => (U.filter (fun u => R u v)).card
  have hI_sum : I = ∑ v ∈ V, d v := by
    have h1 : I = ∑ v ∈ V, ∑ u ∈ U, if R u v then 1 else 0 := by
      simp only [I, Finset.card_filter, Finset.sum_product_right]
    rw [h1]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [d, Finset.card_filter]
  have hpairs_le : ∑ v ∈ V, d v * (d v - 1) ≤ U.card ^ 2 := by
    have hstep1 : ∑ v ∈ V, d v * (d v - 1) =
        ∑ v ∈ V, ((U.filter (fun u => R u v)).offDiag).card := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    have hstep2 : ∑ v ∈ V, ((U.filter (fun u => R u v)).offDiag).card =
        ∑ p ∈ U.offDiag, (V.filter (fun v => R p.1 v ∧ R p.2 v)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      trans ∑ v ∈ V, ∑ p ∈ U.offDiag, if R p.1 v ∧ R p.2 v then 1 else 0
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext ⟨u₁, u₂⟩
        simp only [Finset.mem_offDiag, Finset.mem_filter]
        tauto
      · exact Finset.sum_comm
    have hstep3 : ∑ p ∈ U.offDiag, (V.filter (fun v => R p.1 v ∧ R p.2 v)).card ≤
        U.offDiag.card := by
      calc ∑ p ∈ U.offDiag, (V.filter (fun v => R p.1 v ∧ R p.2 v)).card
          ≤ ∑ _p ∈ U.offDiag, 1 := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [Finset.mem_offDiag] at hp
            refine Finset.card_le_one.mpr ?_
            intro v₁ hv₁ v₂ hv₂
            rw [Finset.mem_filter] at hv₁ hv₂
            by_contra hne
            exact hK22 p.1 hp.1 p.2 hp.2.1 hp.2.2 v₁ hv₁.1 v₂ hv₂.1 hne
              hv₁.2.1 hv₂.2.1 hv₁.2.2 hv₂.2.2
        _ = U.offDiag.card := by simp
    have hstep4 : U.offDiag.card ≤ U.card ^ 2 := by
      rw [Finset.offDiag_card, sq]
      exact Nat.sub_le _ _
    linarith
  have hsq_sum : ∑ v ∈ V, (d v) ^ 2 ≤ U.card ^ 2 + I := by
    have hdecomp : ∀ v ∈ V, (d v) ^ 2 = d v * (d v - 1) + d v := by
      intro v _
      cases h : d v with
      | zero => simp
      | succ k =>
        simp [sq]
        ring
    calc ∑ v ∈ V, (d v) ^ 2
        = ∑ v ∈ V, (d v * (d v - 1) + d v) := Finset.sum_congr rfl hdecomp
      _ = (∑ v ∈ V, d v * (d v - 1)) + ∑ v ∈ V, d v := Finset.sum_add_distrib
      _ = (∑ v ∈ V, d v * (d v - 1)) + I := by rw [hI_sum]
      _ ≤ U.card ^ 2 + I := Nat.add_le_add_right hpairs_le I
  have hcs : ((I : ℝ)) ^ 2 ≤ (V.card : ℝ) * ((U.card : ℝ) ^ 2 + (I : ℝ)) := by
    have h1 : (I : ℝ) = ∑ v ∈ V, (d v : ℝ) := by exact_mod_cast hI_sum
    have h2 : ∑ v ∈ V, (d v : ℝ) ^ 2 ≤ (U.card : ℝ) ^ 2 + (I : ℝ) := by
      exact_mod_cast hsq_sum
    calc (I : ℝ) ^ 2
        = (∑ v ∈ V, (d v : ℝ)) ^ 2 := by rw [h1]
      _ ≤ (V.card : ℝ) * ∑ v ∈ V, (d v : ℝ) ^ 2 := sq_sum_le_card_mul_sum_sq V (fun v => (d v : ℝ))
      _ ≤ (V.card : ℝ) * ((U.card : ℝ) ^ 2 + (I : ℝ)) := by
          gcongr
  rw [← Real.sqrt_eq_rpow]
  by_contra hgt
  push_neg at hgt
  have hV_nn : (0 : ℝ) ≤ (V.card : ℝ) := Nat.cast_nonneg _
  have hU_nn : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
  have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt (V.card : ℝ) := Real.sqrt_nonneg _
  have hsub : (U.card : ℝ) * Real.sqrt (V.card : ℝ) < (I : ℝ) - (V.card : ℝ) := by linarith
  have hpos1 : 0 ≤ (U.card : ℝ) * Real.sqrt (V.card : ℝ) := mul_nonneg hU_nn hsqrt_nn
  have hpos2 : 0 < (I : ℝ) - (V.card : ℝ) := lt_of_le_of_lt hpos1 hsub
  have hI_pos : 0 < (I : ℝ) := by linarith
  have hmul : (U.card : ℝ) ^ 2 * (V.card : ℝ) < (I : ℝ) * ((I : ℝ) - (V.card : ℝ)) := by
    have hsq : ((U.card : ℝ) * Real.sqrt (V.card : ℝ)) ^ 2 = (U.card : ℝ) ^ 2 * (V.card : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hV_nn]
    rw [← hsq, sq]
    have hle1 : (U.card : ℝ) * Real.sqrt (V.card : ℝ) ≤ (I : ℝ) := by linarith
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hle1 hsub hpos1 hI_pos
  linarith

theorem prove_claim_1 : claim_1 := by
  intro F _ P L hL
  refine le_min ?_ ?_
  · have hswap : incidences F P L =
        Set.ncard {lp : Set (F × F) × (F × F) | lp.1 ∈ L ∧ lp.2 ∈ P ∧ lp.2 ∈ lp.1} := by
      classical
      simp only [incidences]
      rw [ncard_filter_prod_eq_card P L (fun p l => p ∈ l),
        ncard_filter_prod_eq_card L P (fun l p => p ∈ l)]
      refine Finset.card_bij (fun ql _ => (ql.2, ql.1)) ?_ ?_ ?_
      · intro ⟨q, l⟩ h
        simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
        exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
      · intro ⟨q₁, l₁⟩ _ ⟨q₂, l₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.2 heq.1
      · intro ⟨l, q⟩ h
        simp only [Finset.mem_filter, Finset.mem_product] at h
        exact ⟨(q, l), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩
    rw [hswap, mul_comm ((P.card : ℝ) ^ ((1 : ℝ) / 2)) (L.card : ℝ)]
    refine bipartite_no_K22_bound L P (fun l p => p ∈ l) ?_
    intro l₁ hl₁ l₂ hl₂ hne p₁ _ p₂ _ hpne hp₁₁ hp₂₁ hp₁₂ hp₂₂
    exact hne (line_unique_of_two_pts (hL l₁ hl₁) (hL l₂ hl₂) hpne hp₁₁ hp₂₁ hp₁₂ hp₂₂)
  · simp only [incidences]
    refine bipartite_no_K22_bound P L (fun p l => p ∈ l) ?_
    intro p₁ _ p₂ _ hpne l₁ hl₁ l₂ hl₂ hlne hp₁₁ hp₁₂ hp₂₁ hp₂₂
    exact hlne (line_unique_of_two_pts (hL l₁ hl₁) (hL l₂ hl₂) hpne hp₁₁ hp₂₁ hp₁₂ hp₂₂)

theorem prove_claim_2 : claim_2 := by
  intro α Z X Y φ
  classical
  have hLHS : Set.ncard {xy : α × Z | xy.1 ∈ X ∧ xy.2 ∈ Y ∧ φ xy.1 = xy.2} =
      ∑ y ∈ Y, (X.filter (fun x => φ x = y)).card := by
    rw [ncard_filter_prod_eq_card X Y (fun x y => φ x = y)]
    simp only [Finset.card_filter, Finset.sum_product_right]
  have hRHS_le : ∑ y ∈ Y, (X.filter (fun x => φ x = y)).card ^ 2 ≤
      Set.ncard {xx : α × α | xx.1 ∈ X ∧ xx.2 ∈ X ∧ φ xx.1 = φ xx.2} := by
    rw [ncard_filter_prod_eq_card X X (fun x₁ x₂ => φ x₁ = φ x₂)]
    have hdisj : Set.PairwiseDisjoint (Y : Set Z)
        (fun y => (X.filter (fun x => φ x = y)) ×ˢ (X.filter (fun x => φ x = y))) := by
      intro y₁ _ y₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro ⟨x₁, x₂⟩ hx₁ hx₂
      simp only [Finset.mem_product, Finset.mem_filter] at hx₁ hx₂
      exact hne (hx₁.1.2.symm.trans hx₂.1.2)
    calc ∑ y ∈ Y, (X.filter (fun x => φ x = y)).card ^ 2
        = ∑ y ∈ Y, ((X.filter (fun x => φ x = y)) ×ˢ (X.filter (fun x => φ x = y))).card := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.card_product, sq]
      _ = (Y.biUnion (fun y =>
            (X.filter (fun x => φ x = y)) ×ˢ (X.filter (fun x => φ x = y)))).card := by
          rw [Finset.card_biUnion hdisj]
      _ ≤ ((X ×ˢ X).filter (fun xx => φ xx.1 = φ xx.2)).card := by
          refine Finset.card_le_card ?_
          intro ⟨x₁, x₂⟩ h
          simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter] at h ⊢
          rcases h with ⟨y, _, ⟨hx₁, hφ₁⟩, ⟨hx₂, hφ₂⟩⟩
          exact ⟨⟨hx₁, hx₂⟩, hφ₁.trans hφ₂.symm⟩
  simp only [← Real.sqrt_eq_rpow]
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : (Set.ncard {xy : α × Z | xy.1 ∈ X ∧ xy.2 ∈ Y ∧ φ xy.1 = xy.2} : ℝ) =
      ∑ y ∈ Y, ((X.filter (fun x => φ x = y)).card : ℝ) := by
    exact_mod_cast hLHS
  have h2 : ∑ y ∈ Y, ((X.filter (fun x => φ x = y)).card : ℝ) ^ 2 ≤
      (Set.ncard {xx : α × α | xx.1 ∈ X ∧ xx.2 ∈ X ∧ φ xx.1 = φ xx.2} : ℝ) := by
    exact_mod_cast hRHS_le
  calc (Set.ncard {xy : α × Z | xy.1 ∈ X ∧ xy.2 ∈ Y ∧ φ xy.1 = xy.2} : ℝ) ^ 2
      = (∑ y ∈ Y, ((X.filter (fun x => φ x = y)).card : ℝ)) ^ 2 := by rw [h1]
    _ ≤ (Y.card : ℝ) * ∑ y ∈ Y, ((X.filter (fun x => φ x = y)).card : ℝ) ^ 2 :=
        sq_sum_le_card_mul_sum_sq Y (fun y => ((X.filter (fun x => φ x = y)).card : ℝ))
    _ ≤ (Y.card : ℝ) *
        (Set.ncard {xx : α × α | xx.1 ∈ X ∧ xx.2 ∈ X ∧ φ xx.1 = φ xx.2} : ℝ) := by
        gcongr

private theorem exists_heavy_point {F : Type} [Field F]
    (P : Finset (F × F)) (L : Finset (Set (F × F))) (d : ℝ)
    (hP : 0 < P.card) (hd : 0 < d)
    (hdeg : ∀ p ∈ P, d ≤ (Set.ncard {l : Set (F × F) | l ∈ L ∧ p ∈ l} : ℝ)) :
    0 < L.card ∧
    ∃ L' : Finset (Set (F × F)), L' ⊆ L ∧
      (∀ l ∈ L', d * (P.card : ℝ) / (2 * (L.card : ℝ)) ≤
        (Set.ncard {p : F × F | p ∈ P ∧ p ∈ l} : ℝ)) ∧
      ∃ p₁ ∈ P, d / 4 ≤ (Set.ncard {l : Set (F × F) | l ∈ L' ∧ p₁ ∈ l} : ℝ) := by
  classical
  have hdeg' : ∀ p ∈ P, d ≤ ((L.filter (fun l => p ∈ l)).card : ℝ) := by
    intro p hp
    rw [← ncard_filter_eq_card L (fun l => p ∈ l)]
    exact hdeg p hp
  have hL_pos : 0 < L.card := by
    rcases Finset.card_pos.mp hP with ⟨p₀, hp₀⟩
    have h1 : d ≤ ((L.filter (fun l => p₀ ∈ l)).card : ℝ) := hdeg' p₀ hp₀
    have h2 : (0 : ℝ) < ((L.filter (fun l => p₀ ∈ l)).card : ℝ) := lt_of_lt_of_le hd h1
    have h3 : 0 < (L.filter (fun l => p₀ ∈ l)).card := by exact_mod_cast h2
    exact lt_of_lt_of_le h3 (Finset.card_filter_le _ _)
  refine ⟨hL_pos, ?_⟩
  set I : ℕ := ((P ×ˢ L).filter (fun ql => ql.1 ∈ ql.2)).card
  have hI_sum_P : I = ∑ p ∈ P, (L.filter (fun l => p ∈ l)).card := by
    simp only [I, Finset.card_filter, Finset.sum_product]
  have hI_sum_L : I = ∑ l ∈ L, (P.filter (fun p => p ∈ l)).card := by
    simp only [I, Finset.card_filter, Finset.sum_product_right]
  have hI_ge : d * (P.card : ℝ) ≤ (I : ℝ) := by
    have hcast : (I : ℝ) = ∑ p ∈ P, ((L.filter (fun l => p ∈ l)).card : ℝ) := by
      exact_mod_cast hI_sum_P
    rw [hcast]
    calc d * (P.card : ℝ) = ∑ _p ∈ P, d := by simp [mul_comm]
      _ ≤ ∑ p ∈ P, ((L.filter (fun l => p ∈ l)).card : ℝ) := Finset.sum_le_sum hdeg'
  let L' : Finset (Set (F × F)) :=
    L.filter (fun l => (I : ℝ) / (2 * (L.card : ℝ)) ≤ ((P.filter (fun p => p ∈ l)).card : ℝ))
  refine ⟨L', Finset.filter_subset _ _, ?_, ?_⟩
  · intro l hl
    have hl' : (I : ℝ) / (2 * (L.card : ℝ)) ≤ ((P.filter (fun p => p ∈ l)).card : ℝ) :=
      (Finset.mem_filter.mp hl).2
    rw [ncard_filter_eq_card P (fun p => p ∈ l)]
    have hLn : (0 : ℝ) < 2 * (L.card : ℝ) := by positivity
    calc d * (P.card : ℝ) / (2 * (L.card : ℝ))
        ≤ (I : ℝ) / (2 * (L.card : ℝ)) := by gcongr
      _ ≤ ((P.filter (fun p => p ∈ l)).card : ℝ) := hl'
  · have hI'_ge : (I : ℝ) / 2 ≤ ∑ l ∈ L', ((P.filter (fun p => p ∈ l)).card : ℝ) := by
      have hsplit : (∑ l ∈ L, ((P.filter (fun p => p ∈ l)).card : ℝ)) =
          (∑ l ∈ L', ((P.filter (fun p => p ∈ l)).card : ℝ)) +
          (∑ l ∈ L.filter (fun l => ¬ ((I : ℝ) / (2 * (L.card : ℝ)) ≤
            ((P.filter (fun p => p ∈ l)).card : ℝ))),
            ((P.filter (fun p => p ∈ l)).card : ℝ)) :=
        (Finset.sum_filter_add_sum_filter_not L _ _).symm
      have hlight : ∑ l ∈ L.filter (fun l => ¬ ((I : ℝ) / (2 * (L.card : ℝ)) ≤
          ((P.filter (fun p => p ∈ l)).card : ℝ))),
          ((P.filter (fun p => p ∈ l)).card : ℝ) ≤ (I : ℝ) / 2 := by
        calc ∑ l ∈ L.filter (fun l => ¬ ((I : ℝ) / (2 * (L.card : ℝ)) ≤
              ((P.filter (fun p => p ∈ l)).card : ℝ))),
              ((P.filter (fun p => p ∈ l)).card : ℝ)
            ≤ ∑ _l ∈ L.filter (fun l => ¬ ((I : ℝ) / (2 * (L.card : ℝ)) ≤
                ((P.filter (fun p => p ∈ l)).card : ℝ))),
                ((I : ℝ) / (2 * (L.card : ℝ))) := by
              refine Finset.sum_le_sum fun l hl => ?_
              exact le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hl).2)
          _ = ((L.filter (fun l => ¬ ((I : ℝ) / (2 * (L.card : ℝ)) ≤
                ((P.filter (fun p => p ∈ l)).card : ℝ)))).card : ℝ) *
                ((I : ℝ) / (2 * (L.card : ℝ))) := by simp
          _ ≤ (L.card : ℝ) * ((I : ℝ) / (2 * (L.card : ℝ))) := by
              have hcard : ((L.filter (fun l => ¬ ((I : ℝ) / (2 * (L.card : ℝ)) ≤
                  ((P.filter (fun p => p ∈ l)).card : ℝ)))).card : ℝ) ≤ (L.card : ℝ) := by
                exact_mod_cast Finset.card_filter_le _ _
              have hnn : 0 ≤ (I : ℝ) / (2 * (L.card : ℝ)) := by positivity
              exact mul_le_mul_of_nonneg_right hcard hnn
          _ = (I : ℝ) / 2 := by
              have hLne : (L.card : ℝ) ≠ 0 := by positivity
              field_simp
      have hcastL : (I : ℝ) = ∑ l ∈ L, ((P.filter (fun p => p ∈ l)).card : ℝ) := by
        exact_mod_cast hI_sum_L
      linarith
    have hswap : ∑ p ∈ P, ((L'.filter (fun l => p ∈ l)).card : ℝ) =
        ∑ l ∈ L', ((P.filter (fun p => p ∈ l)).card : ℝ) := by
      have hnat : ∑ p ∈ P, (L'.filter (fun l => p ∈ l)).card =
          ∑ l ∈ L', (P.filter (fun p => p ∈ l)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      exact_mod_cast hnat
    have hsum_ge : (d / 4) * (P.card : ℝ) ≤
        ∑ p ∈ P, ((L'.filter (fun l => p ∈ l)).card : ℝ) := by
      rw [hswap]
      have hP_nn : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
      linarith
    by_contra hno
    push_neg at hno
    have hlt : ∑ p ∈ P, ((L'.filter (fun l => p ∈ l)).card : ℝ) <
        ∑ _p ∈ P, (d / 4) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hP) fun p hp => ?_
      rw [← ncard_filter_eq_card L' (fun l => p ∈ l)]
      exact hno p hp
    simp only [Finset.sum_const, nsmul_eq_mul, mul_comm (P.card : ℝ) (d / 4)] at hlt
    linarith

theorem prove_claim_3 : claim_3 := by
  intro F _ c₁ c₂ K hc₁ hc₁₂ P L hL hP_pos hdeg hK1 hK2 hK3
  classical
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) hK2
  have hc₁K_pos : 0 < c₁ * K := mul_pos hc₁ hK_pos
  have hP_rpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP_pos
  rcases exists_heavy_point P L (c₁ * K) hP_pos hc₁K_pos (fun p hp => (hdeg p hp).1) with
    ⟨hL_pos, L₁, hL₁_sub, hL₁_heavy, p₁, hp₁_P, hp₁_deg⟩
  have hL_rpos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr hL_pos
  set S₁ : Finset (Set (F × F)) := L₁.filter (fun l => p₁ ∈ l)
  have hS₁_card : c₁ * K / 4 ≤ (S₁.card : ℝ) := by
    change c₁ * K / 4 ≤ ((L₁.filter (fun l => p₁ ∈ l)).card : ℝ)
    rw [← ncard_filter_eq_card L₁ (fun l => p₁ ∈ l)]
    exact hp₁_deg
  set Q : Finset (F × F) := S₁.biUnion (fun l => (P.filter (fun p => p ∈ l)).erase p₁)
  have hQ_sub : Q ⊆ P := by
    intro q hq
    simp only [Q, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter] at hq
    rcases hq with ⟨_, _, _, hqP, _⟩
    exact hqP
  have hp₁_not_Q : p₁ ∉ Q := by
    simp only [Q, Finset.mem_biUnion, Finset.mem_erase, not_exists, not_and]
    intro _ _ hne _
    exact hne rfl
  have hQ_disj : Set.PairwiseDisjoint (S₁ : Set (Set (F × F)))
      (fun l => (P.filter (fun p => p ∈ l)).erase p₁) := by
    intro l₁ hl₁ l₂ hl₂ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    simp only [Finset.mem_erase, Finset.mem_filter] at hq₁ hq₂
    have hl₁' := Finset.mem_filter.mp hl₁
    have hl₂' := Finset.mem_filter.mp hl₂
    exact hne (line_unique_of_two_pts (hL l₁ (hL₁_sub hl₁'.1)) (hL l₂ (hL₁_sub hl₂'.1))
      hq₁.1 hq₁.2.2 hl₁'.2 hq₂.2.2 hl₂'.2)
  have hQ_card : c₁ ^ 2 * K ^ 2 * (P.card : ℝ) / ((2 : ℝ) ^ 4 * (L.card : ℝ)) ≤ (Q.card : ℝ) := by
    have hcard_eq : (Q.card : ℝ) =
        ∑ l ∈ S₁, (((P.filter (fun p => p ∈ l)).erase p₁).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion hQ_disj
    rw [hcard_eq]
    have hterm : ∀ l ∈ S₁, c₁ * K * (P.card : ℝ) / (4 * (L.card : ℝ)) ≤
        (((P.filter (fun p => p ∈ l)).erase p₁).card : ℝ) := by
      intro l hl
      have hl' := Finset.mem_filter.mp hl
      have hheav : c₁ * K * (P.card : ℝ) / (2 * (L.card : ℝ)) ≤
          ((P.filter (fun p => p ∈ l)).card : ℝ) := by
        rw [← ncard_filter_eq_card P (fun p => p ∈ l)]
        exact hL₁_heavy l hl'.1
      have hp₁_mem : p₁ ∈ P.filter (fun p => p ∈ l) := Finset.mem_filter.mpr ⟨hp₁_P, hl'.2⟩
      have herase : (((P.filter (fun p => p ∈ l)).erase p₁).card : ℝ) =
          ((P.filter (fun p => p ∈ l)).card : ℝ) - 1 := by
        have hpos : 1 ≤ (P.filter (fun p => p ∈ l)).card := Finset.card_pos.mpr ⟨p₁, hp₁_mem⟩
        rw [Finset.card_erase_of_mem hp₁_mem, Nat.cast_sub hpos, Nat.cast_one]
      have hge2 : (2 : ℝ) ≤ c₁ * K * (P.card : ℝ) / (2 * (L.card : ℝ)) := by
        have hmul : 4 * (L.card : ℝ) ≤ K * (c₁ * (P.card : ℝ)) :=
          (div_le_iff₀ (mul_pos hc₁ hP_rpos)).mp hK1
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hhalf : c₁ * K * (P.card : ℝ) / (2 * (L.card : ℝ)) =
          2 * (c₁ * K * (P.card : ℝ) / (4 * (L.card : ℝ))) := by ring
      linarith
    calc c₁ ^ 2 * K ^ 2 * (P.card : ℝ) / ((2 : ℝ) ^ 4 * (L.card : ℝ))
        = (c₁ * K / 4) * (c₁ * K * (P.card : ℝ) / (4 * (L.card : ℝ))) := by ring
      _ ≤ (S₁.card : ℝ) * (c₁ * K * (P.card : ℝ) / (4 * (L.card : ℝ))) := by
          have hnn : 0 ≤ c₁ * K * (P.card : ℝ) / (4 * (L.card : ℝ)) := by positivity
          exact mul_le_mul_of_nonneg_right hS₁_card hnn
      _ = ∑ _l ∈ S₁, (c₁ * K * (P.card : ℝ) / (4 * (L.card : ℝ))) := by simp
      _ ≤ ∑ l ∈ S₁, (((P.filter (fun p => p ∈ l)).erase p₁).card : ℝ) :=
          Finset.sum_le_sum hterm
  have hQ_rpos : (0 : ℝ) < (Q.card : ℝ) := lt_of_lt_of_le (by positivity) hQ_card
  have hQ_pos : 0 < Q.card := Nat.cast_pos.mp hQ_rpos
  rcases exists_heavy_point Q L (c₁ * K) hQ_pos hc₁K_pos
      (fun q hq => (hdeg q (hQ_sub hq)).1) with
    ⟨_, L₂, hL₂_sub, hL₂_heavy, q₁, hq₁_Q, hq₁_deg⟩
  have hq₁_P : q₁ ∈ P := hQ_sub hq₁_Q
  have hp₁q₁_ne : p₁ ≠ q₁ := fun h => hp₁_not_Q (h ▸ hq₁_Q)
  set S₂ : Finset (Set (F × F)) := (L₂.filter (fun l => q₁ ∈ l)).erase (lineThrough F p₁ q₁)
  have hS₂_card : c₁ * K / 8 ≤ (S₂.card : ℝ) := by
    have hfull : c₁ * K / 4 ≤ ((L₂.filter (fun l => q₁ ∈ l)).card : ℝ) := by
      rw [← ncard_filter_eq_card L₂ (fun l => q₁ ∈ l)]
      exact hq₁_deg
    have herase : ((L₂.filter (fun l => q₁ ∈ l)).card : ℝ) - 1 ≤ (S₂.card : ℝ) := by
      dsimp only [S₂]
      by_cases hmem : lineThrough F p₁ q₁ ∈ L₂.filter (fun l => q₁ ∈ l)
      · have hpos : 1 ≤ (L₂.filter (fun l => q₁ ∈ l)).card := Finset.card_pos.mpr ⟨_, hmem⟩
        rw [Finset.card_erase_of_mem hmem, Nat.cast_sub hpos, Nat.cast_one]
      · rw [Finset.erase_eq_of_notMem hmem]
        linarith
    have hc₁K_ge8 : (8 : ℝ) ≤ c₁ * K := by
      have hmul : 8 ≤ K * c₁ := (div_le_iff₀ hc₁).mp hK2
      linarith
    linarith
  set G : Finset (F × F) := S₂.biUnion (fun l => (Q.filter (fun q => q ∈ l)).erase q₁)
  have hG_disj : Set.PairwiseDisjoint (S₂ : Set (Set (F × F)))
      (fun l => (Q.filter (fun q => q ∈ l)).erase q₁) := by
    intro l₁ hl₁ l₂ hl₂ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro g hg₁ hg₂
    simp only [Finset.mem_erase, Finset.mem_filter] at hg₁ hg₂
    have hl₁' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hl₁)
    have hl₂' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hl₂)
    exact hne (line_unique_of_two_pts (hL l₁ (hL₂_sub hl₁'.1)) (hL l₂ (hL₂_sub hl₂'.1))
      hg₁.1 hg₁.2.2 hl₁'.2 hg₂.2.2 hl₂'.2)
  have hG_card : c₁ ^ 4 * K ^ 4 * (P.card : ℝ) / ((2 : ℝ) ^ 9 * (L.card : ℝ) ^ 2) ≤
      (G.card : ℝ) := by
    have hcard_eq : (G.card : ℝ) =
        ∑ l ∈ S₂, (((Q.filter (fun q => q ∈ l)).erase q₁).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion hG_disj
    rw [hcard_eq]
    have hge2 : (2 : ℝ) ≤ c₁ * K * (Q.card : ℝ) / (2 * (L.card : ℝ)) := by
      have hK3' : (2 : ℝ) ^ 6 * (L.card : ℝ) ^ 2 ≤ K ^ 3 * (c₁ ^ 3 * (P.card : ℝ)) :=
        (div_le_iff₀ (mul_pos (pow_pos hc₁ 3) hP_rpos)).mp hK3
      have hstep : (2 : ℝ) ≤
          c₁ * K * (c₁ ^ 2 * K ^ 2 * (P.card : ℝ) / ((2 : ℝ) ^ 4 * (L.card : ℝ))) /
            (2 * (L.card : ℝ)) := by
        have heq : c₁ * K * (c₁ ^ 2 * K ^ 2 * (P.card : ℝ) / ((2 : ℝ) ^ 4 * (L.card : ℝ))) /
            (2 * (L.card : ℝ)) =
            K ^ 3 * (c₁ ^ 3 * (P.card : ℝ)) / ((2 : ℝ) ^ 5 * (L.card : ℝ) ^ 2) := by ring
        rw [heq, le_div_iff₀ (by positivity)]
        linarith
      calc (2 : ℝ)
          ≤ c₁ * K * (c₁ ^ 2 * K ^ 2 * (P.card : ℝ) / ((2 : ℝ) ^ 4 * (L.card : ℝ))) /
              (2 * (L.card : ℝ)) := hstep
        _ ≤ c₁ * K * (Q.card : ℝ) / (2 * (L.card : ℝ)) := by gcongr
    have hterm : ∀ l ∈ S₂, c₁ * K * (Q.card : ℝ) / (4 * (L.card : ℝ)) ≤
        (((Q.filter (fun q => q ∈ l)).erase q₁).card : ℝ) := by
      intro l hl
      have hl' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hl)
      have hheav : c₁ * K * (Q.card : ℝ) / (2 * (L.card : ℝ)) ≤
          ((Q.filter (fun q => q ∈ l)).card : ℝ) := by
        rw [← ncard_filter_eq_card Q (fun q => q ∈ l)]
        exact hL₂_heavy l hl'.1
      have hq₁_mem : q₁ ∈ Q.filter (fun q => q ∈ l) := Finset.mem_filter.mpr ⟨hq₁_Q, hl'.2⟩
      have herase : (((Q.filter (fun q => q ∈ l)).erase q₁).card : ℝ) =
          ((Q.filter (fun q => q ∈ l)).card : ℝ) - 1 := by
        have hpos : 1 ≤ (Q.filter (fun q => q ∈ l)).card := Finset.card_pos.mpr ⟨q₁, hq₁_mem⟩
        rw [Finset.card_erase_of_mem hq₁_mem, Nat.cast_sub hpos, Nat.cast_one]
      have hhalf : c₁ * K * (Q.card : ℝ) / (2 * (L.card : ℝ)) =
          2 * (c₁ * K * (Q.card : ℝ) / (4 * (L.card : ℝ))) := by ring
      linarith
    calc c₁ ^ 4 * K ^ 4 * (P.card : ℝ) / ((2 : ℝ) ^ 9 * (L.card : ℝ) ^ 2)
        = (c₁ * K / 8) *
            (c₁ * K * (c₁ ^ 2 * K ^ 2 * (P.card : ℝ) / ((2 : ℝ) ^ 4 * (L.card : ℝ))) /
              (4 * (L.card : ℝ))) := by ring
      _ ≤ (c₁ * K / 8) * (c₁ * K * (Q.card : ℝ) / (4 * (L.card : ℝ))) := by gcongr
      _ ≤ (S₂.card : ℝ) * (c₁ * K * (Q.card : ℝ) / (4 * (L.card : ℝ))) := by
          have hnn : 0 ≤ c₁ * K * (Q.card : ℝ) / (4 * (L.card : ℝ)) := by positivity
          exact mul_le_mul_of_nonneg_right hS₂_card hnn
      _ = ∑ _l ∈ S₂, (c₁ * K * (Q.card : ℝ) / (4 * (L.card : ℝ))) := by simp
      _ ≤ ∑ l ∈ S₂, (((Q.filter (fun q => q ∈ l)).erase q₁).card : ℝ) :=
          Finset.sum_le_sum hterm
  refine ⟨p₁, hp₁_P, q₁, hq₁_P, hp₁q₁_ne, G, ?_, hG_card, ?_, ?_⟩
  · intro g hg
    simp only [G, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter] at hg
    rcases hg with ⟨l, hlS₂, hgq₁, hgQ, hgl⟩
    refine ⟨hQ_sub hgQ, ?_⟩
    intro hline
    have hlne : l ≠ lineThrough F p₁ q₁ := (Finset.mem_erase.mp hlS₂).1
    have hl' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hlS₂)
    have hisLine_pq : IsLine F (lineThrough F p₁ q₁) := by
      refine ⟨q₁.2 - p₁.2, -(q₁.1 - p₁.1), (q₁.2 - p₁.2) * p₁.1 - (q₁.1 - p₁.1) * p₁.2, ?_, ?_⟩
      · by_contra h
        push_neg at h
        apply hp₁q₁_ne
        ext
        · exact (sub_eq_zero.mp (neg_eq_zero.mp h.2)).symm
        · exact (sub_eq_zero.mp h.1).symm
      · ext r
        show (q₁.2 - p₁.2) * (r.1 - p₁.1) = (q₁.1 - p₁.1) * (r.2 - p₁.2) ↔
          (q₁.2 - p₁.2) * r.1 + -(q₁.1 - p₁.1) * r.2 =
            (q₁.2 - p₁.2) * p₁.1 - (q₁.1 - p₁.1) * p₁.2
        constructor <;> intro h <;> linear_combination h
    have hq₁_on_pq : q₁ ∈ lineThrough F p₁ q₁ := by
      show (q₁.2 - p₁.2) * (q₁.1 - p₁.1) = (q₁.1 - p₁.1) * (q₁.2 - p₁.2)
      ring
    exact hlne (line_unique_of_two_pts (hL l (hL₂_sub hl'.1)) hisLine_pq hgq₁ hgl hl'.2 hline hq₁_on_pq)
  · refine ⟨L.filter (fun l => p₁ ∈ l), Finset.filter_subset _ _,
      fun l hl => (Finset.mem_filter.mp hl).2, ?_, ?_⟩
    · rw [← ncard_filter_eq_card L (fun l => p₁ ∈ l)]
      exact (hdeg p₁ hp₁_P).2
    · intro g hg
      simp only [G, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter] at hg
      rcases hg with ⟨_, _, _, hgQ, _⟩
      simp only [Q, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter] at hgQ
      rcases hgQ with ⟨l, hlS₁, _, _, hgl⟩
      have hl' := Finset.mem_filter.mp hlS₁
      exact ⟨l, Finset.mem_filter.mpr ⟨hL₁_sub hl'.1, hl'.2⟩, hgl⟩
  · refine ⟨L.filter (fun l => q₁ ∈ l), Finset.filter_subset _ _,
      fun l hl => (Finset.mem_filter.mp hl).2, ?_, ?_⟩
    · rw [← ncard_filter_eq_card L (fun l => q₁ ∈ l)]
      exact (hdeg q₁ hq₁_P).2
    · intro g hg
      simp only [G, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter] at hg
      rcases hg with ⟨l, hlS₂, _, _, hgl⟩
      have hl' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hlS₂)
      exact ⟨l, Finset.mem_filter.mpr ⟨hL₂_sub hl'.1, hl'.2⟩, hgl⟩

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  rcases h 1 zero_lt_one with ⟨c, hc, hbound⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / c) ^ 2 + 1)
  have hN_pos : 0 < N := by
    have hpos : (0 : ℝ) < (1 / c) ^ 2 + 1 := by positivity
    exact_mod_cast lt_trans hpos hN
  let A : Finset ℚ := (Finset.Icc 1 N).image (fun k : ℕ => (k : ℚ))
  let B : Finset ℚ := {1}
  let C : Finset ℚ := {-1}
  have hA_card : A.card = N := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    omega
  have hA_ne : A ≠ {0} := by
    intro heq
    have h1 : (1 : ℚ) ∈ A := by
      simp only [A, Finset.mem_image, Finset.mem_Icc]
      exact ⟨1, ⟨le_refl 1, hN_pos⟩, by norm_num⟩
    rw [heq, Finset.mem_singleton] at h1
    norm_num at h1
  have hB_ne : B ≠ {0} := by
    intro heq
    have h1 : (1 : ℚ) ∈ B := Finset.mem_singleton_self 1
    rw [heq, Finset.mem_singleton] at h1
    norm_num at h1
  have hC_ne : C ≠ {0} := by
    intro heq
    have h1 : (-1 : ℚ) ∈ C := Finset.mem_singleton_self (-1)
    rw [heq, Finset.mem_singleton] at h1
    norm_num at h1
  have hchar : ringChar ℚ = 0 := ringChar.eq_zero
  have hspec := (hbound ℚ A B C hA_ne hB_ne hC_ne (fun hne => absurd hchar hne)).2
  have hprod_eq : prodSumCard ℚ A B C = 1 := by
    have hset : {x : ℚ | ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, x = a * (b + c)} = {0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, B, C, Finset.mem_singleton]
      constructor
      · rintro ⟨a, _, b, rfl, c, rfl, rfl⟩
        ring
      · rintro rfl
        have h1 : (1 : ℚ) ∈ A := by
          simp only [A, Finset.mem_image, Finset.mem_Icc]
          exact ⟨1, ⟨le_refl 1, hN_pos⟩, by norm_num⟩
        exact ⟨1, h1, 1, rfl, -1, rfl, by ring⟩
    rw [prodSumCard, hset, Set.ncard_singleton]
  rw [hA_card, hprod_eq] at hspec
  simp only [B, C, Finset.card_singleton, Nat.cast_one, mul_one] at hspec
  rw [← Real.sqrt_eq_rpow] at hspec
  have h1 : (1 / c) < Real.sqrt (N : ℝ) := by
    have hlt : (1 / c) ^ 2 < (N : ℝ) := by linarith
    have hnn : (0 : ℝ) ≤ 1 / c := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  have h2 : 1 < c * Real.sqrt (N : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left h1 hc
    field_simp at hmul
    exact hmul
  linarith

end Audit.A2665
