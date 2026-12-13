import Mathlib.Algebra.CharP.Basic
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

namespace Audit.A3254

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

noncomputable def sumSetCard (F : Type) [Field F] (A B : Finset F) : ℕ :=
  Set.ncard {x : F | ∃ a ∈ A, ∃ b ∈ B, x = a + b}

noncomputable def prodSetCard (F : Type) [Field F] (A B : Finset F) : ℕ :=
  Set.ncard {x : F | ∃ a ∈ A, ∃ b ∈ B, x = a * b}

noncomputable def prodShiftCard (F : Type) [Field F] (A : Finset F) : ℕ :=
  Set.ncard {x : F | ∃ a ∈ A, ∃ b ∈ A, x = a * (b + 1)}

noncomputable def expPolyCard (F : Type) [Field F] (A B : Finset F) : ℕ :=
  Set.ncard {z : F | ∃ a ∈ A, ∃ b ∈ B, z = a ^ 2 + a * b}

def sqDist (F : Type) [Field F] (q r : F × F) : F :=
  (q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2

def distSet (F : Type) [Field F] (P : Finset (F × F)) : Set F :=
  {d : F | ∃ q ∈ P, ∃ r ∈ P, d = sqDist F q r}

def pinnedDistSet (F : Type) [Field F] (q : F × F) (P : Finset (F × F)) : Set F :=
  {d : F | ∃ r ∈ P, d = sqDist F q r}

def IsVerticalLine (F : Type) [Field F] (l : Set (F × F)) : Prop :=
  ∃ c : F, l = {p : F × F | p.1 = c}

def nonVertLine (F : Type) [Field F] (s t : F) : Set (F × F) :=
  {p : F × F | p.2 = s * p.1 + t}

def claim_7 : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ →
    (∃ c : ℝ, 0 < c ∧
      ∀ (F : Type) [Field F] (A : Finset F),
        (ringChar F ≠ 0 → (A.card : ℝ) ≤ C₀ * (ringChar F : ℝ) ^ ((5 : ℝ) / 8)) →
        c * (A.card : ℝ) ^ ((6 : ℝ) / 5) ≤
          max (sumSetCard F A A : ℝ) (prodSetCard F A A : ℝ)) ∧
    (∀ K : ℝ, 0 < K →
      ∃ c : ℝ, 0 < c ∧
        ∀ (F : Type) [Field F] (A : Finset F),
          (ringChar F ≠ 0 → (A.card : ℝ) ≤ C₀ * (ringChar F : ℝ) ^ ((5 : ℝ) / 8)) →
          ((sumSetCard F A A : ℝ) ≤ K * (A.card : ℝ) →
            c * (A.card : ℝ) ^ ((3 : ℝ) / 2) ≤ (prodSetCard F A A : ℝ)) ∧
          ((prodSetCard F A A : ℝ) ≤ K * (A.card : ℝ) →
            c * (A.card : ℝ) ^ ((3 : ℝ) / 2) ≤ (sumSetCard F A A : ℝ)))

def claim_8 : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ →
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type) [Field F] (A : Finset F),
        (ringChar F ≠ 0 → (A.card : ℝ) ≤ C₀ * (ringChar F : ℝ) ^ ((5 : ℝ) / 8)) →
        c * (A.card : ℝ) ^ ((6 : ℝ) / 5) ≤ (prodShiftCard F A : ℝ)

def claim_9 : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ →
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type) [Field F] (A B : Finset F),
        A ≠ {0} →
        (ringChar F ≠ 0 →
          (A.card : ℝ) ^ 2 * (B.card : ℝ) ≤ C₀ * (ringChar F : ℝ) ^ 2) →
        c * min ((A.card : ℝ) ^ ((1 : ℝ) / 2) * (B.card : ℝ) ^ ((3 : ℝ) / 4))
                ((B.card : ℝ) ^ 2) ≤
          (expPolyCard F A B : ℝ)

def claim_10 : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ →
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type) [Field F] (P : Finset (F × F)),
        0 < P.card →
        (ringChar F ≠ 0 → (P.card : ℝ) ≤ C₀ * (ringChar F : ℝ) ^ ((15 : ℝ) / 11)) →
        ((∃ i : F, i ^ 2 = -1) → distSet F P ≠ {0}) →
        (∃ q ∈ P, c * (P.card : ℝ) ^ ((8 : ℝ) / 15) ≤ (Set.ncard (pinnedDistSet F q P) : ℝ)) ∧
        c * (P.card : ℝ) ^ ((8 : ℝ) / 15) ≤ (Set.ncard (distSet F P) : ℝ)

def claim_11 : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ →
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type) [Field F] (P : Finset (F × F)),
        (ringChar F ≠ 0 → (P.card : ℝ) ≤ C₀ * (ringChar F : ℝ) ^ ((7 : ℝ) / 6)) →
        (∃ l : Set (F × F), IsLine F l ∧
          c * (P.card : ℝ) ≤ (Set.ncard {p : F × F | p ∈ P ∧ p ∈ l} : ℝ)) ∨
        c * (P.card : ℝ) ^ ((8 : ℝ) / 7) ≤
          (Set.ncard {l : Set (F × F) | IsLine F l ∧
            2 ≤ Set.ncard {p : F × F | p ∈ P ∧ p ∈ l}} : ℝ)

def claim_12 : Prop :=
  ∀ (F : Type) [Field F] (a c : ℕ),
    (ringChar F ≠ 0 → 2 * a * c < ringChar F) →
    let P : Set (F × F) :=
      {p : F × F | ∃ i ∈ Finset.Icc 1 a, ∃ j ∈ Finset.Icc 1 (2 * a * c), p = ((i : F), (j : F))}
    let L : Set (Set (F × F)) :=
      {l : Set (F × F) | ∃ s ∈ Finset.Icc 1 c, ∃ t ∈ Finset.Icc 1 (a * c), l = nonVertLine F (s : F) (t : F)}
    Set.ncard P = 2 * a ^ 2 * c ∧
    Set.ncard L = a * c ^ 2 ∧
    (∀ l ∈ L, Set.ncard {p : F × F | p ∈ P ∧ p ∈ l} = a) ∧
    Set.ncard {ql : (F × F) × Set (F × F) | ql.1 ∈ P ∧ ql.2 ∈ L ∧ ql.1 ∈ ql.2} = a ^ 2 * c ^ 2

def claim_13 : Prop :=
  ∀ (F : Type) [Field F] (A B : Finset F) (Lstar : Finset (F × F)),
    A.card ≤ B.card →
    A.card * B.card ^ 2 ≤ Lstar.card ^ 3 →
    B.card ^ 2 ≤ A.card * Lstar.card →
    let L : Set (Set (F × F)) := {l | ∃ st ∈ Lstar, l = nonVertLine F st.1 st.2}
    (∀ q : F × F,
      (Set.ncard {l : Set (F × F) | l ∈ L ∧ q ∈ l} : ℝ) ≤
        (A.card : ℝ) ^ ((1 : ℝ) / 2) * (Lstar.card : ℝ) ^ ((1 : ℝ) / 2)) →
    (∀ s : F,
      (Set.ncard {st : F × F | st ∈ Lstar ∧ st.1 = s} : ℝ) ≤
        (A.card : ℝ) ^ ((1 : ℝ) / 2) * (Lstar.card : ℝ) ^ ((1 : ℝ) / 2)) →
    let E : Set ((F × (F × F)) × (F × (F × F))) :=
      {p | p.1.1 ∈ A ∧ p.1.2 ∈ Lstar ∧ p.2.1 ∈ A ∧ p.2.2 ∈ Lstar ∧
           p.1.1 * p.1.2.1 + p.1.2.2 = p.2.1 * p.2.2.1 + p.2.2.2}
    (Set.ncard {ql : (F × F) × Set (F × F) | ql.1 ∈ A ×ˢ B ∧ ql.2 ∈ L ∧ ql.1 ∈ ql.2} : ℝ) =
      (B.card : ℝ) ^ ((1 : ℝ) / 2) * (Set.ncard E : ℝ) ^ ((1 : ℝ) / 2)

def claim_14 : Prop :=
  ∀ (F : Type) [Field F] (A B : Finset F) (L : Finset (Set (F × F))),
    (∀ l ∈ L, IsLine F l) →
    (Set.ncard {ql : (F × F) × Set (F × F) |
      ql.1 ∈ A ×ˢ B ∧ ql.2 ∈ L ∧ IsVerticalLine F ql.2 ∧ ql.1 ∈ ql.2} ≤ A.card * B.card) ∧
    (A.card * B.card ^ 2 ≤ L.card ^ 3 →
      (A.card : ℝ) * (B.card : ℝ) ≤
        (A.card : ℝ) ^ ((3 : ℝ) / 4) * (B.card : ℝ) ^ ((1 : ℝ) / 2) * (L.card : ℝ) ^ ((3 : ℝ) / 4))

def claim_15 : Prop :=
  ∀ (F : Type) [Field F] (A B : Finset F) (L : Finset (Set (F × F))),
    (∀ l ∈ L, IsLine F l ∧ ¬ IsVerticalLine F l) →
    incidences F (A ×ˢ B) L ≤ A.card * L.card ∧
    ((A.card : ℝ) * (L.card : ℝ) < (B.card : ℝ) ^ 2 →
      (incidences F (A ×ˢ B) L : ℝ) ≤
        (A.card : ℝ) ^ ((3 : ℝ) / 4) * (B.card : ℝ) ^ ((1 : ℝ) / 2) * (L.card : ℝ) ^ ((3 : ℝ) / 4))

def claim_16 : Prop :=
  ∀ (F : Type) [Field F] (A : Finset F) (Lstar : Finset (F × F)),
    let R : Set (F × (F × F)) := {p | p.1 ∈ A ∧ p.2 ∈ Lstar}
    let S : Set (Set (F × (F × F))) :=
      {pl | ∃ x' ∈ A, ∃ st ∈ Lstar,
        pl = {q : F × (F × F) | q.1 * st.1 + st.2 = x' * q.2.1 + q.2.2}}
    let E : Set ((F × (F × F)) × (F × (F × F))) :=
      {p | p.1.1 ∈ A ∧ p.1.2 ∈ Lstar ∧ p.2.1 ∈ A ∧ p.2.2 ∈ Lstar ∧
           p.1.1 * p.1.2.1 + p.1.2.2 = p.2.1 * p.2.2.1 + p.2.2.2}
    Set.ncard R = A.card * Lstar.card ∧
    Set.ncard S = A.card * Lstar.card ∧
    Set.ncard E = Set.ncard {rp : (F × (F × F)) × Set (F × (F × F)) |
      rp.1 ∈ R ∧ rp.2 ∈ S ∧ rp.1 ∈ rp.2}

def claim_17 : Prop :=
  ∀ (F : Type) [Field F] (P : Finset (F × F)) (L : Finset (Set (F × F))),
    (∀ l ∈ L, IsLine F l) →
    (L.card : ℝ) ^ ((4 : ℝ) / 11) < (P.card : ℝ) →
    (P.card : ℝ) < (L.card : ℝ) ^ ((7 : ℝ) / 8) →
    (incidences F P L : ℝ) ≤ (P.card : ℝ) * (L.card : ℝ) ^ ((1 : ℝ) / 2) + (L.card : ℝ) ∧
    (P.card : ℝ) * (L.card : ℝ) ^ ((1 : ℝ) / 2) + (L.card : ℝ) ≤
      2 * (P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15)

def claim_18 : Prop :=
  ∀ (F : Type) [Field F] (A B : Finset F),
    let E : Set ((F × F) × (F × F)) :=
      {p | p.1 ∈ A ×ˢ B ∧ p.2 ∈ A ×ˢ B ∧
           p.1.1 ^ 2 + p.1.1 * p.1.2 = p.2.1 ^ 2 + p.2.1 * p.2.2}
    (A.card : ℝ) * (B.card : ℝ) ≤
      (expPolyCard F A B : ℝ) ^ ((1 : ℝ) / 2) * (Set.ncard E : ℝ) ^ ((1 : ℝ) / 2)

def claim_19 : Prop :=
  ∀ (F : Type) [Field F] (A B C : Finset F),
    let P : Set (F × F) :=
      {p : F × F | p.1 ∈ C ∧ ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, p.2 = a + b * c}
    let L : Set (Set (F × F)) :=
      {l : Set (F × F) | ∃ a ∈ A, ∃ b ∈ B, l = {p : F × F | p.2 = a + b * p.1}}
    Set.ncard L = A.card * B.card ∧
    (∀ l ∈ L, Set.ncard {p : F × F | p ∈ P ∧ p ∈ l} = C.card) ∧
    Set.ncard {ql : (F × F) × Set (F × F) | ql.1 ∈ P ∧ ql.2 ∈ L ∧ ql.1 ∈ ql.2} =
      A.card * B.card * C.card

def claim_20 : Prop :=
  ∀ (F : Type) [Field F] (A B : Finset F),
    (0 : F) ∉ A →
    let L : Set (Set (F × F)) :=
      {l : Set (F × F) | ∃ a ∈ A, ∃ b ∈ B, l = {p : F × F | p.2 = a * (b + p.1)}}
    Set.ncard L = A.card * B.card

def claim_21 : Prop :=
  ∀ (F : Type) [Field F] (P : Finset (F × F)) (q : F × F),
    q ∈ P →
    ((Set.ncard {rd : (F × F) × F | rd.1 ∈ P ∧ rd.2 ∈ pinnedDistSet F q P ∧
        sqDist F q rd.1 = rd.2 ∧ rd.2 ≠ 0} : ℝ) ^ 2) /
      (Set.ncard (pinnedDistSet F q P) : ℝ) ≤
    (Set.ncard {rs : (F × F) × (F × F) | rs.1 ∈ P ∧ rs.2 ∈ P ∧
      sqDist F q rs.1 = sqDist F q rs.2 ∧ sqDist F q rs.1 ≠ 0} : ℝ)

private theorem nat_cast_inj_lt_char {F : Type} [Field F] {N : ℕ}
    (hN : ringChar F ≠ 0 → N < ringChar F)
    {x y : ℕ} (hx : x ≤ N) (hy : y ≤ N) (heq : (x : F) = (y : F)) : x = y := by
  rcases le_total x y with hxy | hyx
  · have hsub : ((y - x : ℕ) : F) = 0 := by
      rw [Nat.cast_sub hxy, heq, sub_self]
    have hdvd : ringChar F ∣ (y - x) := (ringChar.spec F (y - x)).mp hsub
    by_cases h0 : ringChar F = 0
    · rw [h0, zero_dvd_iff] at hdvd; omega
    · have hsub_lt : y - x < ringChar F := by have := hN h0; omega
      have hzero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hsub_lt
      omega
  · have hsub : ((x - y : ℕ) : F) = 0 := by
      rw [Nat.cast_sub hyx, heq, sub_self]
    have hdvd : ringChar F ∣ (x - y) := (ringChar.spec F (x - y)).mp hsub
    by_cases h0 : ringChar F = 0
    · rw [h0, zero_dvd_iff] at hdvd; omega
    · have hsub_lt : x - y < ringChar F := by have := hN h0; omega
      have hzero : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hsub_lt
      omega

private theorem nonVertLine_inj {F : Type} [Field F] {s₁ t₁ s₂ t₂ : F}
    (h : nonVertLine F s₁ t₁ = nonVertLine F s₂ t₂) : s₁ = s₂ ∧ t₁ = t₂ := by
  have h0 : (0, t₁) ∈ nonVertLine F s₂ t₂ := by
    rw [← h]; show t₁ = s₁ * 0 + t₁; ring
  have ht : t₁ = t₂ := by
    change t₁ = s₂ * 0 + t₂ at h0
    linear_combination h0
  have h1 : (1, s₁ + t₁) ∈ nonVertLine F s₂ t₂ := by
    rw [← h]; show s₁ + t₁ = s₁ * 1 + t₁; ring
  have hs : s₁ = s₂ := by
    change s₁ + t₁ = s₂ * 1 + t₂ at h1
    linear_combination h1 - ht
  exact ⟨hs, ht⟩

theorem prove_claim_12 : claim_12 := by
  classical
  intro F _ a c hchar
  dsimp only
  let P_fin : Finset (F × F) :=
    ((Finset.Icc 1 a) ×ˢ (Finset.Icc 1 (2 * a * c))).image (fun p : ℕ × ℕ => ((p.1 : F), (p.2 : F)))
  let L_fin : Finset (Set (F × F)) :=
    ((Finset.Icc 1 c) ×ˢ (Finset.Icc 1 (a * c))).image (fun p : ℕ × ℕ => nonVertLine F (p.1 : F) (p.2 : F))
  have hP_eq : {p : F × F | ∃ i ∈ Finset.Icc 1 a, ∃ j ∈ Finset.Icc 1 (2 * a * c),
      p = ((i : F), (j : F))} = (P_fin : Set (F × F)) := by
    ext p
    simp only [Set.mem_setOf_eq, Finset.mem_coe, P_fin, Finset.mem_image, Finset.mem_product,
      Prod.exists]
    constructor
    · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨i, j, ⟨hi, hj⟩, rfl⟩
    · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩; exact ⟨i, hi, j, hj, rfl⟩
  have hL_eq : {l : Set (F × F) | ∃ s ∈ Finset.Icc 1 c, ∃ t ∈ Finset.Icc 1 (a * c),
      l = nonVertLine F (s : F) (t : F)} = (L_fin : Set (Set (F × F))) := by
    ext l
    simp only [Set.mem_setOf_eq, Finset.mem_coe, L_fin, Finset.mem_image, Finset.mem_product,
      Prod.exists]
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩; exact ⟨s, t, ⟨hs, ht⟩, rfl⟩
    · rintro ⟨s, t, ⟨hs, ht⟩, rfl⟩; exact ⟨s, hs, t, ht, rfl⟩
  rw [hP_eq, hL_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
  by_cases hzero : a = 0 ∨ c = 0
  · rcases hzero with rfl | rfl
    · have hP0 : P_fin = ∅ := by simp [P_fin]
      have hL0 : L_fin = ∅ := by simp [L_fin]
      rw [hP0, hL0]
      simp
    · have hP0 : P_fin = ∅ := by simp [P_fin]
      have hL0 : L_fin = ∅ := by simp [L_fin]
      rw [hP0, hL0]
      simp
  · push_neg at hzero
    have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero hzero.1
    have hc_pos : 1 ≤ c := Nat.pos_of_ne_zero hzero.2
    have hP_card : P_fin.card = 2 * a ^ 2 * c := by
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
        have h1 : a + 1 - 1 = a := by omega
        have h2 : 2 * a * c + 1 - 1 = 2 * a * c := by omega
        rw [h1, h2]
        ring
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
        have h1 : (p₁.1 : F) = (p₂.1 : F) := congrArg Prod.fst heq
        have h2 : (p₁.2 : F) = (p₂.2 : F) := congrArg Prod.snd heq
        have hle1 : p₁.1 ≤ 2 * a * c := by nlinarith
        have hle2 : p₂.1 ≤ 2 * a * c := by nlinarith
        exact Prod.ext
          (nat_cast_inj_lt_char hchar hle1 hle2 h1)
          (nat_cast_inj_lt_char hchar hp₁.2.2 hp₂.2.2 h2)
    have hL_card : L_fin.card = a * c ^ 2 := by
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
        have h1 : c + 1 - 1 = c := by omega
        have h2 : a * c + 1 - 1 = a * c := by omega
        rw [h1, h2]
        ring
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
        have ⟨hs, ht⟩ := nonVertLine_inj heq
        have hs1 : p₁.1 ≤ 2 * a * c := by nlinarith
        have hs2 : p₂.1 ≤ 2 * a * c := by nlinarith
        have ht1 : p₁.2 ≤ 2 * a * c := by nlinarith
        have ht2 : p₂.2 ≤ 2 * a * c := by nlinarith
        exact Prod.ext
          (nat_cast_inj_lt_char hchar hs1 hs2 hs)
          (nat_cast_inj_lt_char hchar ht1 ht2 ht)
    have hline_card : ∀ l ∈ L_fin, Set.ncard {p : F × F | p ∈ (P_fin : Set (F × F)) ∧ p ∈ l} = a := by
      intro l hl
      simp only [Finset.mem_coe]
      simp only [L_fin, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists] at hl
      rcases hl with ⟨s, t, ⟨⟨hs1, hs2⟩, ⟨ht1, ht2⟩⟩, rfl⟩
      rw [ncard_filter_eq_card P_fin (fun p => p ∈ nonVertLine F (s : F) (t : F))]
      have hbij : (P_fin.filter (fun p => p ∈ nonVertLine F (s : F) (t : F))).card =
          (Finset.Icc 1 a).card := by
        symm
        apply Finset.card_bij (fun (i : ℕ) _ => ((i : F), ((s * i + t : ℕ) : F)))
        · intro i hi
          rw [Finset.mem_Icc] at hi
          rw [Finset.mem_filter]
          constructor
          · simp only [P_fin, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
            refine ⟨i, s * i + t, ⟨hi, ⟨by nlinarith, by nlinarith⟩⟩, rfl⟩
          · show ((s * i + t : ℕ) : F) = (s : F) * (i : F) + (t : F)
            push_cast
            rfl
        · intro i₁ hi₁ i₂ hi₂ heq
          rw [Finset.mem_Icc] at hi₁ hi₂
          have h1 : (i₁ : F) = (i₂ : F) := congrArg Prod.fst heq
          exact nat_cast_inj_lt_char hchar (by nlinarith) (by nlinarith) h1
        · intro p hp
          rw [Finset.mem_filter] at hp
          rcases hp with ⟨hpP, hpl⟩
          simp only [P_fin, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists] at hpP
          rcases hpP with ⟨i, j, ⟨hi, hj⟩, rfl⟩
          refine ⟨i, Finset.mem_Icc.mpr hi, ?_⟩
          have hj_eq : (j : F) = (s : F) * (i : F) + (t : F) := hpl
          have hcast : ((s * i + t : ℕ) : F) = (j : F) := by push_cast; exact hj_eq.symm
          exact Prod.ext rfl hcast
      rw [hbij, Nat.card_Icc]
      omega
    have hinc : Set.ncard {ql : (F × F) × Set (F × F) |
        ql.1 ∈ (P_fin : Set (F × F)) ∧ ql.2 ∈ (L_fin : Set (Set (F × F))) ∧ ql.1 ∈ ql.2} =
        a ^ 2 * c ^ 2 := by
      simp only [Finset.mem_coe]
      rw [ncard_filter_prod_eq_card P_fin L_fin (fun q l => q ∈ l)]
      have hsum : ((P_fin ×ˢ L_fin).filter (fun ql => ql.1 ∈ ql.2)).card =
          ∑ l ∈ L_fin, (P_fin.filter (fun q => q ∈ l)).card := by
        simp only [Finset.card_filter, Finset.sum_product_right]
      rw [hsum]
      have hterm : ∀ l ∈ L_fin, (P_fin.filter (fun q => q ∈ l)).card = a := by
        intro l hl
        rw [← ncard_filter_eq_card P_fin (fun q => q ∈ l)]
        simpa only [Finset.mem_coe] using hline_card l hl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hL_card]
      ring
    exact ⟨hP_card, hL_card, fun l hl => hline_card l hl, hinc⟩

theorem refute_claim_13 : ¬ claim_13 := by
  classical
  intro h
  let A : Finset ℚ := {0}
  let B : Finset ℚ := {0, 1}
  let Lstar : Finset (ℚ × ℚ) := {(0, 0), (1, 2), (2, 3), (3, 5)}
  have hA : A.card = 1 := by decide
  have hB : B.card = 2 := by decide
  have hLstar : Lstar.card = 4 := by decide
  have hsqrt4 : ((A.card : ℝ) ^ ((1 : ℝ) / 2)) * ((Lstar.card : ℝ) ^ ((1 : ℝ) / 2)) = 2 := by
    rw [hA, hLstar]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [Nat.cast_one, Real.one_rpow, one_mul, Nat.cast_ofNat, h4, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hconc : ∀ q : ℚ × ℚ,
      (Set.ncard {l : Set (ℚ × ℚ) |
        l ∈ {l | ∃ st ∈ Lstar, l = nonVertLine ℚ st.1 st.2} ∧ q ∈ l} : ℝ) ≤
      (A.card : ℝ) ^ ((1 : ℝ) / 2) * (Lstar.card : ℝ) ^ ((1 : ℝ) / 2) := by
    intro q
    rw [hsqrt4]
    let L_fin : Finset (Set (ℚ × ℚ)) := Lstar.image (fun st => nonVertLine ℚ st.1 st.2)
    have hset : {l : Set (ℚ × ℚ) |
        l ∈ {l | ∃ st ∈ Lstar, l = nonVertLine ℚ st.1 st.2} ∧ q ∈ l} =
        ((L_fin.filter (fun l => q ∈ l) : Finset _) : Set _) := by
      ext l
      simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, L_fin, Finset.mem_image]
      constructor
      · rintro ⟨⟨st, hst, rfl⟩, hql⟩; exact ⟨⟨st, hst, rfl⟩, hql⟩
      · rintro ⟨⟨st, hst, rfl⟩, hql⟩; exact ⟨⟨st, hst, rfl⟩, hql⟩
    rw [hset, Set.ncard_coe_finset]
    have hle2 : (L_fin.filter (fun l => q ∈ l)).card ≤ 2 := by
      have hcard_le : (L_fin.filter (fun l => q ∈ l)).card ≤
          (Lstar.filter (fun st => q ∈ nonVertLine ℚ st.1 st.2)).card := by
        have hsub : L_fin.filter (fun l => q ∈ l) ⊆
            (Lstar.filter (fun st => q ∈ nonVertLine ℚ st.1 st.2)).image
              (fun st => nonVertLine ℚ st.1 st.2) := by
          intro l hl
          simp only [Finset.mem_filter, L_fin, Finset.mem_image] at hl ⊢
          rcases hl with ⟨⟨st, hst, rfl⟩, hql⟩
          exact ⟨st, ⟨hst, hql⟩, rfl⟩
        exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have hstar_le : (Lstar.filter (fun st => q ∈ nonVertLine ℚ st.1 st.2)).card ≤ 2 := by
        by_contra hgt
        push_neg at hgt
        have h4s : Lstar.card = 4 := hLstar
        have hcard_sdiff : (Lstar \ Lstar.filter (fun st => q ∈ nonVertLine ℚ st.1 st.2)).card ≤ 1 := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun st => q ∈ nonVertLine ℚ st.1 st.2) Lstar)
          omega
        by_cases h0 : q ∈ nonVertLine ℚ 0 0 <;>
        by_cases h1 : q ∈ nonVertLine ℚ 1 2 <;>
        by_cases h2 : q ∈ nonVertLine ℚ 2 3 <;>
        by_cases h3 : q ∈ nonVertLine ℚ 3 5
        · change q.2 = 0 * q.1 + 0 at h0
          change q.2 = 1 * q.1 + 2 at h1
          change q.2 = 2 * q.1 + 3 at h2
          linarith
        · change q.2 = 0 * q.1 + 0 at h0
          change q.2 = 1 * q.1 + 2 at h1
          change q.2 = 2 * q.1 + 3 at h2
          linarith
        · change q.2 = 0 * q.1 + 0 at h0
          change q.2 = 1 * q.1 + 2 at h1
          change q.2 = 3 * q.1 + 5 at h3
          linarith
        · have hsub : Lstar.filter (fun st => q ∈ nonVertLine ℚ st.1 st.2) ⊆ {(0, 0), (1, 2)} := by
            intro st hst; simp only [Finset.mem_filter, Lstar, Finset.mem_insert, Finset.mem_singleton] at hst ⊢
            rcases hst with ⟨rfl | rfl | rfl | rfl, hq⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hq h2
            · exact absurd hq h3
          have := Finset.card_le_card hsub
          have h2c : ({(0, 0), (1, 2)} : Finset (ℚ × ℚ)).card ≤ 2 := Finset.card_le_two
          omega
        · change q.2 = 0 * q.1 + 0 at h0
          change q.2 = 2 * q.1 + 3 at h2
          change q.2 = 3 * q.1 + 5 at h3
          linarith
        · have hsub : Lstar.filter (fun st => q ∈ nonVertLine ℚ st.1 st.2) ⊆ {(0, 0), (2, 3)} := by
            intro st hst; simp only [Finset.mem_filter, Lstar, Finset.mem_insert, Finset.mem_singleton] at hst ⊢
            rcases hst with ⟨rfl | rfl | rfl | rfl, hq⟩
            · exact Or.inl rfl
            · exact absurd hq h1
            · exact Or.inr rfl
            · exact absurd hq h3
          have := Finset.card_le_card hsub
          have h2c : ({(0, 0), (2, 3)} : Finset (ℚ × ℚ)).card ≤ 2 := Finset.card_le_two
          omega
        · have hsub : Lstar.filter (fun st => q ∈ nonVertLine ℚ st.1 st.2) ⊆ {(0, 0), (3, 5)} := by
            intro st hst; simp only [Finset.mem_filter, Lstar, Finset.mem_insert, Finset.mem_singleton] at hst ⊢
            rcases hst with ⟨rfl | rfl | rfl | rfl, hq⟩
            · exact Or.inl rfl
            · exact absurd hq h1
            · exact absurd hq h2
            · exact Or.inr rfl
          have := Finset.card_le_card hsub
          have h2c : ({(0, 0), (3, 5)} : Finset (ℚ × ℚ)).card ≤ 2 := Finset.card_le_two
          omega
        · have hsub : Lstar.filter (fun st => q ∈ nonVertLine ℚ st.1 st.2) ⊆ {(0, 0)} := by
            intro st hst; simp only [Finset.mem_filter, Lstar, Finset.mem_insert, Finset.mem_singleton] at hst ⊢
            rcases hst with ⟨rfl | rfl | rfl | rfl, hq⟩
            · rfl
            · exact absurd hq h1
            · exact absurd hq h2
            · exact absurd hq h3
          have := Finset.card_le_card hsub
          simp at this; omega
        · change q.2 = 1 * q.1 + 2 at h1
          change q.2 = 2 * q.1 + 3 at h2
          change q.2 = 3 * q.1 + 5 at h3
          linarith
        · have hsub : Lstar.filter (fun st => q ∈ nonVertLine ℚ st.1 st.2) ⊆ {(1, 2), (2, 3)} := by
            intro st hst; simp only [Finset.mem_filter, Lstar, Finset.mem_insert, Finset.mem_singleton] at hst ⊢
            rcases hst with ⟨rfl | rfl | rfl | rfl, hq⟩
            · exact absurd hq h0
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hq h3
          have := Finset.card_le_card hsub
          have h2c : ({(1, 2), (2, 3)} : Finset (ℚ × ℚ)).card ≤ 2 := Finset.card_le_two
          omega
        · have hsub : Lstar.filter (fun st => q ∈ nonVertLine ℚ st.1 st.2) ⊆ {(1, 2), (3, 5)} := by
            intro st hst; simp only [Finset.mem_filter, Lstar, Finset.mem_insert, Finset.mem_singleton] at hst ⊢
            rcases hst with ⟨rfl | rfl | rfl | rfl, hq⟩
            · exact absurd hq h0
            · exact Or.inl rfl
            · exact absurd hq h2
            · exact Or.inr rfl
          have := Finset.card_le_card hsub
          have h2c : ({(1, 2), (3, 5)} : Finset (ℚ × ℚ)).card ≤ 2 := Finset.card_le_two
          omega
        · have hsub : Lstar.filter (fun st => q ∈ nonVertLine ℚ st.1 st.2) ⊆ {(1, 2)} := by
            intro st hst; simp only [Finset.mem_filter, Lstar, Finset.mem_insert, Finset.mem_singleton] at hst ⊢
            rcases hst with ⟨rfl | rfl | rfl | rfl, hq⟩
            · exact absurd hq h0
            · rfl
            · exact absurd hq h2
            · exact absurd hq h3
          have := Finset.card_le_card hsub
          simp at this; omega
        · have hsub : Lstar.filter (fun st => q ∈ nonVertLine ℚ st.1 st.2) ⊆ {(2, 3), (3, 5)} := by
            intro st hst; simp only [Finset.mem_filter, Lstar, Finset.mem_insert, Finset.mem_singleton] at hst ⊢
            rcases hst with ⟨rfl | rfl | rfl | rfl, hq⟩
            · exact absurd hq h0
            · exact absurd hq h1
            · exact Or.inl rfl
            · exact Or.inr rfl
          have := Finset.card_le_card hsub
          have h2c : ({(2, 3), (3, 5)} : Finset (ℚ × ℚ)).card ≤ 2 := Finset.card_le_two
          omega
        · have hsub : Lstar.filter (fun st => q ∈ nonVertLine ℚ st.1 st.2) ⊆ {(2, 3)} := by
            intro st hst; simp only [Finset.mem_filter, Lstar, Finset.mem_insert, Finset.mem_singleton] at hst ⊢
            rcases hst with ⟨rfl | rfl | rfl | rfl, hq⟩
            · exact absurd hq h0
            · exact absurd hq h1
            · rfl
            · exact absurd hq h3
          have := Finset.card_le_card hsub
          simp at this; omega
        · have hsub : Lstar.filter (fun st => q ∈ nonVertLine ℚ st.1 st.2) ⊆ {(3, 5)} := by
            intro st hst; simp only [Finset.mem_filter, Lstar, Finset.mem_insert, Finset.mem_singleton] at hst ⊢
            rcases hst with ⟨rfl | rfl | rfl | rfl, hq⟩
            · exact absurd hq h0
            · exact absurd hq h1
            · exact absurd hq h2
            · rfl
          have := Finset.card_le_card hsub
          simp at this; omega
        · have hsub : Lstar.filter (fun st => q ∈ nonVertLine ℚ st.1 st.2) = ∅ := by
            ext st; simp only [Finset.mem_filter, Lstar, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl | rfl | rfl)
            · exact h0
            · exact h1
            · exact h2
            · exact h3
          rw [hsub] at hgt; simp at hgt
      exact le_trans hcard_le hstar_le
    exact_mod_cast hle2
  have hpar : ∀ s : ℚ,
      (Set.ncard {st : ℚ × ℚ | st ∈ Lstar ∧ st.1 = s} : ℝ) ≤
      (A.card : ℝ) ^ ((1 : ℝ) / 2) * (Lstar.card : ℝ) ^ ((1 : ℝ) / 2) := by
    intro s
    rw [hsqrt4, ncard_filter_eq_card Lstar (fun st => st.1 = s)]
    have hle1 : (Lstar.filter (fun st => st.1 = s)).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro p₁ hp₁ p₂ hp₂
      simp only [Finset.mem_filter, Lstar, Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
      rcases hp₁ with ⟨rfl | rfl | rfl | rfl, h1⟩ <;>
      rcases hp₂ with ⟨rfl | rfl | rfl | rfl, h2⟩ <;>
      first | rfl | (exfalso; norm_num at h1 h2; linarith)
    have hle2 : (Lstar.filter (fun st => st.1 = s)).card ≤ 2 := by omega
    exact_mod_cast hle2
  have hspec := h ℚ A B Lstar (by omega) (by rw [hA, hB, hLstar]; norm_num)
    (by rw [hA, hB, hLstar]; norm_num) hconc hpar
  dsimp only at hspec
  have hI : Set.ncard {ql : (ℚ × ℚ) × Set (ℚ × ℚ) |
      ql.1 ∈ A ×ˢ B ∧ ql.2 ∈ {l | ∃ st ∈ Lstar, l = nonVertLine ℚ st.1 st.2} ∧ ql.1 ∈ ql.2} = 1 := by
    have hset : {ql : (ℚ × ℚ) × Set (ℚ × ℚ) |
        ql.1 ∈ A ×ˢ B ∧ ql.2 ∈ {l | ∃ st ∈ Lstar, l = nonVertLine ℚ st.1 st.2} ∧ ql.1 ∈ ql.2} =
        {((0, 0), nonVertLine ℚ 0 0)} := by
      ext ⟨⟨q1, q2⟩, l⟩
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Finset.mem_product, A, B, Lstar,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hq1, hq2⟩, ⟨st, hst, rfl⟩, hql⟩
        rcases hq2 with hq2 | hq2 <;> rcases hst with rfl | rfl | rfl | rfl
        · exact ⟨⟨hq1, hq2⟩, rfl⟩
        · change q2 = 1 * q1 + 2 at hql; rw [hq1, hq2] at hql; norm_num at hql
        · change q2 = 2 * q1 + 3 at hql; rw [hq1, hq2] at hql; norm_num at hql
        · change q2 = 3 * q1 + 5 at hql; rw [hq1, hq2] at hql; norm_num at hql
        · change q2 = 0 * q1 + 0 at hql; rw [hq1, hq2] at hql; norm_num at hql
        · change q2 = 1 * q1 + 2 at hql; rw [hq1, hq2] at hql; norm_num at hql
        · change q2 = 2 * q1 + 3 at hql; rw [hq1, hq2] at hql; norm_num at hql
        · change q2 = 3 * q1 + 5 at hql; rw [hq1, hq2] at hql; norm_num at hql
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩
        refine ⟨⟨rfl, Or.inl rfl⟩, ⟨(0, 0), Or.inl rfl, rfl⟩, ?_⟩
        show (0 : ℚ) = 0 * 0 + 0; norm_num
    rw [hset, Set.ncard_singleton]
  have hE : Set.ncard {p : (ℚ × (ℚ × ℚ)) × (ℚ × (ℚ × ℚ)) |
      p.1.1 ∈ A ∧ p.1.2 ∈ Lstar ∧ p.2.1 ∈ A ∧ p.2.2 ∈ Lstar ∧
      p.1.1 * p.1.2.1 + p.1.2.2 = p.2.1 * p.2.2.1 + p.2.2.2} = 4 := by
    have hfin : {p : (ℚ × (ℚ × ℚ)) × (ℚ × (ℚ × ℚ)) |
        p.1.1 ∈ A ∧ p.1.2 ∈ Lstar ∧ p.2.1 ∈ A ∧ p.2.2 ∈ Lstar ∧
        p.1.1 * p.1.2.1 + p.1.2.2 = p.2.1 * p.2.2.1 + p.2.2.2} =
        ((Lstar.image (fun st => (((0 : ℚ), st), ((0 : ℚ), st))) : Finset _) : Set _) := by
      ext ⟨⟨x1, st1⟩, ⟨x2, st2⟩⟩
      simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_image, A, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, hst1, rfl, hst2, heq⟩
        have hst_eq : st1 = st2 := by
          simp only [Lstar, Finset.mem_insert, Finset.mem_singleton] at hst1 hst2
          rcases hst1 with rfl | rfl | rfl | rfl <;>
          rcases hst2 with rfl | rfl | rfl | rfl <;>
          first | rfl | (exfalso; norm_num at heq)
        subst hst_eq
        exact ⟨st1, hst1, rfl⟩
      · rintro ⟨st, hst, hmk⟩
        rcases Prod.mk.inj hmk with ⟨h1, h2⟩
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨rfl, hst, rfl, hst, rfl⟩
    rw [hfin, Set.ncard_coe_finset, Finset.card_image_of_injective]
    · exact hLstar
    · intro a b hab
      exact (Prod.mk.inj (Prod.mk.inj hab).1).2
  rw [hI, hE, hB] at hspec
  simp only [Nat.cast_one, Nat.cast_ofNat] at hspec
  have hsq := congrArg (fun x : ℝ => x ^ 2) hspec
  have h2nn : (0 : ℝ) ≤ 2 := by norm_num
  have h4nn : (0 : ℝ) ≤ 4 := by norm_num
  rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)) 2,
    ← Real.rpow_natCast ((4 : ℝ) ^ ((1 : ℝ) / 2)) 2,
    ← Real.rpow_mul h2nn, ← Real.rpow_mul h4nn] at hsq
  norm_num at hsq

theorem prove_claim_14 : claim_14 := by
  classical
  intro F _ A B L hL
  constructor
  · rw [ncard_filter_prod_eq_card (A ×ˢ B) L (fun q l => IsVerticalLine F l ∧ q ∈ l)]
    have hsum : (((A ×ˢ B) ×ˢ L).filter (fun ql => IsVerticalLine F ql.2 ∧ ql.1 ∈ ql.2)).card =
        ∑ q ∈ A ×ˢ B, (L.filter (fun l => IsVerticalLine F l ∧ q ∈ l)).card := by
      simp only [Finset.card_filter, Finset.sum_product]
    rw [hsum]
    calc ∑ q ∈ A ×ˢ B, (L.filter (fun l => IsVerticalLine F l ∧ q ∈ l)).card
        ≤ ∑ _q ∈ A ×ˢ B, 1 := by
          refine Finset.sum_le_sum fun q _ => Finset.card_le_one.mpr ?_
          intro l₁ hl₁ l₂ hl₂
          rw [Finset.mem_filter] at hl₁ hl₂
          rcases hl₁.2.1 with ⟨c₁, rfl⟩
          rcases hl₂.2.1 with ⟨c₂, rfl⟩
          have hc₁ : q.1 = c₁ := hl₁.2.2
          have hc₂ : q.1 = c₂ := hl₂.2.2
          rw [← hc₁, ← hc₂]
      _ = (A ×ˢ B).card := by simp
      _ = A.card * B.card := Finset.card_product A B
  · intro habn
    have habnR : (A.card : ℝ) * (B.card : ℝ) ^ 2 ≤ (L.card : ℝ) ^ 3 := by
      exact_mod_cast habn
    have ha : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    have hn : (0 : ℝ) ≤ L.card := Nat.cast_nonneg _
    have h4 : ((A.card : ℝ) * (B.card : ℝ)) ^ 4 ≤
        ((A.card : ℝ) ^ ((3 : ℝ) / 4) * (B.card : ℝ) ^ ((1 : ℝ) / 2) * (L.card : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 := by
      have hrhs : ((A.card : ℝ) ^ ((3 : ℝ) / 4) * (B.card : ℝ) ^ ((1 : ℝ) / 2) *
          (L.card : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 =
          (A.card : ℝ) ^ 3 * (B.card : ℝ) ^ 2 * (L.card : ℝ) ^ 3 := by
        rw [mul_pow, mul_pow,
          ← Real.rpow_natCast ((A.card : ℝ) ^ ((3 : ℝ) / 4)) 4,
          ← Real.rpow_natCast ((B.card : ℝ) ^ ((1 : ℝ) / 2)) 4,
          ← Real.rpow_natCast ((L.card : ℝ) ^ ((3 : ℝ) / 4)) 4,
          ← Real.rpow_mul ha, ← Real.rpow_mul hb, ← Real.rpow_mul hn]
        norm_num
      rw [hrhs]
      calc ((A.card : ℝ) * (B.card : ℝ)) ^ 4
          = (A.card : ℝ) ^ 3 * (B.card : ℝ) ^ 2 * ((A.card : ℝ) * (B.card : ℝ) ^ 2) := by ring
        _ ≤ (A.card : ℝ) ^ 3 * (B.card : ℝ) ^ 2 * (L.card : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left habnR (by positivity)
    have hrhs_nn : 0 ≤ (A.card : ℝ) ^ ((3 : ℝ) / 4) * (B.card : ℝ) ^ ((1 : ℝ) / 2) *
        (L.card : ℝ) ^ ((3 : ℝ) / 4) := by positivity
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hrhs_nn h4

theorem prove_claim_15 : claim_15 := by
  classical
  intro F _ A B L hL
  have hle : incidences F (A ×ˢ B) L ≤ A.card * L.card := by
    unfold incidences
    rw [ncard_filter_prod_eq_card (A ×ˢ B) L (fun q l => q ∈ l)]
    have hsum : (((A ×ˢ B) ×ˢ L).filter (fun ql => ql.1 ∈ ql.2)).card =
        ∑ l ∈ L, ∑ a ∈ A, (B.filter (fun b => (a, b) ∈ l)).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.card_filter]
    rw [hsum]
    calc ∑ l ∈ L, ∑ a ∈ A, (B.filter (fun b => (a, b) ∈ l)).card
        ≤ ∑ _l ∈ L, ∑ _a ∈ A, 1 := by
          refine Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun a _ => Finset.card_le_one.mpr ?_
          intro b₁ hb₁ b₂ hb₂
          rw [Finset.mem_filter] at hb₁ hb₂
          have hnv := (hL l hl).2
          rcases (hL l hl).1 with ⟨u, v, w, huv, rfl⟩
          have hv : v ≠ 0 := by
            intro hv0
            apply hnv
            rcases huv with hu | hv'
            · refine ⟨w / u, ?_⟩
              ext ⟨x, y⟩
              show u * x + v * y = w ↔ x = w / u
              rw [hv0, zero_mul, add_zero]
              constructor
              · intro h; rw [eq_div_iff hu, mul_comm]; exact h
              · intro h; rw [h, mul_div_cancel₀ _ hu]
            · exact absurd hv0 hv'
          have h1 : u * a + v * b₁ = w := hb₁.2
          have h2 : u * a + v * b₂ = w := hb₂.2
          have hdiff : v * (b₁ - b₂) = 0 := by linear_combination h1 - h2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hv)
      _ = L.card * A.card := by simp
      _ = A.card * L.card := mul_comm _ _
  refine ⟨hle, fun hgt => ?_⟩
  have hleR : (incidences F (A ×ˢ B) L : ℝ) ≤ (A.card : ℝ) * (L.card : ℝ) := by
    exact_mod_cast hle
  have ha : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ L.card := Nat.cast_nonneg _
  have h4 : ((A.card : ℝ) * (L.card : ℝ)) ^ 4 ≤
      ((A.card : ℝ) ^ ((3 : ℝ) / 4) * (B.card : ℝ) ^ ((1 : ℝ) / 2) * (L.card : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 := by
    have hrhs : ((A.card : ℝ) ^ ((3 : ℝ) / 4) * (B.card : ℝ) ^ ((1 : ℝ) / 2) *
        (L.card : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 =
        (A.card : ℝ) ^ 3 * (B.card : ℝ) ^ 2 * (L.card : ℝ) ^ 3 := by
      rw [mul_pow, mul_pow,
        ← Real.rpow_natCast ((A.card : ℝ) ^ ((3 : ℝ) / 4)) 4,
        ← Real.rpow_natCast ((B.card : ℝ) ^ ((1 : ℝ) / 2)) 4,
        ← Real.rpow_natCast ((L.card : ℝ) ^ ((3 : ℝ) / 4)) 4,
        ← Real.rpow_mul ha, ← Real.rpow_mul hb, ← Real.rpow_mul hn]
      norm_num
    rw [hrhs]
    calc ((A.card : ℝ) * (L.card : ℝ)) ^ 4
        = (A.card : ℝ) ^ 3 * (L.card : ℝ) ^ 3 * ((A.card : ℝ) * (L.card : ℝ)) := by ring
      _ ≤ (A.card : ℝ) ^ 3 * (L.card : ℝ) ^ 3 * (B.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (le_of_lt hgt) (by positivity)
      _ = (A.card : ℝ) ^ 3 * (B.card : ℝ) ^ 2 * (L.card : ℝ) ^ 3 := by ring
  have hrhs_nn : 0 ≤ (A.card : ℝ) ^ ((3 : ℝ) / 4) * (B.card : ℝ) ^ ((1 : ℝ) / 2) *
      (L.card : ℝ) ^ ((3 : ℝ) / 4) := by positivity
  exact le_trans hleR (le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hrhs_nn h4)

private def rudnevPlane (F : Type) [Field F] (p : F × (F × F)) : Set (F × (F × F)) :=
  {q : F × (F × F) | q.1 * p.2.1 + p.2.2 = p.1 * q.2.1 + q.2.2}

private theorem rudnevPlane_inj {F : Type} [Field F] : Function.Injective (rudnevPlane F) := by
  intro ⟨x₁, s₁, t₁⟩ ⟨x₂, s₂, t₂⟩ h
  have h0 : (0, (0, t₁)) ∈ rudnevPlane F (x₂, (s₂, t₂)) := by
    rw [← h]; show 0 * s₁ + t₁ = x₁ * 0 + t₁; ring
  have ht : t₁ = t₂ := by
    change 0 * s₂ + t₂ = x₂ * 0 + t₁ at h0
    linear_combination -h0
  have h1 : (1, (0, s₁ + t₁)) ∈ rudnevPlane F (x₂, (s₂, t₂)) := by
    rw [← h]; show 1 * s₁ + t₁ = x₁ * 0 + (s₁ + t₁); ring
  have hs : s₁ = s₂ := by
    change 1 * s₂ + t₂ = x₂ * 0 + (s₁ + t₁) at h1
    linear_combination -h1 - ht
  have h2 : (0, (1, t₁ - x₁)) ∈ rudnevPlane F (x₂, (s₂, t₂)) := by
    rw [← h]; show 0 * s₁ + t₁ = x₁ * 1 + (t₁ - x₁); ring
  have hx : x₁ = x₂ := by
    change 0 * s₂ + t₂ = x₂ * 1 + (t₁ - x₁) at h2
    linear_combination h2 + ht
  exact Prod.ext hx (Prod.ext hs ht)

theorem prove_claim_16 : claim_16 := by
  classical
  intro F _ A Lstar
  dsimp only
  let R_fin : Finset (F × (F × F)) := A ×ˢ Lstar
  let S_fin : Finset (Set (F × (F × F))) := R_fin.image (rudnevPlane F)
  have hR_eq : {p : F × (F × F) | p.1 ∈ A ∧ p.2 ∈ Lstar} = (R_fin : Set (F × (F × F))) := by
    ext p; simp [R_fin]
  have hS_eq : {pl : Set (F × (F × F)) | ∃ x' ∈ A, ∃ st ∈ Lstar,
      pl = {q : F × (F × F) | q.1 * st.1 + st.2 = x' * q.2.1 + q.2.2}} =
      (S_fin : Set (Set (F × (F × F)))) := by
    ext pl
    simp only [Set.mem_setOf_eq, Finset.mem_coe, S_fin, R_fin, Finset.mem_image, Finset.mem_product,
      Prod.exists, rudnevPlane]
    constructor
    · rintro ⟨x', hx', s, t, hst, rfl⟩; exact ⟨x', s, t, ⟨hx', hst⟩, rfl⟩
    · rintro ⟨x', s, t, ⟨hx', hst⟩, rfl⟩; exact ⟨x', hx', s, t, hst, rfl⟩
  rw [hR_eq, hS_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hR_card : R_fin.card = A.card * Lstar.card := Finset.card_product A Lstar
  have hS_card : S_fin.card = A.card * Lstar.card := by
    rw [Finset.card_image_of_injective _ rudnevPlane_inj, hR_card]
  have hE_eq : Set.ncard {p : (F × (F × F)) × (F × (F × F)) |
      p.1.1 ∈ A ∧ p.1.2 ∈ Lstar ∧ p.2.1 ∈ A ∧ p.2.2 ∈ Lstar ∧
      p.1.1 * p.1.2.1 + p.1.2.2 = p.2.1 * p.2.2.1 + p.2.2.2} =
      Set.ncard {rp : (F × (F × F)) × Set (F × (F × F)) |
        rp.1 ∈ (R_fin : Set _) ∧ rp.2 ∈ (S_fin : Set _) ∧ rp.1 ∈ rp.2} := by
    simp only [Finset.mem_coe]
    rw [ncard_filter_prod_eq_card R_fin S_fin (fun r pl => r ∈ pl)]
    have hE_fin : {p : (F × (F × F)) × (F × (F × F)) |
        p.1.1 ∈ A ∧ p.1.2 ∈ Lstar ∧ p.2.1 ∈ A ∧ p.2.2 ∈ Lstar ∧
        p.1.1 * p.1.2.1 + p.1.2.2 = p.2.1 * p.2.2.1 + p.2.2.2} =
        (((R_fin ×ˢ R_fin).filter (fun p =>
          p.1.1 * p.1.2.1 + p.1.2.2 = p.2.1 * p.2.2.1 + p.2.2.2) : Finset _) : Set _) := by
      ext p; simp [R_fin, and_assoc]
    rw [hE_fin, Set.ncard_coe_finset]
    apply Finset.card_bij (fun p _ => ((p.1.1, p.2.2), rudnevPlane F (p.2.1, p.1.2)))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, R_fin, S_fin, Finset.mem_image] at hp ⊢
      refine ⟨⟨⟨hp.1.1.1, hp.1.2.2⟩, ⟨(p.2.1, p.1.2), ⟨hp.1.2.1, hp.1.1.2⟩, rfl⟩⟩, hp.2⟩
    · intro ⟨⟨x₁, st₁⟩, ⟨x₁', st₁'⟩⟩ _ ⟨⟨x₂, st₂⟩, ⟨x₂', st₂'⟩⟩ _ heq
      rcases Prod.mk.inj heq with ⟨hfst, hsnd⟩
      rcases Prod.mk.inj hfst with ⟨rfl, rfl⟩
      rcases Prod.mk.inj (rudnevPlane_inj hsnd) with ⟨rfl, rfl⟩
      rfl
    · intro ⟨⟨x, st'⟩, pl⟩ hrp
      simp only [Finset.mem_filter, Finset.mem_product, R_fin, S_fin, Finset.mem_image] at hrp
      rcases hrp with ⟨⟨⟨hx, hst'⟩, ⟨⟨x', st⟩, ⟨hx', hst⟩, rfl⟩⟩, hmem⟩
      refine ⟨((x, st), (x', st')), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, R_fin]
      exact ⟨⟨⟨hx, hst⟩, ⟨hx', hst'⟩⟩, hmem⟩
  exact ⟨hR_card, hS_card, hE_eq⟩

theorem prove_claim_17 : claim_17 := by
  intro F _ P L hL hm_gt hm_lt
  have h1 := prove_claim_1 F P L hL
  have hlem : (incidences F P L : ℝ) ≤ (P.card : ℝ) * (L.card : ℝ) ^ ((1 : ℝ) / 2) + (L.card : ℝ) :=
    le_trans h1 (min_le_right _ _)
  refine ⟨hlem, ?_⟩
  have hm_nn : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hn_nn : (0 : ℝ) ≤ L.card := Nat.cast_nonneg _
  have hterm1 : (P.card : ℝ) * (L.card : ℝ) ^ ((1 : ℝ) / 2) ≤
      (P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15) := by
    have hm8 : (P.card : ℝ) ^ 8 ≤ (L.card : ℝ) ^ 7 := by
      have hpow := pow_le_pow_left₀ hm_nn (le_of_lt hm_lt) 8
      rw [← Real.rpow_natCast ((L.card : ℝ) ^ ((7 : ℝ) / 8)) 8, ← Real.rpow_mul hn_nn] at hpow
      norm_num at hpow
      exact hpow
    have h30 : ((P.card : ℝ) * (L.card : ℝ) ^ ((1 : ℝ) / 2)) ^ 30 ≤
        ((P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15)) ^ 30 := by
      have hlhs : ((P.card : ℝ) * (L.card : ℝ) ^ ((1 : ℝ) / 2)) ^ 30 =
          (P.card : ℝ) ^ 30 * (L.card : ℝ) ^ 15 := by
        rw [mul_pow, ← Real.rpow_natCast ((L.card : ℝ) ^ ((1 : ℝ) / 2)) 30, ← Real.rpow_mul hn_nn]
        norm_num
      have hrhs : ((P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15)) ^ 30 =
          (P.card : ℝ) ^ 22 * (L.card : ℝ) ^ 22 := by
        rw [mul_pow,
          ← Real.rpow_natCast ((P.card : ℝ) ^ ((11 : ℝ) / 15)) 30,
          ← Real.rpow_natCast ((L.card : ℝ) ^ ((11 : ℝ) / 15)) 30,
          ← Real.rpow_mul hm_nn, ← Real.rpow_mul hn_nn]
        norm_num
      rw [hlhs, hrhs]
      calc (P.card : ℝ) ^ 30 * (L.card : ℝ) ^ 15
          = (P.card : ℝ) ^ 22 * (L.card : ℝ) ^ 15 * (P.card : ℝ) ^ 8 := by ring
        _ ≤ (P.card : ℝ) ^ 22 * (L.card : ℝ) ^ 15 * (L.card : ℝ) ^ 7 :=
            mul_le_mul_of_nonneg_left hm8 (by positivity)
        _ = (P.card : ℝ) ^ 22 * (L.card : ℝ) ^ 22 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num : 30 ≠ 0) (by positivity) h30
  have hterm2 : (L.card : ℝ) ≤ (P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15) := by
    have hn4 : (L.card : ℝ) ^ 4 ≤ (P.card : ℝ) ^ 11 := by
      have hpow := pow_le_pow_left₀ (by positivity) (le_of_lt hm_gt) 11
      rw [← Real.rpow_natCast ((L.card : ℝ) ^ ((4 : ℝ) / 11)) 11, ← Real.rpow_mul hn_nn] at hpow
      norm_num at hpow
      exact hpow
    have h15 : (L.card : ℝ) ^ 15 ≤
        ((P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15)) ^ 15 := by
      have hrhs : ((P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15)) ^ 15 =
          (P.card : ℝ) ^ 11 * (L.card : ℝ) ^ 11 := by
        rw [mul_pow,
          ← Real.rpow_natCast ((P.card : ℝ) ^ ((11 : ℝ) / 15)) 15,
          ← Real.rpow_natCast ((L.card : ℝ) ^ ((11 : ℝ) / 15)) 15,
          ← Real.rpow_mul hm_nn, ← Real.rpow_mul hn_nn]
        norm_num
      rw [hrhs]
      calc (L.card : ℝ) ^ 15
          = (L.card : ℝ) ^ 4 * (L.card : ℝ) ^ 11 := by ring
        _ ≤ (P.card : ℝ) ^ 11 * (L.card : ℝ) ^ 11 :=
            mul_le_mul_of_nonneg_right hn4 (by positivity)
    exact le_of_pow_le_pow_left₀ (by norm_num : 15 ≠ 0) (by positivity) h15
  linarith

theorem prove_claim_18 : claim_18 := by
  classical
  intro F _ A B
  dsimp only
  let φ : F × F → F := fun p => p.1 ^ 2 + p.1 * p.2
  let Y : Finset F := (A ×ˢ B).image φ
  have hY_card : Y.card = expPolyCard F A B := by
    unfold expPolyCard
    have hset : {z : F | ∃ a ∈ A, ∃ b ∈ B, z = a ^ 2 + a * b} = (Y : Set F) := by
      ext z
      simp only [Set.mem_setOf_eq, Finset.mem_coe, Y, Finset.mem_image, Finset.mem_product,
        Prod.exists, φ]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
      · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    rw [hset, Set.ncard_coe_finset]
  have hcs := prove_claim_2 (F × F) F (A ×ˢ B) Y φ
  have hlhs : Set.ncard {xy : (F × F) × F | xy.1 ∈ A ×ˢ B ∧ xy.2 ∈ Y ∧ φ xy.1 = xy.2} =
      A.card * B.card := by
    rw [ncard_filter_prod_eq_card (A ×ˢ B) Y (fun p y => φ p = y)]
    have hbij : (((A ×ˢ B) ×ˢ Y).filter (fun xy => φ xy.1 = xy.2)).card = (A ×ˢ B).card := by
      symm
      apply Finset.card_bij (fun p _ => (p, φ p))
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hp, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩, rfl⟩
      · intro p₁ _ p₂ _ h; exact congrArg Prod.fst h
      · intro xy hxy
        rw [Finset.mem_filter, Finset.mem_product] at hxy
        exact ⟨xy.1, hxy.1.1, Prod.ext rfl hxy.2⟩
    rw [hbij, Finset.card_product]
  rw [hlhs, hY_card, Nat.cast_mul] at hcs
  exact hcs

theorem prove_claim_19 : claim_19 := by
  classical
  intro F _ A B C
  dsimp only
  let lineFun : F × F → Set (F × F) := fun ab => {p : F × F | p.2 = ab.1 + ab.2 * p.1}
  have hlineEq : ∀ a b : F, lineFun (a, b) = nonVertLine F b a := by
    intro a b
    ext p
    simp [lineFun, nonVertLine, add_comm]
  have hlineInj : Function.Injective lineFun := by
    intro ab₁ ab₂ h
    have hnv : nonVertLine F ab₁.2 ab₁.1 = nonVertLine F ab₂.2 ab₂.1 := by
      rw [← hlineEq, ← hlineEq]; exact h
    obtain ⟨hb, ha⟩ := nonVertLine_inj hnv
    exact Prod.ext ha hb
  let Lfin : Finset (Set (F × F)) := (A ×ˢ B).image lineFun
  have hLset : {l : Set (F × F) | ∃ a ∈ A, ∃ b ∈ B, l = {p : F × F | p.2 = a + b * p.1}} =
      (Lfin : Set (Set (F × F))) := by
    ext l
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Lfin, Finset.mem_image, Finset.mem_product,
      Prod.exists, lineFun]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  have hLcard : Lfin.card = A.card * B.card := by
    rw [Finset.card_image_of_injective _ hlineInj, Finset.card_product]
  have hLncard : Set.ncard {l : Set (F × F) | ∃ a ∈ A, ∃ b ∈ B, l = {p : F × F | p.2 = a + b * p.1}} =
      A.card * B.card := by
    rw [hLset, Set.ncard_coe_finset, hLcard]
  have hperLine : ∀ a ∈ A, ∀ b ∈ B,
      Set.ncard {p : F × F | (p.1 ∈ C ∧ ∃ a' ∈ A, ∃ b' ∈ B, ∃ c' ∈ C, p.2 = a' + b' * c') ∧
        p ∈ lineFun (a, b)} = C.card := by
    intro a ha b hb
    let pts : Finset (F × F) := C.image (fun c => (c, a + b * c))
    have hpts_eq : {p : F × F | (p.1 ∈ C ∧ ∃ a' ∈ A, ∃ b' ∈ B, ∃ c' ∈ C, p.2 = a' + b' * c') ∧
        p ∈ lineFun (a, b)} = (pts : Set (F × F)) := by
      ext p
      simp only [Set.mem_setOf_eq, lineFun, Finset.mem_coe, pts, Finset.mem_image]
      constructor
      · rintro ⟨⟨hp1, _⟩, hp2⟩
        exact ⟨p.1, hp1, Prod.ext rfl hp2.symm⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨⟨hc, a, ha, b, hb, c, hc, rfl⟩, rfl⟩
    rw [hpts_eq, Set.ncard_coe_finset]
    exact Finset.card_image_of_injective C (fun c₁ c₂ h => congrArg Prod.fst h)
  refine ⟨hLncard, ?_, ?_⟩
  · rintro l ⟨a, ha, b, hb, rfl⟩
    exact hperLine a ha b hb
  · let incFin : Finset ((F × F) × Set (F × F)) :=
      ((A ×ˢ B) ×ˢ C).image (fun abc => ((abc.2, abc.1.1 + abc.1.2 * abc.2), lineFun abc.1))
    have hinc_eq : {ql : (F × F) × Set (F × F) |
        ql.1 ∈ {p : F × F | p.1 ∈ C ∧ ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, p.2 = a + b * c} ∧
        ql.2 ∈ {l : Set (F × F) | ∃ a ∈ A, ∃ b ∈ B, l = {p : F × F | p.2 = a + b * p.1}} ∧
        ql.1 ∈ ql.2} = (incFin : Set ((F × F) × Set (F × F))) := by
      ext ql
      simp only [Set.mem_setOf_eq, Finset.mem_coe, incFin, Finset.mem_image, Finset.mem_product,
        Prod.exists, lineFun]
      constructor
      · rintro ⟨⟨hq1, _⟩, ⟨a, ha, b, hb, hl⟩, hmem⟩
        rw [hl] at hmem
        refine ⟨a, b, ql.1.1, ⟨⟨ha, hb⟩, hq1⟩, ?_⟩
        exact Prod.ext (Prod.ext rfl hmem.symm) hl.symm
      · rintro ⟨a, b, c, ⟨⟨ha, hb⟩, hc⟩, rfl⟩
        exact ⟨⟨hc, a, ha, b, hb, c, hc, rfl⟩, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    rw [hinc_eq, Set.ncard_coe_finset]
    have hinj : Function.Injective
        (fun abc : (F × F) × F => ((abc.2, abc.1.1 + abc.1.2 * abc.2), lineFun abc.1)) := by
      intro x y h
      have h1 : x.2 = y.2 := congrArg (fun z => z.1.1) h
      have h2 : lineFun x.1 = lineFun y.1 := congrArg Prod.snd h
      exact Prod.ext (hlineInj h2) h1
    rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_product]

theorem prove_claim_20 : claim_20 := by
  classical
  intro F _ A B h0A
  dsimp only
  let lineFun : F × F → Set (F × F) := fun ab => {p : F × F | p.2 = ab.1 * (ab.2 + p.1)}
  have hlineEq : ∀ a b : F, lineFun (a, b) = nonVertLine F a (a * b) := by
    intro a b
    ext p
    simp only [lineFun, nonVertLine, Set.mem_setOf_eq]
    constructor <;> intro h <;> linear_combination h
  have hinj : Set.InjOn lineFun ((A ×ˢ B : Finset (F × F)) : Set (F × F)) := by
    intro x hx y hy h
    rw [Finset.mem_coe, Finset.mem_product] at hx hy
    have hnv : nonVertLine F x.1 (x.1 * x.2) = nonVertLine F y.1 (y.1 * y.2) := by
      rw [← hlineEq, ← hlineEq]; exact h
    obtain ⟨ha, hab⟩ := nonVertLine_inj hnv
    have hxa_ne : x.1 ≠ 0 := fun hz => h0A (hz ▸ hx.1)
    have hb : x.2 = y.2 := by
      rw [← ha] at hab
      exact mul_left_cancel₀ hxa_ne hab
    exact Prod.ext ha hb
  let Lfin : Finset (Set (F × F)) := (A ×ˢ B).image lineFun
  have hLset : {l : Set (F × F) | ∃ a ∈ A, ∃ b ∈ B, l = {p : F × F | p.2 = a * (b + p.1)}} =
      (Lfin : Set (Set (F × F))) := by
    ext l
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Lfin, Finset.mem_image, Finset.mem_product,
      Prod.exists, lineFun]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  rw [hLset, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_product]

theorem prove_claim_21 : claim_21 := by
  classical
  intro F _ P q hqP
  let X : Finset (F × F) := P.filter (fun r => sqDist F q r ≠ 0)
  let Y : Finset F := X.image (fun r => sqDist F q r)
  let D : Finset F := P.image (fun r => sqDist F q r)
  have hDset : pinnedDistSet F q P = (D : Set F) := by
    ext d
    simp only [pinnedDistSet, Set.mem_setOf_eq, Finset.mem_coe, D, Finset.mem_image]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
  have hDcard : Set.ncard (pinnedDistSet F q P) = D.card := by
    rw [hDset, Set.ncard_coe_finset]
  have hDpos : (0 : ℝ) < (D.card : ℝ) := by
    have h0mem : sqDist F q q ∈ D := Finset.mem_image.mpr ⟨q, hqP, rfl⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, h0mem⟩)
  have hYD : Y ⊆ D := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨r, hr, rfl⟩ := hd
    exact Finset.mem_image.mpr ⟨r, (Finset.mem_filter.mp hr).1, rfl⟩
  have hY_le_D : (Y.card : ℝ) ≤ (D.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hYD)
  have hcs := prove_claim_2 (F × F) F X Y (fun r => sqDist F q r)
  have hset1 : {xy : (F × F) × F | xy.1 ∈ X ∧ xy.2 ∈ Y ∧ sqDist F q xy.1 = xy.2} =
      {rd : (F × F) × F | rd.1 ∈ P ∧ rd.2 ∈ pinnedDistSet F q P ∧
        sqDist F q rd.1 = rd.2 ∧ rd.2 ≠ 0} := by
    ext rd
    simp only [Set.mem_setOf_eq, X, Y, Finset.mem_filter, Finset.mem_image, pinnedDistSet]
    constructor
    · rintro ⟨⟨hrP, hr0⟩, _, heq⟩
      exact ⟨hrP, ⟨rd.1, hrP, heq.symm⟩, heq, heq ▸ hr0⟩
    · rintro ⟨hrP, _, heq, hd0⟩
      have hr0 : sqDist F q rd.1 ≠ 0 := heq.symm ▸ hd0
      exact ⟨⟨hrP, hr0⟩, ⟨rd.1, ⟨hrP, hr0⟩, heq⟩, heq⟩
  have hset2 : {xx : (F × F) × (F × F) | xx.1 ∈ X ∧ xx.2 ∈ X ∧
        sqDist F q xx.1 = sqDist F q xx.2} =
      {rs : (F × F) × (F × F) | rs.1 ∈ P ∧ rs.2 ∈ P ∧
        sqDist F q rs.1 = sqDist F q rs.2 ∧ sqDist F q rs.1 ≠ 0} := by
    ext rs
    simp only [Set.mem_setOf_eq, X, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h10⟩, ⟨h2, _⟩, heq⟩; exact ⟨h1, h2, heq, h10⟩
    · rintro ⟨h1, h2, heq, h10⟩; exact ⟨⟨h1, h10⟩, ⟨h2, heq ▸ h10⟩, heq⟩
  rw [hset1, hset2] at hcs
  rw [hDcard, div_le_iff₀ hDpos]
  set N1 : ℝ := (Set.ncard {rd : (F × F) × F | rd.1 ∈ P ∧ rd.2 ∈ pinnedDistSet F q P ∧
      sqDist F q rd.1 = rd.2 ∧ rd.2 ≠ 0} : ℝ)
  set N2 : ℝ := (Set.ncard {rs : (F × F) × (F × F) | rs.1 ∈ P ∧ rs.2 ∈ P ∧
      sqDist F q rs.1 = sqDist F q rs.2 ∧ sqDist F q rs.1 ≠ 0} : ℝ)
  have hN1_nn : 0 ≤ N1 := Nat.cast_nonneg _
  have hN2_nn : 0 ≤ N2 := Nat.cast_nonneg _
  have hY_nn : 0 ≤ (Y.card : ℝ) := Nat.cast_nonneg _
  have hsq : N1 ^ 2 ≤ ((Y.card : ℝ) ^ ((1 : ℝ) / 2) * N2 ^ ((1 : ℝ) / 2)) ^ 2 :=
    pow_le_pow_left₀ hN1_nn hcs 2
  have hrhs_sq : ((Y.card : ℝ) ^ ((1 : ℝ) / 2) * N2 ^ ((1 : ℝ) / 2)) ^ 2 = (Y.card : ℝ) * N2 := by
    rw [mul_pow, ← Real.rpow_natCast ((Y.card : ℝ) ^ ((1 : ℝ) / 2)) 2,
      ← Real.rpow_natCast (N2 ^ ((1 : ℝ) / 2)) 2,
      ← Real.rpow_mul hY_nn, ← Real.rpow_mul hN2_nn]
    norm_num
  rw [hrhs_sq] at hsq
  calc N1 ^ 2 ≤ (Y.card : ℝ) * N2 := hsq
    _ ≤ (D.card : ℝ) * N2 := mul_le_mul_of_nonneg_right hY_le_D hN2_nn
    _ = N2 * (D.card : ℝ) := mul_comm _ _

end Audit.A3254
