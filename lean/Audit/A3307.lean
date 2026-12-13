import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.PUnit
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Image
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Ultrafilter
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Sequences
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Data.Int.Interval

set_option autoImplicit false

namespace Audit.A3307

open Filter
open scoped Classical
variable {α : Type}
def noAtom (p : Ultrafilter α) : Prop := p.toFilter ≤ cofinite
def bigBox (R : α → α → Prop) : Prop :=
  ∃ B C : Set α, B.Infinite ∧ C.Infinite ∧ ∀ b ∈ B, ∀ c ∈ C, R b c
def iterBox (R : α → α → Prop) : Prop :=
  ∃ p q : Ultrafilter α, noAtom p ∧ noAtom q ∧
    (∀ᶠ b in p.toFilter, ∀ᶠ c in q.toFilter, R b c) ∧
    (∀ᶠ c in q.toFilter, ∀ᶠ b in p.toFilter, R b c)
theorem atomFreeOn (B : Set α) (hb : B.Infinite) :
    ∃ p : Ultrafilter α, noAtom p ∧ ∀ᶠ b in p.toFilter, b ∈ B := by
  let L := cofinite ⊓ principal B
  haveI : L.NeBot := cofinite_inf_principal_neBot_iff.mpr hb
  have h := Ultrafilter.of_le L
  exact ⟨Ultrafilter.of L,h.trans inf_le_left,le_principal_iff.mp (h.trans inf_le_right)⟩
theorem rectangle (R : α → α → Prop) : iterBox R ↔ bigBox R := by
  classical
  constructor
  · rintro ⟨p,q,hp,hq,hb,hc⟩
    let P := fun x : α × α => (∀ᶠ b in p.toFilter, R b x.2) ∧
      (∀ᶠ c in q.toFilter, R x.1 c) ∧ R x.1 x.2
    let S := fun x y : α × α => x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ R x.1 y.2 ∧ R y.1 x.2
    have ext : ∀ t : Finset (α × α), (∀ x ∈ t, P x) → ∃ y, P y ∧ ∀ x ∈ t, S x y := by
      intro t ht
      have u : ∀ᶠ b in p.toFilter, ∀ x ∈ t, x.1 ≠ b ∧ R b x.2 := by
        apply (eventually_all_finite t.finite_toSet).2
        intro x hx
        have hn : ∀ᶠ b in cofinite, x.1 ≠ b := by
          simp [Filter.Eventually, mem_cofinite,Set.compl_setOf]
        exact (hn.filter_mono hp).and (ht x hx).1
      obtain ⟨b, hb', hu⟩ := (hb.and u).exists
      have v : ∀ᶠ c in q.toFilter, ∀ x ∈ t, x.2 ≠ c ∧ R x.1 c := by
        apply (eventually_all_finite t.finite_toSet).2
        intro x hx
        have hn : ∀ᶠ c in cofinite, x.2 ≠ c := by
          simp [Filter.Eventually, mem_cofinite,Set.compl_setOf]
        exact (hn.filter_mono hq).and (ht x hx).2.1
      obtain ⟨c,hc',he,hv⟩ := (hc.and (hb'.and v)).exists
      exact ⟨(b,c),⟨hc',hb',he⟩,fun x hx =>
        ⟨(hu x hx).1,(hv x hx).1,(hv x hx).2,(hu x hx).2⟩⟩
    obtain ⟨f,hf,h⟩ := exists_seq_of_forall_finset_exists P S ext
    have inj1 : Function.Injective (fun i => (f i).1) := by
      intro i j hij
      exact le_antisymm (le_of_not_gt fun e => (h j i e).1 hij.symm)
        (le_of_not_gt fun e => (h i j e).1 hij)
    have inj2 : Function.Injective (fun i => (f i).2) := by
      intro i j hij
      exact le_antisymm (le_of_not_gt fun e => (h j i e).2.1 hij.symm)
        (le_of_not_gt fun e => (h i j e).2.1 hij)
    refine ⟨_,_,Set.infinite_range_of_injective inj1,Set.infinite_range_of_injective inj2,?_⟩
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rcases lt_trichotomy i j with e|rfl|e
    · exact (h i j e).2.2.1
    · exact (hf i).2.2
    · exact (h j i e).2.2.2
  · rintro ⟨B,C,hB,hC,h⟩
    obtain ⟨p,hp,up⟩ := atomFreeOn B hB
    obtain ⟨q,hq,uq⟩ := atomFreeOn C hC
    exact ⟨p,q,hp,hq,up.mono (fun b hb => uq.mono (fun c hc => h b hb c hc)),
      uq.mono (fun c hc => up.mono (fun b hb => h b hb c hc))⟩
def claim_4 : Prop := ∀ A : Set ℕ+, iterBox (fun (b c : ℕ+) => b+c ∈ A) ↔ bigBox (fun (b c : ℕ+) => b+c ∈ A)
theorem prove_claim_4 : claim_4 := fun _ => rectangle _
def claim_43 : Prop := ∀ (G : Type) [Group G] [Countable G] (A : Set G),
  iterBox (fun (b c : G) => b*c ∈ A) ↔ bigBox (fun (b c : G) => b*c ∈ A)
theorem prove_claim_43 : claim_43 := fun _ _ _ _ => rectangle _

open Topology
noncomputable def proportion (A : Set α) (F : Finset α) : ℝ :=
  ((F.filter (· ∈ A)).card : ℝ) / F.card
abbrev Window (X : Type) := ℕ → Finset X
noncomputable def upperD (F : Window α) (A : Set α) : ℝ :=
  limsup (fun n => proportion A (F n)) atTop
def densAt (F : Window α) (A : Set α) (d : ℝ) :=
  Tendsto (fun n => proportion A (F n)) atTop (𝓝 d)
noncomputable def gapSet (F D : Finset α) : ℝ :=
  (((F \ D) ∪ (D \ F)).card : ℝ) / F.card
def stableShifts (F : Window α) (T : α → α) :=
  Tendsto (fun n => gapSet (F n) ((F n).image T)) atTop (𝓝 0)
def natWin (F : Window ℕ+) : Prop :=
  (∀ n, (F n).Nonempty) ∧ ∀ m : ℕ+, stableShifts F (· + m)
def twoWin {G : Type} [Group G] (F : Window G) : Prop :=
  (∀ n, (F n).Nonempty) ∧ ∀ g : G, stableShifts F (· * g) ∧ stableShifts F (g * ·)
def subseq (P Q : Window α) : Prop := ∃ r : ℕ → ℕ, StrictMono r ∧ Q = P ∘ r
def prefixN : Window ℕ+ := fun n => (Finset.range (n+1)).image (fun k => (⟨k+1, by omega⟩ : ℕ+))
def claim_1 : Prop := ∀ A : Set ℕ+, 0 < upperD prefixN A → bigBox (fun (b c : ℕ+) => b+c ∈ A)
def claim_2 : Prop := ∀ A : Set ℕ+, (∃ F, natWin F ∧ 0 < upperD F A) →
  bigBox (fun (b c : ℕ+) => b+c ∈ A)
def claim_3 : Prop := ∀ (G : Type) [Group G] [Countable G] (F : Window G),
  twoWin F → ∀ A : Set G, 0 < upperD F A → bigBox (fun (b c : G) => b*c ∈ A)
def winOne : Window Unit := fun _ => {()}
theorem wholeOne : densAt winOne Set.univ 1 := by
  simpa [densAt,proportion,winOne] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
theorem twoOne : twoWin winOne := by
  constructor
  · intro n; simp [winOne]
  · intro g
    have h : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    cases g
    constructor <;> simpa [stableShifts,gapSet,winOne] using h
theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have pos : 0 < upperD winOne Set.univ := by
    have u := wholeOne
    unfold densAt at u
    unfold upperD
    rw [u.limsup_eq]
    norm_num
  obtain ⟨B,_,hb,_⟩ := h Unit winOne twoOne Set.univ pos
  exact hb B.toFinite
def rowDens (R : α → α → Prop) (F : Window α) (p : Ultrafilter α)
    (d : α → ℝ) : Prop :=
  ∀ n, densAt F {b | R b n ∧ {c | R b c} ∈ p} (d n)
def positiveRows (R : α → α → Prop) (F : Window α) : Prop :=
  ∃ (p : Ultrafilter α) (d : α → ℝ) (L : ℝ), noAtom p ∧
    rowDens R F p d ∧ Tendsto d p.toFilter (𝓝 L) ∧ 0 < L
def claim_5 : Prop := ∀ A : Set ℕ+, (∃ F, natWin F ∧
    positiveRows (fun (b c : ℕ+) => b+c ∈ A) F) → bigBox (fun (b c : ℕ+) => b+c ∈ A)
def claim_44 : Prop := ∀ (G : Type) [Group G] [Countable G] (A : Set G),
  (∃ F, twoWin F ∧ positiveRows (fun (b c : G) => b*c ∈ A) F) →
    bigBox (fun (b c : G) => b*c ∈ A)
def denseRet (A : Set α) (R : α → α → Prop) (F : Window α) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (H : Window α) (p : Ultrafilter α) (d : α → ℝ) (L : ℝ),
  subseq F H ∧ noAtom p ∧ densAt H A a ∧ rowDens R H p d ∧ Tendsto d p.toFilter (𝓝 L) ∧ a^2-ε ≤ L
def claim_9 : Prop := ∀ (A : Set ℕ+) F, natWin F → ∀ a, densAt F A a →
    denseRet A (fun (b c : ℕ+) => b+c ∈ A) F a
def claim_45 : Prop := ∀ (G : Type) [Group G] [Countable G] (A : Set G) F,
  twoWin F → ∀ a, densAt F A a → denseRet A (fun (b c : G) => b*c ∈ A) F a
theorem refute_claim_45 : ¬ claim_45 := by
  intro h
  obtain ⟨H,p,d,L,_,hp,_⟩ := h Unit Set.univ winOne twoOne 1 wholeOne 1 (by norm_num)
  have he : (∅ : Set Unit) ∈ p.toFilter := hp (by simp [mem_cofinite])
  exact Filter.empty_notMem p.toFilter he

def diagFree (A : Set ℕ+) :=
  ∃ (t : ℕ+) (B : Set ℕ+), B.Infinite ∧
    ∀ b ∈ B, ∀ c ∈ B, b ≠ c → t+(b+c) ∈ A
def claim_75 : Prop :=
  (∀ A : Set ℕ+, 0 < upperD prefixN A → diagFree A) → claim_1
theorem prove_claim_75 : claim_75 := by
  intro h A hA
  obtain ⟨t,B,hB,h⟩ := h A hA
  let eB := hB.natEmbedding B
  let f : ℕ ↪ ℕ+ := ⟨fun i => (eB i).val,fun _ _ he => eB.injective (Subtype.ext he)⟩
  let u : ℕ → ℕ+ := fun i => t+f (2*i)
  let v : ℕ → ℕ+ := fun i => f (2*i+1)
  have hu : Function.Injective u := by
    intro i j e
    have hij := f.injective (add_left_cancel e)
    omega
  have hv : Function.Injective v := by
    intro i j e
    have hij := f.injective e
    omega
  refine ⟨_,_,Set.infinite_range_of_injective hu,Set.infinite_range_of_injective hv,?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  change t+f (2*i) + f (2*j+1) ∈ A
  rw [add_assoc]
  exact h _ (eB (2*i)).property _ (eB (2*j+1)).property (by
    intro e
    have he := f.injective e
    omega)

open Topology
def grows (F : Window α) : Prop := Tendsto (fun n => (F n).card) atTop atTop
theorem cardGrows [Infinite α] (F : Window α) (hne : ∀ n, (F n).Nonempty)
    (op : α → α → α) (ho : ∀ x, Function.Injective (op x))
    (ht : ∀ y, stableShifts F (fun x => op x y)) : grows F := by
  classical
  apply tendsto_atTop.2
  intro k
  let b := Infinite.natEmbedding α
  have pos : (0:ℝ) < k+1 := by positivity
  have ev : ∀ᶠ n in atTop, ∀ i ∈ Finset.range k,
      gapSet (F n) ((F n).image fun x => op x (b i)) < 1/((k:ℝ)+1) := by
    apply (eventually_all_finite (Finset.range k).finite_toSet).mpr
    intro i _
    exact (ht (b i)).eventually (gt_mem_nhds (by positivity))
  filter_upwards [ev] with n hn
  by_contra! hh
  obtain ⟨x,hx⟩ := hne n
  have sub : (Finset.range k).image (op x ∘ b) ⊆ F n := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    by_contra ha
    let D := (F n).image fun z => op z (b i)
    have mem : op x (b i) ∈ ((F n) \ D) ∪ (D \ (F n)) :=
      Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hx,ha⟩))
    have hg := hn i hi
    let S := ((F n) \ D) ∪ (D \ (F n))
    change (S.card : ℝ) / (F n).card < 1 / ((k:ℝ)+1) at hg
    have p : (0:ℝ) < (F n).card := by exact_mod_cast (hne n).card_pos
    have hs : (1:ℝ) ≤ S.card := by
      exact_mod_cast (show 1 ≤ S.card from Finset.card_pos.mpr ⟨_,mem⟩)
    have hl : ((F n).card:ℝ) < k := by exact_mod_cast hh
    have h1 := (div_lt_div_iff₀ p pos).mp hg
    nlinarith
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ ((ho x).comp b.injective),Finset.card_range] at h
  exact Nat.not_le.mpr hh h
theorem posMany (F : Window α) (h : grows F) (A : Set α) (ha : 0 < upperD F A) :
    A.Infinite := by
  intro hfin
  have hi : Tendsto (fun n => ((F n).card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h
  have ht : Tendsto (fun n => proportion A (F n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => ?_) (fun n => ?_)
      ((tendsto_const_nhds (x:= (hfin.toFinset.card : ℝ))).div_atTop hi)
    · unfold proportion
      positivity
    · apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card (show (F n).filter (· ∈ A) ⊆ hfin.toFinset from
        fun x hx => hfin.mem_toFinset.mpr (Finset.mem_filter.mp hx).2)
  exact lt_irrefl (0:ℝ) (ha.trans_eq ht.limsup_eq)

open MeasureTheory
open scoped ENNReal
def commonHits (B : ℕ → Set α) (σ : ℕ → ℕ) (n : ℕ) :=
  {x | ∀ i < n+1, x ∈ B (σ i)}
def claim_6 : Prop := ∀ (X : Type) [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (B : ℕ → Set X), (∀ n, MeasurableSet (B n)) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ n, ENNReal.ofReal ε ≤ μ (B n)) →
    ∃ σ : ℕ → ℕ, Function.Injective σ ∧ ∀ n, 0 < μ (commonHits B σ n)
theorem prove_claim_6 : claim_6 := by
  intro X _ μ _ B hm he
  obtain ⟨ε,hε,h⟩ := he
  let T := fun k : ℕ => ⋃ j ≥ k, B j
  have hT : Antitone T := by
    intro a b hab
    exact Set.iUnion₂_mono' (fun j hj => ⟨j,le_trans hab hj,Set.Subset.rfl⟩)
  have htm : ∀ k, NullMeasurableSet (T k) μ := by
    intro k
    exact (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hm j).nullMeasurableSet
  have hp : 0 < μ (⋂ n, T n) := by
    rw [hT.measure_iInter htm ⟨0, measure_ne_top μ _⟩]
    apply lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hε)
    exact le_iInf fun n => (h n).trans (measure_mono (fun _ hx => Set.mem_iUnion₂.mpr ⟨n,le_rfl,hx⟩))
  let hits := fun t : Finset ℕ => {x | ∀ k ∈ t, x ∈ B k}
  have good : ∀ᵐ x ∂μ, ∀ t, x ∈ hits t → 0 < μ (hits t) := by
    apply ae_all_iff.mpr
    intro t
    by_cases h0 : μ (hits t) = 0
    · exact (show ∀ᵐ x ∂μ, x ∉ hits t from by simpa [ae_iff] using h0).mono
        fun _ hxt hx => (hxt hx).elim
    · exact Eventually.of_forall fun _ _ => pos_iff_ne_zero.mpr h0
  obtain ⟨x,hx,g⟩ := ((frequently_ae_mem_iff.mpr hp.ne').and_eventually good).exists
  have ub : ∀ k, ∃ j ≥ k, x ∈ B j := by
    intro k
    obtain ⟨j,hj,hmj⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx k)
    exact ⟨j,hj,hmj⟩
  have hi : {j | x ∈ B j}.Infinite := by
    intro fin
    obtain ⟨N,hN⟩ := fin.bddAbove
    obtain ⟨j,hj,hxj⟩ := ub (N+1)
    exact Nat.not_succ_le_self _ (hj.trans (hN hxj))
  let f := hi.natEmbedding _
  let σ := fun n => (f n).val
  refine ⟨σ,fun _ _ e => f.injective (Subtype.ext e),fun n => ?_⟩
  let t := (Finset.range (n+1)).image σ
  have hmem : x ∈ hits t := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact (f i).property
  exact (g t hmem).trans_le (measure_mono fun y hy i hi =>
    hy _ (Finset.mem_image_of_mem σ (Finset.mem_range.mpr hi)))

open MeasureTheory Topology
open scoped ENNReal
abbrev Sample := ℕ → Bool
noncomputable def observed (A : ℕ → Set α) (x : α) : Sample := fun k => decide (x ∈ A k)
noncomputable def empRaw {Y : Type} [MeasurableSpace Y] (g : α → Y) (D : Finset α) : Measure Y :=
  (D.card : ℝ≥0∞)⁻¹ • ∑ x ∈ D, Measure.dirac (g x)
theorem empAt {Y : Type} [MeasurableSpace Y] (g : α → Y) (D : Finset α)
    (E : Set Y) (hE : MeasurableSet E) :
    empRaw g D E = ENNReal.ofReal (proportion (g ⁻¹' E) D) := by
  classical
  rcases D.eq_empty_or_nonempty with rfl|hd
  · simp [empRaw,proportion]
  rw [empRaw,Measure.smul_apply,smul_eq_mul,FunLike.coe_sum,Finset.sum_apply]
  simp only [Measure.dirac_apply' _ hE,Set.indicator,Pi.one_apply,proportion,
    ENNReal.ofReal_div_of_pos (show (0:ℝ) < D.card by exact_mod_cast hd.card_pos),ENNReal.ofReal_natCast]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp [div_eq_mul_inv,mul_comm,Set.mem_preimage]
noncomputable def empirical {Y : Type} [MeasurableSpace Y] (g : α → Y)
    (D : Finset α) (hD : D.Nonempty) : ProbabilityMeasure Y :=
  ⟨empRaw g D, ⟨by
    have hp : (D.card : ℝ) ≠ 0 := by exact_mod_cast hD.card_pos.ne'
    rw [empAt g D _ MeasurableSet.univ]
    simp [proportion,div_self hp]⟩⟩
theorem samplesAt (g : α → Sample) (D : Finset α) (hD : D.Nonempty)
    (E : Set Sample) (he : IsClopen E) :
    ((empirical g D hD E : NNReal) : ℝ) = proportion (g ⁻¹' E) D := by
  rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
  change (empRaw g D E).toReal = _
  rw [empAt _ _ _ he.isOpen.measurableSet, ENNReal.toReal_ofReal]
  unfold proportion
  positivity
def eventK (i : ℕ) : Set Sample := {x | x i = true}
theorem eventKClopen (i : ℕ) : IsClopen (eventK i) :=
  (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply i)

theorem fractionUpper (F : Window α) (A : Set α) :
    IsBoundedUnder (· ≤ ·) atTop (fun n => proportion A (F n)) := by
  refine ⟨1,eventually_map.mpr (Eventually.of_forall (fun n => ?_))⟩
  change proportion A (F n) ≤ 1
  unfold proportion
  rcases (F n).eq_empty_or_nonempty with h|h
  · simp [h]
  · apply (div_le_iff₀ (show (0:ℝ) < (F n).card by exact_mod_cast h.card_pos)).mpr
    rw [one_mul]
    exact_mod_cast Finset.card_filter_le _ _
def hitsHigh (F : Window α) (A : ℕ → Set α) :=
  ∃ σ : ℕ → ℕ, Function.Injective σ ∧ ∀ n, 0 < upperD F (commonHits A σ n)
theorem empiricalMeet (F : Window α) (hne : ∀ n, (F n).Nonempty) (A : ℕ → Set α)
    (d : ℕ → ℝ) (hd : ∀ n, densAt F (A n) (d n))
    (ε : ℝ) (he : 0 < ε) (he' : ∀ n, ε ≤ d n) : hitsHigh F A := by
  let g := observed A
  let seq := fun n => empirical g (F n) (hne n)
  let u := hyperfilter ℕ
  obtain ⟨μ,_,hh⟩ := isCompact_univ.ultrafilter_le_nhds (u.map seq)
    (by rw [le_principal_iff];exact univ_mem)
  have ht : Tendsto seq u.toFilter (𝓝 μ) := hh
  have pass (E : Set Sample) (hE : IsClopen E) :
      Tendsto (fun n => proportion (g ⁻¹' E) (F n)) u.toFilter (𝓝 (μ E : ℝ)) := by
    have ht' := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto ht hE
    have hu := (NNReal.continuous_coe.tendsto (μ E)).comp ht'
    exact hu.congr' (Eventually.of_forall fun n => samplesAt g (F n) (hne n) E hE)
  have atK (i : ℕ) : g ⁻¹' eventK i = A i := by
    ext x
    simp [g,observed,eventK]
  have lower (i : ℕ) : ENNReal.ofReal ε ≤ (μ : Measure Sample) (eventK i) := by
    have hk := pass (eventK i) (eventKClopen i)
    rw [atK] at hk
    have eq := tendsto_nhds_unique ((hd i).mono_left Nat.hyperfilter_le_atTop) hk
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((he' i).trans_eq eq)
  obtain ⟨σ,hσ,hp⟩ := prove_claim_6 Sample μ eventK
    (fun i => (eventKClopen i).isOpen.measurableSet) ⟨ε,he,lower⟩
  refine ⟨σ,hσ,fun n => ?_⟩
  let E := commonHits eventK σ n
  have hE : IsClopen E := by
    have eq : E = ⋂ k ∈ Finset.range (n+1), eventK (σ k) := by
      ext x
      simp [E,commonHits]
    rw [eq]
    exact isClopen_biInter_finset fun i _ => eventKClopen _
  have pre : g ⁻¹' E = commonHits A σ n := by
    ext x
    simp [g,E,observed,eventK,commonHits]
  have hl := pass E hE
  rw [pre] at hl
  have cp : MapClusterPt (μ E : ℝ) atTop (fun j => proportion (commonHits A σ n) (F j)) :=
    mapClusterPt_iff_ultrafilter.mpr ⟨u,Nat.hyperfilter_le_atTop,hl⟩
  have pos : 0 < (μ E : ℝ) := by
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
    exact ENNReal.toReal_pos (hp n).ne' (measure_ne_top _ _)
  exact pos.trans_le (cp.le_limsup (fractionUpper F _))
def claim_7 : Prop := ∀ (F : Window ℕ+), natWin F → ∀ (A : ℕ → Set ℕ+) (d : ℕ → ℝ),
  (∀ i, densAt F (A i) (d i)) → (∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ d i) → hitsHigh F A
theorem prove_claim_7 : claim_7 := by
  rintro F h A d hd ⟨ε,he,hle⟩
  exact empiricalMeet F h.1 A d hd ε he hle

open Topology
def rich (R : α → α → Prop) (F : Window α) (L : Set α) (d : α → ℝ) (ε : ℝ) :=
  0 < ε ∧ (∀ c, densAt F {b | R b c ∧ b ∈ L} (d c)) ∧
  ∀ t : Finset α, (↑t : Set α) ⊆ L → {c | (∀ b ∈ t, R b c) ∧ ε < d c}.Infinite
def claim_8 : Prop := ∀ A : Set ℕ+,
  (∃ F L d ε, natWin F ∧ rich (fun (b c : ℕ+) => b+c ∈ A) F L d ε) →
  bigBox (fun (b c : ℕ+) => b+c ∈ A)
theorem farEntry {e : α → ℕ} (he : Function.Injective e) (n : ℕ)
    {A : Set α} (ha : A.Infinite) : ∃ a ∈ A, n < e a := by
  by_contra! hc
  apply ha
  exact ((Set.finite_Iic n).preimage he.injOn).subset fun a h => hc a h
theorem farLimit (e : α → ℕ) (f : ℕ → α) (hf : ∀ i, i < e (f i)) :
    Tendsto f atTop cofinite := by
  intro V hV
  have fin : (Vᶜ).Finite := hV
  obtain ⟨k,hk⟩ := (fin.image e).bddAbove
  change ∀ᶠ n in atTop, f n ∈ V
  filter_upwards [eventually_ge_atTop k] with n hn
  by_contra hb
  exact (not_lt_of_ge ((hk (Set.mem_image_of_mem e hb)).trans hn)) (hf n)
theorem richBox [Countable α] {R : α → α → Prop} {F : Window α} {L : Set α} {d : α → ℝ}
    {ε : ℝ} (hne : ∀ i, (F i).Nonempty) (hg : grows F) (hr : rich R F L d ε) : bigBox R := by
  classical
  obtain ⟨he,hd,h⟩ := hr
  obtain ⟨e,hi⟩ := Countable.exists_injective_nat α
  have find (n : ℕ) : ∃ c, (∀ b ∈ L, e b ≤ n → R b c) ∧ ε < d c ∧ n < e c := by
    have fin : (L ∩ e ⁻¹' (Set.Iic n)).Finite :=
      ((Set.finite_Iic n).preimage hi.injOn).subset Set.inter_subset_right
    obtain ⟨c,⟨hc,hc'⟩,hc''⟩ := farEntry hi n
      (h fin.toFinset (fun x hx => (fin.mem_toFinset.mp hx).1))
    exact ⟨c,fun b hb hbn => hc b (fin.mem_toFinset.mpr ⟨hb,hbn⟩),hc',hc''⟩
  choose c hc hc' hc'' using find
  let D := fun i => {b | R b (c i) ∧ b ∈ L}
  obtain ⟨σ,hσ,hpos⟩ := empiricalMeet F hne D (d ∘ c) (fun i => hd (c i)) ε he
    (fun i => (hc' i).le)
  have good (n : ℕ) := farEntry hi n (posMany F hg _ (hpos n))
  choose b hb hb' using good
  have mem (n i : ℕ) (h : i ≤ n) : R (b n) (c (σ i)) ∧ b n ∈ L :=
    hb n i (by omega)
  let p := (hyperfilter ℕ).map b
  let q := (hyperfilter ℕ).map (c ∘ σ)
  have ts : Tendsto σ atTop atTop := by
    simpa [Nat.cofinite_eq_atTop] using hσ.tendsto_cofinite
  apply (rectangle R).mp
  refine ⟨p,q,(farLimit e b hb').mono_left Nat.hyperfilter_le_atTop,
    ((farLimit e c hc'').comp ts).mono_left Nat.hyperfilter_le_atTop,?_,?_⟩
  · change ∀ᶠ n in (hyperfilter ℕ).toFilter, ∀ᶠ m in (hyperfilter ℕ).toFilter, R (b n) (c (σ m))
    apply Eventually.of_forall
    intro n
    filter_upwards [(ts.eventually (eventually_ge_atTop (e (b n)))).filter_mono
      Nat.hyperfilter_le_atTop] with m hm
    exact hc _ _ (mem n n le_rfl).2 hm
  · change ∀ᶠ i in (hyperfilter ℕ).toFilter, ∀ᶠ n in (hyperfilter ℕ).toFilter, R (b n) (c (σ i))
    apply Eventually.of_forall
    intro i
    filter_upwards [(eventually_ge_atTop i).filter_mono Nat.hyperfilter_le_atTop] with n hn
    exact (mem n i hn).1
theorem prove_claim_8 : claim_8 := by
  rintro A ⟨F,L,d,ε,hf,h⟩
  exact richBox hf.1 (cardGrows F hf.1 (· + ·) (fun _ => add_right_injective _) hf.2) h

theorem rowsHelp [Countable α] {R : α → α → Prop} {F : Window α}
    (hne : ∀ i, (F i).Nonempty) (hg : Infinite α → grows F) (h : positiveRows R F) :
    bigBox R := by
  obtain ⟨p,d,a,hp,hd,ht,ha⟩ := h
  let L := {b | {c | R b c} ∈ p}
  have alwaysInf {A : Set α} (hu : ∀ᶠ c in p.toFilter, c ∈ A) : A.Infinite :=
    frequently_cofinite_mem_iff_infinite.mp (hu.frequently.filter_mono hp)
  have hi : Infinite α := by
    by_contra hfin
    haveI := not_infinite_iff_finite.mp hfin
    exact (alwaysInf (A:=Set.univ) (Eventually.of_forall (fun _ => trivial))) Set.finite_univ
  refine richBox (L:=L) (d:=d) (ε:=a/2) hne (hg hi) ⟨half_pos ha,hd,?_⟩
  intro t hs
  have hh : ∀ᶠ c in p.toFilter, ∀ b ∈ t, R b c :=
    (eventually_all_finite t.finite_toSet).mpr fun b hb => hs hb
  exact alwaysInf (hh.and (ht.eventually (lt_mem_nhds (half_lt_self ha))))
theorem prove_claim_5 : claim_5 := by
  rintro A ⟨F,hf,h⟩
  exact rowsHelp hf.1 (fun _ => cardGrows F hf.1 (· + ·) (fun _ => add_right_injective _) hf.2) h
theorem prove_claim_44 : claim_44 := by
  rintro G _ _ A ⟨F,hf,h⟩
  apply rowsHelp hf.1 _ h
  intro hG
  exact cardGrows F hf.1 (· * ·) (fun _ => mul_right_injective _) (fun y => (hf.2 y).1)

open Topology
def coneU (A : Set α) : Set (Ultrafilter α) := {p | A ∈ p}
def compactBase (X : Type) : Prop :=
  TopologicalSpace.IsTopologicalBasis (Set.range (coneU (α:=X))) ∧
  CompactSpace (Ultrafilter X) ∧ T2Space (Ultrafilter X)
def extendU (X : Type) : Prop :=
  ∀ (K : Type) [TopologicalSpace K] [T2Space K] [CompactSpace K] (f : X → K),
    ∃! g : Ultrafilter X → K, Continuous g ∧ g ∘ pure = f ∧
      ∀ p : Ultrafilter X, ∀ y, g p = y ↔ ∀ U ∈ 𝓝 y, f ⁻¹' U ∈ p
theorem clBase (X : Type) : compactBase X := by
  exact ⟨ultrafilterBasis_is_basis,inferInstance,inferInstance⟩
theorem clExt (X : Type) : extendU X := by
  intro K _ _ _ f
  let g := Ultrafilter.extend f
  have hg : Continuous g := continuous_ultrafilter_extend f
  have hp : g ∘ pure = f := ultrafilter_extend_extends f
  refine ⟨g,⟨hg,hp,?_⟩,?_⟩
  · intro p y
    have ht : Tendsto f p.toFilter (𝓝 (g p)) := by
      rw [← hp]
      exact (hg.tendsto p).comp (Ultrafilter.tendsto_pure_self p)
    constructor
    · rintro rfl
      exact fun _ hU => ht hU
    · exact fun h => tendsto_nhds_unique ht (show Tendsto f p.toFilter (𝓝 y) from fun _ hu => h _ hu)
  · rintro u ⟨hu,he,_⟩
    exact denseRange_pure.equalizer hu hg (he.trans hp.symm)
def claim_52 : Prop := compactBase ℕ+ ∧ DenseRange (pure : ℕ+ → Ultrafilter ℕ+) ∧
  Function.Injective (pure : ℕ+ → Ultrafilter ℕ+) ∧
  (∀ A : Set ℕ+, (pure : ℕ+ → Ultrafilter ℕ+) ⁻¹' coneU A = A) ∧
  ∀ A B : Set ℕ+, coneU A ∩ coneU B = coneU (A ∩ B)
theorem prove_claim_52 : claim_52 := by
  refine ⟨clBase _,denseRange_pure,Ultrafilter.pure_injective,fun _ => rfl,?_⟩
  intro A B
  ext x
  exact Filter.inter_mem_iff.symm
/- §2 p.7. Extension uniqueness precedes the separate characterization. -/
def claim_53 : Prop :=
  ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : ℕ+ → K),
    (∃! e : Ultrafilter ℕ+ → K, Continuous e ∧ ∀ n : ℕ+, e (pure n) = f n) ∧
    (∀ e : Ultrafilter ℕ+ → K, Continuous e → (∀ n : ℕ+, e (pure n) = f n) →
       ∀ (p : Ultrafilter ℕ+) (x : K), (∀ V ∈ 𝓝 x, f ⁻¹' V ∈ p) ↔ e p = x)
theorem prove_claim_53 : claim_53 := by
  intro K _ _ _ f
  constructor
  · have h : Ultrafilter.extend f ∘ pure = f := ultrafilter_extend_extends f
    refine ⟨Ultrafilter.extend f, ⟨continuous_ultrafilter_extend f, fun n => congrFun h n⟩, ?_⟩
    rintro u ⟨hu, he⟩
    exact denseRange_pure.equalizer hu (continuous_ultrafilter_extend f)
      ((show u ∘ pure = f from funext he).trans h.symm)
  · intro e he hf p x
    have ht : Tendsto f p.toFilter (𝓝 (e p)) := by
      rw [← (show e ∘ pure = f from funext hf)]
      exact (he.tendsto p).comp (Ultrafilter.tendsto_pure_self p)
    constructor
    · intro hx
      exact tendsto_nhds_unique ht
        (show Tendsto f p.toFilter (𝓝 x) from fun _ hv => hx _ hv)
    · rintro rfl V hV
      exact ht hV
def claim_70 : Prop := ∀ (G : Type) [Group G] [Countable G], compactBase G ∧ extendU G
theorem prove_claim_70 : claim_70 := fun _ _ _ => ⟨clBase _,clExt _⟩
def prodL {G : Type} [Group G] (p q : Ultrafilter G) : Ultrafilter G :=
  p.bind fun x => q.map (x * ·)
def prodR {G : Type} [Group G] (p q : Ultrafilter G) : Ultrafilter G :=
  q.bind fun y => p.map (· * y)
def claim_71 : Prop := ∀ (G : Type) [Group G] [Countable G] (A : Set G) (g : G),
  {h | h*g ∈ A} = {h | {k | h*k ∈ A} ∈ (pure g : Ultrafilter G)}
theorem prove_claim_71 : claim_71 := by
  intro G _ _ A g
  ext h
  simp
def claim_72 : Prop := ∀ (G : Type) [Group G] [Countable G] (p q r : Ultrafilter G),
  prodL (prodL p q) r = prodL p (prodL q r) ∧ prodR (prodR p q) r = prodR p (prodR q r) ∧
  ∀ x y : G, prodL (pure x) (pure y) = pure (x*y) ∧ prodR (pure x) (pure y) = pure (x*y)
theorem prove_claim_72 : claim_72 := by
  intro G _ _ p q r
  refine ⟨?_,?_,fun x y => ⟨rfl,rfl⟩⟩
  · ext A
    change {x | {y | {z | (x*y)*z ∈ A} ∈ r} ∈ q} ∈ p ↔
      {x | {y | {z | x*(y*z) ∈ A} ∈ r} ∈ q} ∈ p
    simp only [mul_assoc]
  · ext A
    change {z | {y | {x | (x*y)*z ∈ A} ∈ p} ∈ q} ∈ r ↔
      {z | {y | {x | x*(y*z) ∈ A} ∈ p} ∈ q} ∈ r
    simp only [mul_assoc]
def sumU (p q : Ultrafilter ℕ+) : Ultrafilter ℕ+ := p.bind fun x => q.map (x + ·)
def claim_54 : Prop := ∀ (p q : Ultrafilter ℕ+),
  (∀ A, A ∈ sumU p q ↔ {n | {m | n+m ∈ A} ∈ q} ∈ p) ∧
  (∃ F : ℕ+ → Ultrafilter ℕ+,
    (∀ n, Tendsto (fun m => (pure (n+m) : Ultrafilter ℕ+)) q.toFilter (𝓝 (F n))) ∧
    Tendsto F p.toFilter (𝓝 (sumU p q))) ∧
  ∀ n m : ℕ+, sumU (pure n) (pure m) = pure (n+m)
theorem prove_claim_54 : claim_54 := by
  intro p q
  refine ⟨fun A => Iff.rfl,⟨fun n => q.map (n + ·),?_,?_⟩,?_⟩
  · intro n
    exact (Ultrafilter.tendsto_pure_self (q.map (n + ·))).comp
      (show Tendsto (fun m => n+m) q.toFilter (q.map (n + ·)).toFilter from le_rfl)
  · exact (ultrafilter_converges_iff (u:=p.map (fun n => q.map (n + ·))) (x:=sumU p q)).mpr rfl
  · intro n m
    ext A
    rfl
def claim_55 : Prop := ∃ p q : Ultrafilter ℕ+, sumU p q ≠ sumU q p

def isLower (k : ℕ+) := ∃ n : ℕ, 4^n ≤ k.val ∧ k.val < 2*4^n
def lowSeq (n : ℕ) : ℕ+ := ⟨4^n,by positivity⟩
def highSeq (n : ℕ) : ℕ+ := ⟨2*4^n,by positivity⟩
theorem prove_claim_55 : claim_55 := by
  let p := (hyperfilter ℕ).map lowSeq
  let q := (hyperfilter ℕ).map highSeq
  let A := {x : ℕ+ | isLower x}
  have small (x : ℕ+) : ∀ᶠ n in (hyperfilter ℕ).toFilter, x.val < 4^n := by
    filter_upwards [(eventually_ge_atTop x.val).filter_mono Nat.hyperfilter_le_atTop] with n hn
    exact lt_of_le_of_lt hn (Nat.lt_pow_self (by decide : 1 < 4))
  have hin : A ∈ sumU q p := by
    change {x | {y | isLower (x+y)} ∈ p} ∈ q
    refine Filter.univ_mem' (fun x => ?_)
    change ∀ᶠ n in (hyperfilter ℕ).toFilter, isLower (x + lowSeq n)
    filter_upwards [small x] with n hn
    refine ⟨n,?_⟩
    change 4^n ≤ x.val + 4^n ∧ x.val + 4^n < 2*4^n
    omega
  have hout : A ∉ sumU p q := by
    intro h
    change ∀ᶠ x in p.toFilter, ∀ᶠ y in q.toFilter, isLower (x+y) at h
    obtain ⟨x,hx⟩ := h.exists
    change ∀ᶠ n in (hyperfilter ℕ).toFilter, isLower (x + highSeq n) at hx
    obtain ⟨n, hn, k, lo, hi⟩ := ((small x).and hx).exists
    change 4^k ≤ x.val + 2*4^n at lo
    change x.val + 2*4^n < 2*4^k at hi
    by_cases hkn : k ≤ n
    · have := Nat.pow_le_pow_right (by decide : 0 < 4) hkn
      omega
    · have hge := Nat.pow_le_pow_right (by decide : 0 < 4) (show n+1 ≤ k by omega)
      rw [pow_succ] at hge
      omega
  exact ⟨p,q,fun e => hout (e.symm ▸ hin)⟩
def claim_56 : Prop :=
  (∀ f : ℕ+ → ℂ, (∃ r : ℝ, ∀ n, ‖f n‖ ≤ r) →
   ∀ m n : ℕ+, Tendsto (fun k => f (n+k)) (pure m : Ultrafilter ℕ+).toFilter (𝓝 (f (n+m)))) ∧
  ∀ (A : Set ℕ+) (p : Ultrafilter ℕ+) (n : ℕ+),
    Tendsto (fun m => if n+m ∈ A then (1:ℂ) else 0) p.toFilter
      (𝓝 (if {m | n+m ∈ A} ∈ p then (1:ℂ) else 0))
theorem prove_claim_56 : claim_56 := by
  constructor
  · intro f _ m n
    exact tendsto_pure_nhds (fun k => f (n+k)) m
  · intro A p n
    split
    next h =>
      apply tendsto_const_nhds.congr'
      filter_upwards [show {m | n+m ∈ A} ∈ p.toFilter from h] with m hm
      exact (if_pos hm).symm
    next h =>
      apply tendsto_const_nhds.congr'
      filter_upwards [show {m | n+m ∈ A}ᶜ ∈ p.toFilter from Ultrafilter.compl_mem_iff_notMem.mpr h] with m hm
      exact (if_neg hm).symm

open Filter Topology MeasureTheory
open scoped Classical ENNReal InnerProductSpace

abbrev W (X : Type) := ℕ → Finset X
abbrev U (X : Type) := Ultrafilter X
abbrev N := ℕ+
variable {X : Type}
def subW (A B : W X) : Prop := ∃ f : ℕ → ℕ, StrictMono f ∧ B = A ∘ f
def aftW (A B : W X) : Prop := ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ᶠ j in atTop, B j = A (f j)
def smallMove (A : W X) (f : X → X) : Prop := stableShifts A f
def fol (A : W N) : Prop := natWin A
def folG [Group X] (A : W X) : Prop := (∀ i, (A i).Nonempty) ∧
  ∀ g, smallMove A (· * g) ∧ smallMove A (g * ·)
noncomputable def dens (A : W X) (S : Set X) (i : ℕ) : ℝ :=
  ((A i).filter (· ∈ S)).card / ((A i).card : ℝ)
noncomputable def upper (A : W X) (S : Set X) := upperD A S
def hasD (A : W X) (S : Set X) (c : ℝ) : Prop := Tendsto (dens A S) atTop (𝓝 c)
def free (p : U X) : Prop := noAtom p
def sumsets (A : Set N) : Prop := ∃ B C : Set N, B.Infinite ∧ C.Infinite ∧
  ∀ b ∈ B, ∀ c ∈ C, b+c ∈ A
def prodsets [Group X] (A : Set X) : Prop := ∃ B C : Set X, B.Infinite ∧ C.Infinite ∧
  ∀ b ∈ B, ∀ c ∈ C, b*c ∈ A
def minus (A : Set N) (m : N) := {n | n+m ∈ A}
def uMinus (A : Set N) (p : U N) := {n | minus A n ∈ p}
def lo (A : Set N) (p q : U N) : Prop := uMinus A q ∈ p
def plu (i : ℕ) : N := ⟨i+1, Nat.succ_pos _⟩
def seg (n : ℕ) := (Finset.range n).image plu
def std : W N := fun n => seg (n+1)
def preInter (A : ℕ → Set X) (σ : ℕ → ℕ) (i : ℕ) := {x | ∀ j ≤ i, x ∈ A (σ j)}
abbrev CF (Y : Type) := Y → ℂ
def bd (f : CF X) := ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M
def realF (f : CF X) := ∀ x, (f x).im = 0
def posF (f : CF X) := realF f ∧ ∀ x, 0 ≤ (f x).re
def withinI (f : CF X) (a b : ℝ) :=
  realF f ∧ ∀ x, a ≤ (f x).re ∧ (f x).re ≤ b
def inheritI (f g : CF X) :=
  ∀ a b : ℝ, a ≤ b → withinI f a b → withinI g a b
noncomputable def avr (F : W X) (f : CF X) (i : ℕ) : ℂ :=
  (∑ n ∈ F i, f n) / (F i).card
noncomputable def avgR (F : W X) (f : X → ℝ) (i : ℕ) : ℝ :=
  (∑ n ∈ F i, f n) / (F i).card
noncomputable def energy (F : W X) (f : CF X) : ℕ → ℝ :=
  avgR F (fun n => ‖f n‖^2)
noncomputable def sn (F : W X) (f : CF X) : ℝ≥0∞ :=
  limsup (fun i => ENNReal.ofReal (Real.sqrt (energy F f i))) atTop
def inL (F : W X) (f : CF X) : Prop := sn F f < ⊤
def ip (F : W X) (f g : CF X) (z : ℂ) : Prop :=
  Tendsto (avr F fun n => f n * star (g n)) atTop (𝓝 z)
def hasIP (F : W X) (f g : CF X) : Prop := ∃ z, ip F f g z
def shift (f : CF N) (m : N) : CF N := fun n => f (n+m)
def uShift (f : CF N) (p : U N) (h : CF N) : Prop :=
  ∀ n, Tendsto (fun m => f (n+m)) p.toFilter (𝓝 (h n))
noncomputable def ind (A : Set X) : CF X := fun x => if x ∈ A then 1 else 0
def claim_10 : Prop :=
  ∀ (f : CF N) F (a : ℝ), posF f → bd f → fol F → ip F 1 f a →
    ∀ ε : ℝ, 0 < ε → ∃ B p h, ∃ (v : N → ℝ) (z : ℝ),
      subW F B ∧ free p ∧ uShift f p h ∧ ip B 1 f a ∧
      (∀ m, ip B (shift f m) h (v m)) ∧ Tendsto v p.toFilter (𝓝 z) ∧ a^2-ε ≤ z
def seqC (F : W X) (f : ℕ → CF X) : Prop :=
  (∀ j, inL F (f j)) ∧ ∀ ε : ℝ, 0 < ε → ∃ j, ∀ m ≥ j, ∀ n ≥ j, sn F (f m - f n) ≤ ENNReal.ofReal ε
def convL (F : W X) (f : ℕ → CF X) (v : CF X) : Prop :=
  inL F v ∧ Tendsto (fun j => sn F (v - f j)) atTop (𝓝 0)
def claim_11 : Prop := ∀ F, fol F → ∀ f, seqC F f →
  ∃ B v, subW F B ∧ convL B f v ∧
    (∀ a b : ℝ, a ≤ b → (∀ j, withinI (f j) a b) → withinI v a b)
def claim_12 : Prop := ∀ F, fol F → (∀ n, F n ⊆ F (n+1)) →
  ∀ f, seqC F f → ∃ v, convL F f v
def claim_13 : Prop :=
  ∀ F, fol F → ∀ (u : ℕ → CF N), (∀ j, inL F (u j) ∧ sn F (u j) = 1) →
    (∀ j k, j ≠ k → ip F (u j) (u k) 0) →
    ∀ v, inL F v → ∀ z : ℕ → ℂ, (∀ j, ip F v (u j) (z j)) →
      (∑' j, ENNReal.ofReal (‖z j‖^2)) ≤ (sn F v)^2
noncomputable def chi (θ : ℝ) (k : N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * θ)
def trig (f : CF N) := ∃ (r : ℕ) (c : Fin r → ℂ) (θ : Fin r → ℝ),
  (∀ i, 0 ≤ θ i ∧ θ i < 1) ∧ ∀ n, f n = ∑ i, c i * chi (θ i) n
def nearC (S : Set (CF X)) (F : W X) (f : CF X) :=
  ∀ ε : ℝ, 0 < ε → ∃ v ∈ S, sn F (f-v) < ENNReal.ofReal ε
def bes (F : W N) : Set (CF N) := {f | nearC {g | trig g} F f}
def anti (F : W N) (f : CF N) :=
  inL F f ∧ ∀ θ : ℝ, 0 ≤ θ → θ < 1 → Tendsto (avr F (fun n => f n * chi θ n)) atTop (𝓝 0)
def minC (F : W X) (S : Set (CF X)) (f v : CF X) :=
  v ∈ S ∧ ∀ w ∈ S, sn F (f-v) ≤ sn F (f-w)
def claim_14 : Prop := ∀ F, fol F → ∀ f, inL F f →
  ∃ B u v, subW F B ∧ u ∈ bes B ∧ anti B v ∧ f = u+v ∧ minC B (bes B) f u ∧ inheritI f u
def claim_15 : Prop := ∀ F, fol F →
  (∀ θ : ℝ, 0 < θ → θ < 1 → Tendsto (avr F (chi θ)) atTop (𝓝 0)) ∧
  (∀ a b, trig a → trig b → hasIP F a b)
def subC (F : W X) (S : Set (CF X)) :=
  0 ∈ S ∧ (∀ u ∈ S, inL F u) ∧ (∀ u ∈ S, ∀ v ∈ S, u+v ∈ S) ∧
    ∀ c : ℂ, ∀ u ∈ S, c • u ∈ S
def closedC (F : W X) (S : Set (CF X)) :=
  ∀ f, inL F f → nearC S F f → f ∈ S
def family (P : W N → Set (CF N)) :=
  ∀ F, fol F → subC F (P F) ∧ (∀ c, (fun _ => c) ∈ P F) ∧
    (∀ u ∈ P F, (fun i => star (u i)) ∈ P F) ∧
    (∀ u ∈ P F, ∀ v ∈ P F, hasIP F u v) ∧
    (∀ u ∈ P F, ∀ v ∈ P F, realF u → realF v →
      (fun i => (Complex.ofReal (max (u i).re (v i).re))) ∈ P F) ∧
    closedC F (P F) ∧ ∀ B, fol B → aftW F B → P F ⊆ P B
def orthC (F : W N) (S : Set (CF N)) (v : CF N) :=
  inL F v ∧ ∀ u ∈ S, ip F u v 0
def claim_16 : Prop := family bes
def projC (F : W N) (S : Set (CF N)) (f u : CF N) :=
  orthC F S (f-u) ∧ minC F S f u ∧ inheritI f u
def claim_17 : Prop :=
  ∀ P, family P → ∀ F, fol F → ∀ f, inL F f →
    ∃ B u, subW F B ∧ projC B (P B) f u
def claim_18 : Prop :=
  ∀ P, family P → ∀ F, fol F → ∀ f, inL F f →
    ∃ B, subW F B ∧ ∀ u ∈ P B, hasIP B f u
def uniqueC (F : W N) (S : Set (CF N)) (f u : CF N) :=
  (∀ v ∈ S, orthC F S (f-v) → sn F (u-v) = 0) ∧
    ∀ v ∈ S, minC F S f v → sn F (u-v) = 0
def claim_19 : Prop :=
  ∀ P, family P → ∀ F, fol F → ∀ f, inL F f → ∀ B, subW F B →
    ∀ u, projC B (P B) f u → uniqueC B (P B) f u

def hubCompact {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗᵢ[ℂ] H) (x : H) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ K : N, ∀ m : N, ∃ k : N, k ≤ K ∧
    ‖T^[m.val] x - T^[k.val] x‖ ≤ e
def hubWeak {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗᵢ[ℂ] H) (x : H) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ y, ∀ F, fol F →
    hasD F {n | e ≤ ‖inner ℂ (T^[n.val] x) y‖} 0
def claim_21 : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →ₗᵢ[ℂ] H),
    (∀ a b, hubCompact T a → hubWeak T b → inner ℂ a b = 0) ∧
    (∀ x : H, ∃! p : H × H, hubCompact T p.1 ∧ hubWeak T p.2 ∧ x = p.1 + p.2)
def cmp (F : W N) (f : CF N) : Prop :=
  inL F f ∧ ∀ ε : ℝ, 0 < ε → ∃ K : N, ∀ m : N, ∃ k : N, k ≤ K ∧
    sn F (shift f m - shift f k) < ENNReal.ofReal ε
def wm (F : W N) (f : CF N) : Prop :=
  inL F f ∧ ∀ h, bd h → ∀ B, subW F B → ∀ z : CF N,
    (∀ n, ip B (shift f n) h (z n)) → ∀ ε : ℝ, 0 < ε → upper B {n | ε < ‖z n‖} = 0
def claim_22 : Prop :=
  ∀ F, fol F → ∀ f, wm F f → ∀ B, subW F B → ∀ h, inL B h → ∀ z : CF N,
    (∀ n, ip B (shift f n) h (z n)) → Tendsto (avgR B (fun n => ‖z n‖)) atTop (𝓝 0)
def claim_23 : Prop :=
  ∀ F, fol F → ∀ f h, cmp F f → wm F h → ip F f h 0
def altBlocks (a : ℕ → N) (f : CF N) : Prop :=
  ∀ (k : ℕ) (n : N), a k ≤ n → n < a (k+1) →
    f n = if n.val < (a (k+1)).val / 2 then (-1:ℂ)^n.val else -((-1:ℂ)^n.val)
def claim_25 : Prop := ∀ a : ℕ → N, StrictMono a →
  Tendsto (fun k => ((a k).val : ℝ) / (a (k+1)).val) atTop (𝓝 0) →
  let F : W N := fun k => seg (a k).val
  fol F ∧ (∃ f, altBlocks a f) ∧ ∀ f, altBlocks a f → bd f ∧ sn F (shift f 2-f) = 0 ∧
    cmp F f ∧ (∀ θ : ℝ, 0 ≤ θ → θ < 1 → ip F f (chi θ) 0) ∧ anti F f
def decomposition (F : W N) (f u v : CF N) :=
  cmp F u ∧ wm F v ∧ f = u + v ∧ inheritI f u
def claim_26 : Prop := ∀ F, fol F → ∀ f, inL F f →
  ∃ B u v, subW F B ∧ decomposition B f u v
def mCompact {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (T : Y → Y) (f : CF Y) :=
  MemLp f 2 μ ∧ ∀ e : ℝ, 0 < e → ∃ K : N, ∀ m : N, ∃ k : N, k ≤ K ∧
    eLpNorm (fun x => f (T^[m.val] x) - f (T^[k.val] x)) 2 μ ≤ ENNReal.ofReal e
def claim_28 : Prop := ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
  (T : Y → Y), MeasurePreserving T μ μ →
  (∀ z : ℂ, mCompact μ T (fun _ => z)) ∧
  (∀ f, mCompact μ T f → mCompact μ T (fun x => (‖f x‖ : ℂ))) ∧
  (∀ f g, mCompact μ T f → mCompact μ T g →
    (∀ᵐ x ∂μ, (f x).im=0 ∧ (g x).im=0) →
    mCompact μ T (fun x => (Complex.ofReal (min (f x).re (g x).re))) ∧
    mCompact μ T (fun x => (Complex.ofReal (max (f x).re (g x).re))))
def claim_29 : Prop := ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
  (T : Y → Y), MeasurePreserving T μ μ →
  ∀ f : CF Y, MemLp f 2 μ → ∀ a b : ℝ, a ≤ b →
  (∀ᵐ x ∂μ, (f x).im = 0 ∧ a ≤ (f x).re ∧ (f x).re ≤ b) →
  ∀ g, mCompact μ T g →
    (∀ h, mCompact μ T h → eLpNorm (f-g) 2 μ ≤ eLpNorm (f-h) 2 μ) →
    (∀ᵐ x ∂μ, (g x).im = 0 ∧ a ≤ (g x).re ∧ (g x).re ≤ b)
def claim_30 : Prop := ∀ (J : Type) [Countable J] (a : J → CF N), (∀ i, bd (a i)) →
  ∃ (Y : Type) (_ : MetricSpace Y), CompactSpace Y ∧
    ∃ (T : Y → Y) (f : J → Y → ℂ) (x : Y), Continuous T ∧ (∀ j, Continuous (f j)) ∧
      DenseRange (fun n : ℕ => T^[n] x) ∧ ∀ (n : N) (j : J), a j n = f j (T^[n.val] x)
def sparseIntervals : W N := fun k =>
  ((Finset.range (k+1)).image fun j => plu (2^(k+1)-1+j))
noncomputable def spikes (n : N) : ℂ :=
  ∑' j : ℕ, if n.val = 2^(j+1) then (Real.sqrt (j+1) : ℂ) else 0
def claim_31 : Prop :=
  let F := sparseIntervals
  let f := spikes
  fol F ∧ inL F f ∧ (∀ j, energy F f j = (1 / ((j:ℝ)+1)) * |Real.sqrt (j+1)|^2 ∧
    energy F f j = 1) ∧ ¬ nearC {h | bd h} F f ∧
    Tendsto (fun k : ℕ => sn F (fun n => if (f n).re ≤ (k:ℝ) then f n else 0)) atTop (𝓝 0)
def claim_32 : Prop := ∀ ε : ℝ, 0 < ε → ∀ F, fol F →
  ∀ (a b c : CF N), a ∈ bes F → bd a → posF a → anti F b → bd b → realF b →
    cmp F c → bd c → posF c →
    ∃ B p u v, subW F B ∧ (∀ E ∈ p, 0 < upper B E) ∧
      {n | sn B (shift c n-c) < ENNReal.ofReal (ε/3)} ∈ p ∧
      uShift a p u ∧ sn B (u-a) < ENNReal.ofReal (ε/3) ∧
      uShift b p v ∧ ∃ z : ℝ, 0 ≤ z ∧ ip B c v z

def basU (Y : Type) : Set (Set (U Y)) := Set.range (fun A : Set Y => {p | A ∈ p})
def topU (Y : Type) : TopologicalSpace (U Y) :=
  TopologicalSpace.generateFrom (basU Y)
def ess (F : W X) (p : U X) := ∀ A ∈ p, 0 < upper F A
def measured (F : W X) (S : Set (U X)) (full : Bool) (borelRequired : Bool := true) : Prop :=
  letI := topU X
  letI := borel (U X)
  (borelRequired = true → MeasurableSet S) ∧ ∀ μ : Measure (U X), IsProbabilityMeasure μ → Measure.Regular μ →
    (∃ p : U ℕ, free p ∧ ∀ f : U X → ℝ, Continuous f →
      Tendsto (avgR F (fun x => f (pure x))) p.toFilter (𝓝 (∫ y, f y ∂μ))) →
    if full then μ S = 1 else 0 < μ S
def claim_33 : Prop := ∀ F, fol F → measured F {p | ess F p} true
def goodOpen {K : Type} [Group K] [TopologicalSpace K] (V : Set K) (zero : Bool) :=
  letI := borel K
  IsOpen V ∧ V.Nonempty ∧ (zero = true → 1 ∈ V) ∧
  ∃ μ : Measure K, μ.IsHaarMeasure ∧ μ (frontier V) = 0
def bohr (B : Set N) (zero : Bool) :=
  ∃ (K : Type) (_ : CommGroup K) (_ : MetricSpace K), CompactSpace K ∧
    IsTopologicalGroup K ∧ ∃ (a : N → K) (V : Set K), (∀ m n, a (m+n) = a m * a n) ∧
      goodOpen V zero ∧ B = a ⁻¹' V
def claim_34 : Prop := ∀ A B, bohr A true → bohr B true → bohr (A ∩ B) true
def claim_35 : Prop := ∀ (K : Type) [CommGroup K] [TopologicalSpace K] [T2Space K]
    [IsTopologicalGroup K] [CompactSpace K] (a : N → K), (∀ m n, a (m+n) = a m * a n) →
  ∃ H : Subgroup K, (H : Set K) = closure (Set.range a)
def claim_36 : Prop := ∀ B : Set N, B.Nonempty → bohr B false →
    ∀ F, fol F → ind B ∈ bes F ∧ ∃ d, hasD F B d ∧ 0 < d
def claim_37 : Prop := ∀ F, fol F → ∀ f, cmp F f →
  ∀ ε : ℝ, 0 < ε → ∃ B, bohr B true ∧ ∀ n ∈ B, sn F (shift f n-f) < ENNReal.ofReal ε
def claim_38 : Prop := ∀ F, fol F → ∀ f ∈ bes F, ∀ ε : ℝ, 0 < ε →
  ∃ B D, bohr B true ∧ subW F D ∧
    measured D {p | B ∈ p → ∃ g, uShift f p g ∧ sn D (g-f) < ENNReal.ofReal ε} true
def nonnegAvg (D : W X) (h : X → ℝ) (g : CF X) :=
  0 ≤ limsup (avgR D (fun n => h n * (g n).re)) atTop
def claim_39 : Prop :=
  ∀ D, fol D → ∀ f, realF f → bd f → anti D f →
  ∀ B : Set N, B.Nonempty → bohr B false → ∀ h : N → ℝ,
    (∃ M, ∀ n, |h n| ≤ M) →
    measured D {p | B ∈ p ∧ ∃ g, uShift f p g ∧ nonnegAvg D h g} false
def claim_40 : Prop := ∀ F, fol F → ∀ f, trig f → ∀ p : U N,
  ∃ h, uShift f p h ∧ trig h ∧ sn F h = sn F f
def tempered (F : W N) := fol F ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
  (((Finset.range (n+1)).biUnion fun k => ((F (n+1)).product (F k)).image
    fun p => (p.1.val : ℤ) - p.2.val).card : ℝ) ≤ C * (F (n+1)).card
def ergodicLimit (F : W N) :=
  ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] (T : Y → Y),
  MeasurePreserving T μ μ → ∀ f : CF Y, Integrable f μ →
    ∃ g : CF Y, Integrable g μ ∧ (∀ᵐ x ∂μ, g (T x) = g x) ∧
      (∀ᵐ x ∂μ, Tendsto (avr F (fun n => f (T^[n.val] x))) atTop (𝓝 (g x)))
def claim_41 : Prop := ∀ F, tempered F → ergodicLimit F
def claim_42 : Prop := ∀ F, fol F → ∀ h ∈ bes F, bd h →
  ∃ D, subW F D ∧ measured D {p | ∃ g, uShift h p g ∧ sn D g = sn D h} true

variable {G : Type} [Group G]
def rightS (A : Set G) (g : G) : Set G := {x | x*g ∈ A}
def uRight (A : Set G) (p : U G) : Set G := {x | {g | x*g ∈ A} ∈ p}
def pLeft (A : Set G) (p q : U G) := uRight A q ∈ p
def pRight (A : Set G) (p q : U G) := {y | rightS A y ∈ p} ∈ q
def gShift (f : CF G) (g : G) : CF G := fun h => f (h*g)
def gUShift (f : CF G) (p : U G) (h : CF G) : Prop :=
  ∀ x, Tendsto (fun g => f (x*g)) p.toFilter (𝓝 (h x))
abbrev Vec (n : N) := EuclideanSpace ℂ (Fin n.val)
def matrixCF (a : CF G) :=
  ∃ (n : N) (v w : Vec n) (M : G → (Vec n ≃ₗᵢ[ℂ] Vec n)),
    (∀ u, M 1 u = u) ∧ (∀ g h u, M (g*h) u = M g (M h u)) ∧
      ∀ g, a g = inner ℂ (M g w) v
def gBes (F : W G) (f : CF G) := nearC {a | matrixCF a} F f
def gAnti (F : W G) (f : CF G) :=
  inL F f ∧ ∀ a, matrixCF a → Tendsto (avr F (fun n => f n * a n)) atTop (𝓝 0)
def gCmp (F : W G) (f : CF G) :=
  inL F f ∧ ∀ ε : ℝ, 0 < ε → ∃ E : Finset G, ∀ g, ∃ h ∈ E,
    sn F (gShift f g - gShift f h) < ENNReal.ofReal ε
def gWM (F : W G) (f : CF G) :=
  inL F f ∧ ∀ h, bd h → ∀ D, subW F D → ∀ z : CF G,
    (∀ g, ip D (gShift f g) h (z g)) → ∀ ε : ℝ, 0 < ε →
    ∀ B, folG B → hasD B {g | ε < ‖z g‖} 0
def gBohr (B : Set G) (zero : Bool) :=
  ∃ (K : Type) (_ : Group K) (_ : TopologicalSpace K), T2Space K ∧ CompactSpace K ∧
    IsTopologicalGroup K ∧ ∃ (a : G →* K) (V : Set K), goodOpen V zero ∧ B = a ⁻¹' V
def claim_46 : Prop := ∀ (Y : Type) [Group Y] [Countable Y] (F : W Y), folG F →
  ∀ f, inL F f → ∃ D u, subW F D ∧ inL D u ∧ gBes D u ∧ gAnti D (f-u) ∧ inheritI f u
def claim_47 : Prop := ∀ (Y : Type) [Group Y] [Countable Y] (F : W Y), folG F →
  ∀ f, inL F f → ∃ D u v, subW F D ∧ gCmp D u ∧ gWM D v ∧ f=u+v ∧ inheritI f u
def claim_48 : Prop := ∀ (Y : Type) [Group Y] [Countable Y] (F : W Y), folG F →
  ∀ f, gCmp F f → ∀ ε : ℝ, 0 < ε → ∃ B : Set Y, gBohr B true ∧
    ∀ g ∈ B, sn F (gShift f g-f) < ENNReal.ofReal ε
def claim_49 : Prop := ∀ (Y : Type) [Group Y] [Countable Y] (F : W Y), folG F →
  ∀ h, bd h → gBes F h → ∃ D, subW F D ∧
    measured D {p | ∃ g, gUShift h p g ∧ sn D g = sn D h} true
def claim_51 : Prop :=
  ∀ a b : ℕ → ℕ, (∀ j, a j < b j) → Tendsto (fun j => b j-a j) atTop atTop →
    fol (fun j => (Finset.Ico (a j) (b j)).image plu)
def stone (Y : Type) : Prop :=
  letI := topU Y
  TopologicalSpace.IsTopologicalBasis (basU Y) ∧ CompactSpace (U Y) ∧ T2Space (U Y)
def ucExt (Y : Type) : Prop :=
  letI := topU Y
  ∀ (K : Type) [TopologicalSpace K] [T2Space K] [CompactSpace K] (f : Y → K),
    (∃! e : U Y → K, Continuous e ∧ ∀ y, e (pure y) = f y) ∧
    (∀ e : U Y → K, Continuous e → (∀ y, e (pure y) = f y) →
      ∀ (p : U Y) (k : K), (∀ V ∈ 𝓝 k, f ⁻¹' V ∈ p) ↔ e p = k)
noncomputable def cellNorm (F : W N) (n : ℕ) (f : CF N) :=
  Real.sqrt (∑ j ∈ F n, ‖f j‖^2)
def claim_57 : Prop := ∀ F, fol F →
  (∀ f g n, cellNorm F n (f+g) ≤ cellNorm F n f + cellNorm F n g) ∧
  (∀ f g, sn F (f+g) ≤ sn F f + sn F g) ∧
  subC F {f | inL F f} ∧ sn F 0 = 0 ∧
  ∀ c : ℂ, ∀ f, inL F f → sn F (c • f) = ENNReal.ofReal ‖c‖ * sn F f
def claim_58 : Prop :=
  ∀ F B, fol F → fol B → aftW F B → ∀ f, sn B f ≤ sn F f
def claim_59 : Prop := ∀ F, fol F → ∀ f g z, inL F f → inL F g → ip F f g z →
  ENNReal.ofReal ‖z‖ ≤ sn F f * sn F g
def claim_60 : Prop := ∀ F, fol F → ∀ f, inL F f →
  ∃ B, subW F B ∧ ∀ D, subW B D → sn D f = sn F f
def claim_61 : Prop := ∀ F, fol F → ∀ f h, inL F f → inL F h → ∃ B, subW F B ∧ hasIP B f h
def claim_62 : Prop := ∀ F, fol F → ∀ f ∈ bes F, ∀ h, anti F h → ip F f h 0
def claim_64 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →ₗᵢ[ℂ] H),
  ∀ S : Set H, S = {x | hubCompact T x} ∨ S = {x | hubWeak T x} →
    IsClosed S ∧ (∃ V : Submodule ℂ H, (V : Set H) = S) ∧ ∀ x ∈ S, T x ∈ S
def claim_65 : Prop := ∀ F, fol F →
  (∀ f, trig f → cmp F f) ∧ (∀ f ∈ bes F, cmp F f) ∧
  closedC F {f | cmp F f} ∧ subC F {f | cmp F f}
def claim_66 : Prop := ∀ F, fol F → ∀ h, wm F h → (∀ f ∈ bes F, ip F h f 0) ∧ anti F h
/- §4.1 p.34, observation between Definitions 4.2 and 4.3.
   U1 is the first enumerated condition of Theorem 4.1 (p.32).
   The left side spells out its density by §1 p.2 using set intersections.
   The right side is membership in Ess(Ψ) from Definition 4.2. -/
def claim_67 : Prop :=
  ∀ Φ : W N, fol Φ → ∀ Ψ : W N, subW Φ Ψ → ∀ p : U N,
    (∀ E ∈ p, 0 < limsup
      (fun i => ((E ∩ (Ψ i : Set N)).ncard : ℝ) / ((Ψ i).card : ℝ)) atTop) ↔
    p ∈ {q | ess Ψ q}
def claim_68 : Prop := (∃ F, fol F ∧ ¬ ergodicLimit F) ∧
  (∀ F, fol F → ∃ B, subW F B ∧ ergodicLimit B)
def claim_69 : Prop := ∀ F, fol F → ∃ B, subW F B ∧ tempered B
def claim_73 : Prop := ∀ (Y : Type) [Group Y] [Countable Y] (F : W Y), folG F →
    measured F {p | ess F p} true ∧ ∀ B : Set Y, B.Nonempty → gBohr B false →
      gBes F (ind B) ∧ ∃ d, hasD F B d ∧ 0 < d
def leth : Set N := {x | ∃ k : N, 4^k.val ≤ x.val ∧ 2*x.val ≤ 3*4^k.val}
def claim_74 : Prop := 0 < upper std leth ∧
  ¬ ∃ (t : N) (B : Set N), B.Infinite ∧ ∀ b ∈ B, ∀ c ∈ B, b+c+t ∈ leth
def finiteDimCharts (Y : Type) [TopologicalSpace Y] : Prop :=
  SecondCountableTopology Y ∧
  ∃ n : ℕ, ∀ x : Y, ∃ (V : Set Y) (D : Set (Fin n → ℝ)),
    x ∈ V ∧ IsOpen V ∧ IsOpen D ∧ Nonempty (V ≃ₜ D)
def nilGrp (Y : Type) [Group Y] : Prop :=
  ∃ (r : ℕ) (L : ℕ → Subgroup Y), L 0 = ⊤ ∧ L r = ⊥ ∧ ∀ j < r, L (j+1) ≤ L j ∧
    ∀ a : Y, ∀ b ∈ L j, a*b*a⁻¹*b⁻¹ ∈ L (j+1)
def basicNil (f : CF N) :=
  ∃ (Y : Type) (_ : Group Y) (_ : TopologicalSpace Y),
   IsTopologicalGroup Y ∧ T2Space Y ∧ finiteDimCharts Y ∧ nilGrp Y ∧
    ∃ (D : Subgroup Y) (g : Y) (F : Y → ℂ), DiscreteTopology D ∧
      (∃ S : Set Y, IsCompact S ∧ ∀ y : Y, ∃ x ∈ S, ∃ z ∈ D, x*z=y) ∧
      Continuous F ∧ (∀ x, ∀ z ∈ D, F (x*z) = F x) ∧
      ∀ n, f n = F (g^n.val)
def besNil (F : W N) : Set (CF N) := {v | inL F v ∧ nearC {f | basicNil f} F v}
def claim_63 : Prop := (∀ a, basicNil a → ∀ F, fol F → ∃ z : ℂ, Tendsto (avr F a) atTop (𝓝 z)) ∧
  family besNil

theorem prove_claim_67 : claim_67 := by
  intro Φ _ Ψ _ p
  have density (E : Set N) :
      limsup (fun i => ((E ∩ (Ψ i : Set N)).ncard : ℝ) / ((Ψ i).card : ℝ)) atTop =
      upper Ψ E := by
    unfold upper upperD
    congr 1
    funext i
    have hi : E ∩ (Ψ i : Set N) = (↑((Ψ i).filter (· ∈ E)) : Set N) := by
      ext x
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter, and_comm]
    rw [hi, Set.ncard_coe_finset]
    rfl
  constructor
  · intro h E hE
    exact (h E hE).trans_eq (density E)
  · intro h E hE
    exact (h E hE).trans_eq (density E).symm
noncomputable def rootEnergy (F : W X) (f : CF X) (i : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (energy F f i))
theorem prove_claim_58 : claim_58 := by
  rintro F B _ _ ⟨r,hr,he⟩ f
  have hh : rootEnergy B f =ᶠ[atTop] (rootEnergy F f ∘ r) := by
    filter_upwards [he] with i hi
    simp [rootEnergy,energy,avgR,hi]
  exact (limsup_congr hh).trans_le (hr.tendsto_atTop.limsup_comp_le_limsup)
theorem prove_claim_60 : claim_60 := by
  intro F _ f _
  obtain ⟨r,h,h'⟩ := exists_seq_tendsto_limsup (u:=rootEnergy F f) (f:=atTop)
  obtain ⟨φ,hφ,hφ'⟩ := strictMono_subseq_of_tendsto_atTop h'
  refine ⟨F ∘ (r ∘ φ),⟨_,hφ',rfl⟩,?_⟩
  rintro D ⟨t,ht,rfl⟩
  exact ((h.comp hφ.tendsto_atTop).comp ht.tendsto_atTop).limsup_eq

theorem prove_claim_35 : claim_35 := by
  intro K _ _ _ _ _ a ha
  let x := a 1
  have power (n : ℕ) : a (plu n) = x^(n+1) := by
    induction n with
    | zero => exact (pow_one x).symm
    | succ n ih =>
      have en : plu (n+1) = plu n + 1 := by rfl
      rw [en,ha,ih,pow_succ x (n+1)]
  refine ⟨(Subgroup.zpowers x).topologicalClosure,?_⟩
  rw [Subgroup.topologicalClosure_coe,Subgroup.coe_zpowers,closure_range_zpow_eq_pow]
  apply le_antisymm
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨n,rfl⟩
    cases n with
    | zero =>
      change x^(0:ℕ) ∈ closure (Set.range a)
      rw [pow_zero,mem_closure_iff_clusterPt]
      apply ClusterPt.mono (mapClusterPt_one_atTop_pow x)
      rw [le_principal_iff]
      change ∀ᶠ k : ℕ in atTop, x^k ∈ Set.range a
      filter_upwards [eventually_ge_atTop 1] with k hk
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact ⟨plu j,power j⟩
    | succ j => exact subset_closure ⟨plu j,power j⟩
  · apply closure_mono
    rintro _ ⟨⟨k,hk⟩,rfl⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact ⟨j+1,(power j).symm⟩

theorem intervalCard (a b : ℕ) :
    ((Finset.Ico a b).image plu).card = b-a := by
  rw [Finset.card_image_of_injective _ (by
    intro i j h
    exact Nat.succ.inj (congrArg PNat.val h)),Nat.card_Ico]
theorem prove_claim_51 : claim_51 := by
  intro a b hab ht
  let D := fun j => (Finset.Ico (a j) (b j)).image plu
  have hn (j : ℕ) : (D j).Nonempty :=
    ⟨_,Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨le_rfl,hab j⟩)⟩
  refine ⟨hn,fun m => ?_⟩
  have high : Tendsto (fun j => ((D j).card : ℝ)) atTop atTop := by
    simp only [D,intervalCard]
    exact tendsto_natCast_atTop_atTop.comp ht
  have eq : (fun a b : N => Classical.propDecidable (a=b)) = instDecidableEqPNat :=
    Subsingleton.elim _ _
  have bound (j : ℕ) :
      gapSet (D j) ((D j).image (· + m)) ≤ (m.val+m.val : ℝ) / (D j).card := by
    let E := (D j).image (· + m)
    have left : D j \ E ⊆ (Finset.Ico (a j) (a j + m.val)).image plu := by
      intro x hx
      obtain ⟨hD,hE⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hD
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hk
      refine Finset.mem_image.mpr ⟨k,Finset.mem_Ico.mpr ⟨lo,?_⟩,rfl⟩
      by_contra! h
      apply hE
      refine Finset.mem_image.mpr ⟨plu (k-m.val),Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr
        ⟨by omega,by omega⟩),?_⟩
      apply Subtype.ext
      change k-m.val+1+m.val = k+1
      omega
    have right : E \ D j ⊆ (Finset.Ico (b j) (b j + m.val)).image plu := by
      intro x hx
      obtain ⟨hE,hD⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hE
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hk
      have he : plu (k+m.val) = plu k + m := by
        apply Subtype.ext
        change k+m.val+1 = k+1+m.val
        omega
      refine Finset.mem_image.mpr ⟨k+m.val,Finset.mem_Ico.mpr ⟨?_,by omega⟩,he⟩
      by_contra! h
      exact hD (Finset.mem_image.mpr ⟨k+m.val,Finset.mem_Ico.mpr ⟨by omega,h⟩,he⟩)
    have lim := (Finset.card_union_le (D j \ E) (E \ D j)).trans
      (Nat.add_le_add (Finset.card_le_card left) (Finset.card_le_card right))
    simp only [intervalCard,Nat.add_sub_cancel_left] at lim
    unfold gapSet
    rw [eq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast lim
  unfold stableShifts
  rw [eq]
  exact squeeze_zero (fun n => by unfold gapSet; positivity) bound
    ((tendsto_const_nhds (x:=(m.val+m.val : ℝ))).div_atTop high)

theorem limAdd (a b : ℕ → ℝ≥0∞) :
    limsup (fun n => a n + b n) atTop ≤ limsup a atTop + limsup b atTop := by
  obtain ⟨r,hr,h⟩ := exists_seq_tendsto_limsup (u:=fun n => a n + b n) (f:=atTop)
  obtain ⟨x,s,hs,hx⟩ := CompactSpace.tendsto_subseq (a ∘ r)
  obtain ⟨y,t,ht,hy⟩ := CompactSpace.tendsto_subseq (b ∘ r ∘ s)
  have hu := h.comp hs.tendsto_atTop
  have hl := (hr.comp hs.tendsto_atTop).comp ht.tendsto_atTop
  have e := tendsto_nhds_unique hl ((hx.comp ht.tendsto_atTop).add hy)
  rw [e]
  exact add_le_add (hx.limsup_eq.symm.trans_le (hu.limsup_comp_le_limsup (u:=a)))
    (hy.limsup_eq.symm.trans_le ((hu.comp ht.tendsto_atTop).limsup_comp_le_limsup (u:=b)))

theorem cellAdd (F : W N) (f g : CF N) (n : ℕ) :
    cellNorm F n (f+g) ≤ cellNorm F n f + cellNorm F n g := by
  unfold cellNorm
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  have hs := Finset.sum_le_sum (s:=F n) (fun i _ =>
    show ‖(f+g) i‖^2 ≤ ‖f i‖^2 + ‖g i‖^2 + 2*(‖f i‖*‖g i‖) from by
      rw [Pi.add_apply]
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f i) (g i)) 2
      nlinarith)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hs
  have hc := Real.sum_mul_le_sqrt_mul_sqrt (F n) (fun i => ‖f i‖) (fun i => ‖g i‖)
  have hq (v : CF N) := Real.sq_sqrt
    (show 0 ≤ ∑ i ∈ F n, ‖v i‖^2 from Finset.sum_nonneg fun i _ => sq_nonneg _)
  nlinarith [hq f,hq g]

theorem rootAsCell (F : W N) (f : CF N) (n : ℕ) :
    rootEnergy F f n = ENNReal.ofReal (cellNorm F n f / Real.sqrt (F n).card) := by
  unfold rootEnergy energy avgR cellNorm
  rw [Real.sqrt_div' _ (Nat.cast_nonneg _)]
theorem snAdd (F : W N) (f g : CF N) :
    sn F (f+g) ≤ sn F f + sn F g := by
  refine le_trans (limsup_le_limsup ?_) (limAdd (rootEnergy F f) (rootEnergy F g))
  apply Eventually.of_forall
  intro n
  change rootEnergy F (f+g) n ≤ _
  simp only [rootAsCell]
  exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (cellAdd F f g n)
    (Real.sqrt_nonneg _))).trans (by rw [add_div]; exact ENNReal.ofReal_add_le)
theorem snScale (F : W N) (f : CF N) (c : ℂ) :
    sn F (c • f) = ENNReal.ofReal ‖c‖ * sn F f := by
  have scale (n : ℕ) : rootEnergy F (c • f) n = ENNReal.ofReal ‖c‖ * rootEnergy F f n := by
    unfold rootEnergy energy avgR
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum]
    rw [mul_div_assoc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),
      ENNReal.ofReal_mul (norm_nonneg _)]
  change limsup (rootEnergy F (c • f)) atTop = _
  rw [show rootEnergy F (c • f) = _ from funext scale]
  exact ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top
theorem snZero (F : W N) : sn F 0 = 0 := by
  simp [sn,energy,avgR]
theorem prove_claim_57 : claim_57 := by
  intro F _
  refine ⟨cellAdd F,snAdd F,⟨?_,fun _ h => h,?_,?_⟩,snZero F,fun c f _ => snScale F f c⟩
  · change sn F 0 < ⊤
    rw [snZero]
    simp
  · intro u hu v hv
    exact (snAdd F u v).trans_lt (ENNReal.add_lt_top.mpr ⟨hu,hv⟩)
  · intro c u hu
    change sn F (c • u) < ⊤
    rw [snScale]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu
theorem rowCS (F : W N) (f g : CF N) (n : ℕ) :
    ENNReal.ofReal ‖avr F (fun j => f j * star (g j)) n‖ ≤
      rootEnergy F f n * rootEnergy F g n := by
  rw [rootAsCell,rootAsCell,← ENNReal.ofReal_mul (by unfold cellNorm;positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold avr cellNorm
  rw [norm_div,Complex.norm_natCast,div_mul_div_comm,Real.mul_self_sqrt (by positivity)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,norm_star]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
theorem prove_claim_59 : claim_59 := by
  intro F _ f g z hf hg hz
  have hs := (ENNReal.limsup_mul_le' (f:=atTop) (u:=rootEnergy F f) (v:=rootEnergy F g)
    (.inr (ne_of_lt hg)) (.inl (ne_of_lt hf)))
  have h := ((ENNReal.continuous_ofReal.tendsto ‖z‖).comp
    (show Tendsto _ _ _ from (show Tendsto _ atTop (𝓝 z) from hz).norm)).limsup_eq
  exact h.symm.trans_le ((limsup_le_limsup (Eventually.of_forall (rowCS F f g))).trans hs)

theorem rootBound {F : W N} {f : CF N} (hf : inL F f) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ i in atTop, rootEnergy F f i < C := by
  obtain ⟨c,hc,ht⟩ := exists_between (show sn F f < ⊤ from hf)
  exact ⟨c,ht.ne,eventually_lt_of_limsup_lt hc⟩
theorem prove_claim_61 : claim_61 := by
  intro F _ f g hf hg
  obtain ⟨C,hC,bc⟩ := rootBound hf
  obtain ⟨D,hD,bd⟩ := rootBound hg
  let u := avr F fun j => f j * star (g j)
  have ev : ∀ᶠ i in atTop, u i ∈ Metric.closedBall (0:ℂ) (C*D).toReal := by
    filter_upwards [bc,bd] with i hi hj
    rw [Metric.mem_closedBall,dist_zero_right]
    have hl : ENNReal.ofReal ‖u i‖ ≤ C*D :=
      (rowCS F f g i).trans (mul_le_mul' hi.le hj.le)
    exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top hC hD)).mp hl
  obtain ⟨z,_,r,hr,ht⟩ := (isCompact_closedBall (0:ℂ) (C*D).toReal).tendsto_subseq' ev.frequently
  exact ⟨F ∘ r,⟨r,hr,rfl⟩,z,ht⟩

theorem prove_claim_34 : claim_34 := by
  rintro A B ⟨K,kg,km,kc,kt,a,V,ha,hV,rfl⟩ ⟨L,lg,lm,lc,lt,b,W,hb,hW,rfl⟩
  letI : MeasurableSpace K := borel K
  letI : MeasurableSpace L := borel L
  haveI : BorelSpace K := ⟨rfl⟩
  haveI : BorelSpace L := ⟨rfl⟩
  let f := fun n => (a n,b n)
  refine ⟨K × L,inferInstance,inferInstance,inferInstance,inferInstance,f,V ×ˢ W,
    fun m n => Prod.ext (ha m n) (hb m n),?_,rfl⟩
  obtain ⟨o1,v1,e1,μ,hμ,z1⟩ := hV
  obtain ⟨o2,v2,e2,ν,hν,z2⟩ := hW
  refine ⟨o1.prod o2,v1.prod v2,fun _ => ⟨e1 rfl,e2 rfl⟩,?_⟩
  rw [← BorelSpace.measurable_eq (α:=K × L)]
  refine ⟨μ.prod ν,inferInstance,?_⟩
  rw [frontier_prod_eq]
  exact measure_union_null (by rw [Measure.prod_prod, z2, mul_zero])
    (by rw [Measure.prod_prod, z1, zero_mul])

theorem commonCode (a b : N → N) (A B : N) (ha : ∀ n, a n ≤ A) (hb : ∀ n, b n ≤ B) :
    ∃ K : N, ∀ n, ∃ k ≤ K, a n = a k ∧ b n = b k := by
  let c : N → Fin (A.val+1) × Fin (B.val+1) := fun n =>
    (⟨(a n).val,Nat.lt_succ_of_le (ha n)⟩,⟨(b n).val,Nat.lt_succ_of_le (hb n)⟩)
  let s : Set N := Set.range (fun y : Set.range c => y.property.choose)
  have fs : s.Finite := Set.finite_range _
  obtain ⟨K,hK⟩ := fs.bddAbove
  refine ⟨K,fun n => ?_⟩
  let y : Set.range c := ⟨c n,n,rfl⟩
  have he : c n = c y.property.choose := y.property.choose_spec.symm
  exact ⟨_,hK (show y.property.choose ∈ s from ⟨y,rfl⟩),
    Subtype.ext (congrArg (fun t => t.1.val) he),Subtype.ext (congrArg (fun t => t.2.val) he)⟩
theorem lpTriangle {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (f g v : CF Y) :
    eLpNorm (f-g) 2 μ ≤ eLpNorm (f-v) 2 μ + eLpNorm (g-v) 2 μ := by
  rw [show f-g = (f-v)-(g-v) by abel]
  exact eLpNorm_sub_le (by norm_num)
theorem mComb {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {T : Y → Y} (ht : MeasurePreserving T μ μ) {f g : CF Y}
    (hf : mCompact μ T f) (hg : mCompact μ T g)
    (A : ℂ → ℂ → ℂ) (ha : Continuous (fun p : ℂ × ℂ => A p.1 p.2))
    (hb : ∀ a b c d, ‖A a b - A c d‖ ≤ ‖a-c‖ + ‖b-d‖) (hz : A 0 0 = 0) :
    mCompact μ T (fun x => A (f x) (g x)) := by
  let w := fun x => A (f x) (g x)
  have hw : MemLp w 2 μ := by
    have hm : AEStronglyMeasurable w μ :=
      ha.comp_aestronglyMeasurable (hf.1.aestronglyMeasurable.prodMk hg.1.aestronglyMeasurable)
    refine (hf.1.norm.add hg.1.norm).mono' hm (Eventually.of_forall fun x => ?_)
    simpa [w,hz] using hb (f x) (g x) 0 0
  refine ⟨hw,?_⟩
  intro e he
  have hd : 0 < e/4 := by positivity
  obtain ⟨P,hp⟩ := hf.2 _ hd
  obtain ⟨Q,hq⟩ := hg.2 _ hd
  choose a ha1 ha2 using hp
  choose b hb1 hb2 using hq
  obtain ⟨K,hK⟩ := commonCode a b P Q ha1 hb1
  let tr := fun (v : CF Y) (n : N) => v ∘ T^[n.val]
  have htr (v : CF Y) (hv : MemLp v 2 μ) (n : N) : MemLp (tr v n) 2 μ :=
    hv.comp_measurePreserving (ht.iterate n.val)
  refine ⟨K,fun n => ?_⟩
  obtain ⟨k,hk,ea,eb⟩ := hK n
  refine ⟨k,hk,?_⟩
  have du (v : CF Y) (c : N → N) (hh : ∀ m, eLpNorm (tr v m-tr v (c m)) 2 μ ≤
        ENNReal.ofReal (e/4)) (eq : c n = c k) :
      eLpNorm (tr v n - tr v k) 2 μ ≤ ENNReal.ofReal (e/2) := by
    refine (lpTriangle μ _ _ (tr v (c n))).trans ?_
    have hkn := hh k
    rw [← eq] at hkn
    exact (add_le_add (hh n) hkn).trans (by
      rw [← ENNReal.ofReal_add hd.le hd.le, show e/4+e/4=e/2 by ring])
  have hm (v : CF Y) (hv : MemLp v 2 μ) :=
    ((htr v hv n).sub (htr v hv k)).aestronglyMeasurable
  have h0 := eLpNorm_mono_ae_real (p:=2) (g:= (fun x => ‖(tr f n - tr f k) x‖) +
      (fun x => ‖(tr g n - tr g k) x‖)) (hm w hw) (Eventually.of_forall fun x =>
        hb (tr f n x) (tr g n x) (tr f k x) (tr g k x))
  refine (h0.trans (eLpNorm_add_le (by norm_num))).trans ?_
  rw [eLpNorm_norm _ (hm f hf.1),eLpNorm_norm _ (hm g hg.1)]
  exact (add_le_add (du f a ha2 ea) (du g b hb2 eb)).trans (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves])
theorem projReal (x y : ℂ) : |x.re-y.re| ≤ ‖x-y‖ :=
  Complex.abs_re_le_norm (x-y)
theorem prove_claim_28 : claim_28 := by
  intro Y _ _ _ _ μ _ T ht
  refine ⟨?_,?_,?_⟩
  · intro z
    refine ⟨memLp_const z,fun e he => ⟨1,fun n => ⟨1,le_rfl,?_⟩⟩⟩
    simp
  · intro f hf
    apply mComb ht hf hf (fun a _ => (‖a‖:ℂ)) _ _ (by simp)
    · exact Complex.continuous_ofReal.comp continuous_fst.norm
    · intro a b c d
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact (abs_norm_sub_norm_le _ _).trans (le_add_of_nonneg_right (norm_nonneg _))
  · intro f g hf hg _
    have hh (a b c d : ℂ) : max |a.re-c.re| |b.re-d.re| ≤ ‖a-c‖+‖b-d‖ :=
      max_le ((projReal a c).trans (le_add_of_nonneg_right (norm_nonneg _)))
        ((projReal b d).trans (le_add_of_nonneg_left (norm_nonneg _)))
    constructor
    · apply mComb ht hf hg (fun a b => (Complex.ofReal (min a.re b.re))) _ _ (by simp)
      · exact Complex.continuous_ofReal.comp
          ((Complex.continuous_re.comp continuous_fst).min (Complex.continuous_re.comp continuous_snd))
      · intro a b c d
        rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
        exact (abs_min_sub_min_le_max _ _ _ _).trans (hh a b c d)
    · apply mComb ht hf hg (fun a b => (Complex.ofReal (max a.re b.re))) _ _ (by simp)
      · exact Complex.continuous_ofReal.comp
          ((Complex.continuous_re.comp continuous_fst).max (Complex.continuous_re.comp continuous_snd))
      · intro a b c d
        rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
        exact (abs_max_sub_max_le_max _ _ _ _).trans (hh a b c d)

theorem eqL2 {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {u v : CF Y}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hle : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖v x‖) (h : eLpNorm v 2 μ ≤ eLpNorm u 2 μ) :
    ∀ᵐ x ∂μ, ‖u x‖ = ‖v x‖ := by
  let a : ℝ := (2:ℝ≥0∞).toReal
  have ha : 0 < a := by norm_num [a]
  have hz : (2:ℝ≥0∞) ≠ 0 := by norm_num
  have ht : (2:ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hz ht hu.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hz ht hv.aestronglyMeasurable] at h
  have hm : (fun x => ‖u x‖ₑ^a) ≤ᵐ[μ] (fun x => ‖v x‖ₑ^a) := by
    filter_upwards [hle] with x hx
    exact ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.mpr hx) ha.le
  have hh : (∫⁻ x, ‖u x‖ₑ^a ∂μ) ≠ ⊤ :=
    ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hz ht hu.aestronglyMeasurable).mp hu).ne
  have he := ae_eq_of_ae_le_of_lintegral_le hm hh
    (hv.aestronglyMeasurable.aemeasurable.enorm.pow_const a)
    ((ENNReal.rpow_le_rpow_iff (one_div_pos.mpr ha)).mp h)
  filter_upwards [he] with x hx
  apply enorm_eq_iff_norm_eq.mp
  exact le_antisymm ((ENNReal.rpow_le_rpow_iff ha).mp hx.le)
    ((ENNReal.rpow_le_rpow_iff ha).mp hx.ge)
theorem clamped (a b : ℝ) (y z : ℂ) (hy : y.im = 0 ∧ a ≤ y.re ∧ y.re ≤ b) :
    ‖y - Complex.ofReal (min (max z.re a) b)‖ ≤ ‖y-z‖ ∧
    (‖y - Complex.ofReal (min (max z.re a) b)‖ = ‖y-z‖ →
       z.im = 0 ∧ a ≤ z.re ∧ z.re ≤ b) := by
  have aux (v : ℂ) : ‖y-v‖^2 = (y.re-v.re)^2 + v.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,hy.1]
    ring
  have hl := aux (Complex.ofReal (min (max z.re a) b))
  simp only [Complex.ofReal_re,Complex.ofReal_im] at hl
  have hr := aux z
  obtain ⟨_,h1,h2⟩ := hy
  have hp := norm_nonneg (y-z)
  have hn := sq_nonneg z.im
  rcases le_total z.re a with h|h
  · rw [max_eq_right h,min_eq_left (h1.trans h2)] at hl ⊢
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]
    intro he
    have hh := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)
    have eq : z.re = a := by nlinarith [sq_nonneg (a-z.re)]
    exact ⟨by nlinarith,eq.ge,eq.le.trans (h1.trans h2)⟩
  · rw [max_eq_left h] at hl ⊢
    rcases le_total z.re b with k|k
    · rw [min_eq_left k] at hl ⊢
      exact ⟨by nlinarith,fun he => ⟨by nlinarith,h,k⟩⟩
    rw [min_eq_right k] at hl ⊢
    have hh := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr k)
    constructor
    · nlinarith
    intro he
    have eq : z.re = b := by nlinarith [sq_nonneg (z.re-b)]
    exact ⟨by nlinarith,h,eq.le⟩
theorem prove_claim_29 : claim_29 := by
  intro Y _ _ _ _ μ _ T ht f hf a b _ ha g hg hmin
  obtain ⟨hc,_,hpair⟩ := prove_claim_28 Y μ T ht
  have hr : mCompact μ T (fun x => Complex.ofReal (g x).re) := by
    apply mComb ht hg hg (fun z _ => Complex.ofReal z.re) _ _ (by simp)
    · exact Complex.continuous_ofReal.comp (Complex.continuous_re.comp continuous_fst)
    · intro w x y z
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact (projReal w y).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hl := (hpair _ _ hr (hc a) (Eventually.of_forall fun x => by simp)).2
  have hu := (hpair _ _ hl (hc b) (Eventually.of_forall fun x => by simp)).1
  let v := fun x => Complex.ofReal (min (max (g x).re a) b)
  have hv : mCompact μ T v := by simpa [v] using hu
  have hle : ∀ᵐ x ∂μ, ‖(f-v) x‖ ≤ ‖(f-g) x‖ := by
    filter_upwards [ha] with x hx
    exact (clamped a b _ _ hx).1
  filter_upwards [ha,eqL2 (hf.sub hv.1) (hf.sub hg.1) hle (hmin v hv)] with x hx he
  exact (clamped a b _ _ hx).2 he

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem isoP (T : H →ₗᵢ[ℂ] H) (i : ℕ) (x y : H) :
    ‖T^[i] x - T^[i] y‖ = ‖x-y‖ := by
  induction i with
  | zero => rfl
  | succ i h => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← map_sub,T.norm_map,h]
theorem isoTriangle (x y z : H) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z
theorem isoA (T : H →ₗᵢ[ℂ] H) (i : ℕ) (x y : H) :
    T^[i] (x+y) = T^[i] x + T^[i] y := by
  induction i with
  | zero => rfl
  | succ i h => simp only [Function.iterate_succ_apply',h,map_add]
theorem isoS (T : H →ₗᵢ[ℂ] H) (i : ℕ) (c : ℂ) (x : H) :
    T^[i] (c • x) = c • T^[i] x := by
  induction i with
  | zero => rfl
  | succ i h => simp only [Function.iterate_succ_apply',h,map_smul]
theorem isoZ (T : H →ₗᵢ[ℂ] H) (i : ℕ) : T^[i] (0:H) = 0 := by
  simpa using isoS T i 0 0
theorem compactRules (T : H →ₗᵢ[ℂ] H) :
    IsClosed {x | hubCompact T x} ∧
    (∃ V : Submodule ℂ H, (V : Set H) = {x | hubCompact T x}) ∧
    ∀ x, hubCompact T x → hubCompact T (T x) := by
  refine ⟨isClosed_of_closure_subset ?_,⟨{
    carrier := {x | hubCompact T x}
    zero_mem' := ?_
    add_mem' := ?_
    smul_mem' := ?_
    },rfl⟩,?_⟩
  · intro x hx e he
    obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.mp hx (e/3) (by positivity)
    rw [dist_eq_norm] at d
    obtain ⟨K,h⟩ := hy (e/3) (by positivity)
    refine ⟨K,fun m => ?_⟩
    obtain ⟨k,hk,hu⟩ := h m
    refine ⟨k,hk,?_⟩
    have h1 := isoTriangle (T^[m.val] x) (T^[m.val] y) (T^[k.val] x)
    have h2 := isoTriangle (T^[m.val] y) (T^[k.val] y) (T^[k.val] x)
    rw [isoP] at h1
    rw [isoP,norm_sub_rev y x] at h2
    linarith
  · intro x y hx hy e he
    obtain ⟨A,ha⟩ := hx (e/4) (by positivity)
    obtain ⟨B,hb⟩ := hy (e/4) (by positivity)
    choose a ha1 ha2 using ha
    choose b hb1 hb2 using hb
    obtain ⟨K,hK⟩ := commonCode a b A B ha1 hb1
    refine ⟨K,fun n => ?_⟩
    obtain ⟨k,hk,ea,eb⟩ := hK n
    refine ⟨k,hk,?_⟩
    have h1 := isoTriangle (T^[n.val] x) (T^[(a n).val] x) (T^[k.val] x)
    have h2 := isoTriangle (T^[n.val] y) (T^[(b n).val] y) (T^[k.val] y)
    rw [norm_sub_rev (T^[(a n).val] x) (T^[k.val] x)] at h1
    rw [norm_sub_rev (T^[(b n).val] y) (T^[k.val] y)] at h2
    have e1 := ha2 k
    have e2 := hb2 k
    rw [← ea] at e1
    rw [← eb] at e2
    rw [isoA,isoA,add_sub_add_comm]
    exact (norm_add_le _ _).trans (by linarith [ha2 n,hb2 n])
  · intro e he
    exact ⟨1,fun m => ⟨1,le_rfl,by simp [isoZ,he.le]⟩⟩
  · intro c x hx e he
    obtain ⟨K,h⟩ := hx (e/(‖c‖+1)) (by positivity)
    refine ⟨K,fun n => ?_⟩
    obtain ⟨k,hk,hu⟩ := h n
    refine ⟨k,hk,?_⟩
    rw [isoS,isoS,← smul_sub,norm_smul]
    nlinarith [(le_div_iff₀ (by positivity : 0 < ‖c‖+1)).mp hu,norm_nonneg (T^[n.val] x-T^[k.val] x)]
  · intro x hx e he
    obtain ⟨K,h⟩ := hx e he
    refine ⟨K,fun n => ?_⟩
    obtain ⟨k,hk,hu⟩ := h n
    refine ⟨k,hk,?_⟩
    rw [← Function.iterate_succ_apply,← Function.iterate_succ_apply,
      Function.iterate_succ_apply', Function.iterate_succ_apply',← map_sub, T.norm_map]
    exact hu
theorem smallDensity {F : W N} {A B C : Set N} (ha : hasD F A 0) (hb : hasD F B 0)
    (hc : C ⊆ A ∪ B) : hasD F C 0 := by
  have hu : Tendsto (fun i => dens F A i+dens F B i) atTop (𝓝 0) := by
    simpa using (show Tendsto _ _ _ from ha).add hb
  refine squeeze_zero (fun i => by unfold dens;positivity) (fun i => ?_) hu
  unfold dens
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : (F i).filter (· ∈ C) ⊆ (F i).filter (· ∈ A) ∪ (F i).filter (· ∈ B) := by
    intro x hx
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hx
    rcases hc h2 with h|h
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨h1,h⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨h1,h⟩))
  exact_mod_cast (Finset.card_le_card he).trans (Finset.card_union_le _ _)
theorem prove_claim_64 : claim_64 := by
  rintro H _ _ _ T _ (rfl|rfl)
  · exact compactRules T
  refine ⟨isClosed_of_closure_subset ?_,⟨{
    carrier := {x | hubWeak T x}
    zero_mem' := ?_
    add_mem' := ?_
    smul_mem' := ?_
    },rfl⟩,?_⟩
  · intro x hx e he y F hF
    obtain ⟨u,hu,hd⟩ := Metric.mem_closure_iff.mp hx (e/2/(‖y‖+1)) (by positivity)
    rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at hd
    have hh := hu (e/2) (by positivity) y F hF
    apply smallDensity hh hh
    intro n hn
    left
    change e ≤ ‖inner ℂ (T^[n.val] x) y‖ at hn
    change e/2 ≤ ‖inner ℂ (T^[n.val] u) y‖
    have h := norm_inner_le_norm (𝕜:=ℂ) (T^[n.val] x-T^[n.val] u) y
    rw [inner_sub_left,isoP] at h
    linarith [norm_sub_norm_le (inner ℂ (T^[n.val] x) y) (inner ℂ (T^[n.val] u) y),
      norm_nonneg (x-u)]
  · intro u v hu hv e he y F hF
    apply smallDensity (hu (e/2) (by positivity) y F hF) (hv (e/2) (by positivity) y F hF)
    intro n hn
    change e ≤ ‖inner ℂ (T^[n.val] (u+v)) y‖ at hn
    rw [isoA,inner_add_left] at hn
    simp only [Set.mem_union,Set.mem_setOf_eq]
    by_contra! h
    linarith [hn.trans (norm_add_le _ _)]
  · intro e he y F _
    simp [hasD,isoZ,not_le.mpr he]
    apply tendsto_const_nhds.congr
    intro i
    simp [dens]
  · intro c u hu e he y F hF
    have hh := hu (e/(‖c‖+1)) (by positivity) y F hF
    apply smallDensity hh hh
    intro n hn
    left
    change e ≤ ‖inner ℂ (T^[n.val] (c • u)) y‖ at hn
    rw [isoS,inner_smul_left,norm_mul,RCLike.norm_conj] at hn
    apply (div_le_iff₀ (by positivity : 0 < ‖c‖+1)).mpr
    nlinarith [norm_nonneg (inner ℂ (T^[n.val] u) y)]
  · intro x hx e he y F hF
    have hh := hx e he (ContinuousLinearMap.adjoint T.toContinuousLinearMap y) F hF
    apply smallDensity hh hh
    intro n hn
    left
    change e ≤ ‖inner ℂ (T^[n.val] (T x)) y‖ at hn
    rw [← Function.iterate_succ_apply,Function.iterate_succ_apply'] at hn
    simp only [Set.mem_setOf_eq,ContinuousLinearMap.adjoint_inner_right]
    exact hn

theorem prove_claim_30 : claim_30 := by
  classical
  intro J _ a hb
  choose M hM using (show ∀ i, ∃ C : ℝ, ∀ n, ‖a i n‖ ≤ C from hb)
  let Y := J × ℕ → ℂ
  let w : ℕ → Y := fun n p => a p.1 (plu (n+p.2-1))
  let V : J × ℕ → Set ℂ := fun p => Metric.closedBall 0 (M p.1)
  have cp := isCompact_univ_pi (X:=fun _ : J × ℕ => ℂ) (s:=V)
    (fun p => isCompact_closedBall _ _)
  let K := closure (Set.range w)
  have bound : Set.range w ⊆ Set.pi Set.univ V := by
    rintro _ ⟨n,rfl⟩ p _
    rw [show V p = Metric.closedBall _ _ from rfl,Metric.mem_closedBall,dist_zero_right]
    exact hM _ _
  have hk : IsCompact K := cp.of_isClosed_subset isClosed_closure
    (closure_minimal bound cp.isClosed)
  let S : Y → Y := fun y p => y (p.1,p.2+1)
  have hc : Continuous S := continuous_pi (fun _ => continuous_apply _)
  have orbit (n : ℕ) : S (w n) = w (n+1) := by
    funext p
    simp only [S,w]
    rw [show n+(p.2+1) = n+1+p.2 from by omega]
  have hs : Set.MapsTo S K K := by
    have h : Set.MapsTo S (Set.range w) (Set.range w) := by
      rintro _ ⟨n,rfl⟩
      exact ⟨n+1,(orbit n).symm⟩
    exact h.closure hc
  let T : K → K := fun x => ⟨S x.val,hs x.property⟩
  let v : ℕ → K := fun n => ⟨w n,subset_closure (Set.mem_range_self n)⟩
  have pow (n : ℕ) : T^[n] (v 0) = v n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      exact Subtype.ext (orbit n)
  have hd : DenseRange (fun n : ℕ => T^[n] (v 0)) := by
    simp_rw [pow]
    intro x
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
    exact x.property
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  letI : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  refine ⟨K,inferInstance,inferInstance,T,(fun j x => x.val (j,0)),v 0,
    (hc.comp continuous_subtype_val).subtype_mk _,fun j =>
      (continuous_apply (j,0)).comp continuous_subtype_val,hd,?_⟩
  intro n j
  rw [pow]
  change a j n = a j (plu (n.val + 0 - 1))
  congr 1
  apply Subtype.ext
  change n.val = n.val + 0 - 1 + 1
  exact (Nat.sub_add_cancel (show 1 ≤ n.val from n.property)).symm

theorem lethPortion (k : ℕ) :
    1/8 ≤ proportion leth (std (8*4^k-1)) := by
  classical
  let D := Finset.Ico (4*4^k) (5*4^k)
  have sub : D.image plu ⊆ (std (8*4^k-1)).filter (· ∈ leth) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l,h⟩ := Finset.mem_Ico.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr ?_),?_⟩
    · omega
    · refine ⟨plu k,?_⟩
      change 4^(k+1) ≤ i+1 ∧ 2*(i+1) ≤ 3*4^(k+1)
      rw [pow_succ]
      omega
  have size := Finset.card_le_card sub
  unfold D at size
  rw [intervalCard,show 5*4^k-4*4^k=4^k by omega] at size
  have den : (std (8*4^k-1)).card = 8*4^k := by
    have pos : 0 < 4^k := by positivity
    unfold std seg
    rw [Finset.card_image_of_injective _ (by
      intro i j h
      exact Nat.succ.inj (congrArg PNat.val h)),Finset.card_range]
    omega
  unfold proportion
  rw [den]
  push_cast
  rw [le_div_iff₀ (by positivity)]
  have hl : (4:ℝ)^k ≤ ((std (8*4^k-1)).filter (· ∈ leth)).card := by exact_mod_cast size
  linarith
theorem prove_claim_74 : claim_74 := by
  constructor
  · have h : ∃ᶠ n in atTop, 1/8 ≤ proportion leth (std n) := by
      apply frequently_atTop.2
      intro b
      have := Nat.lt_pow_self (n:=b) (by decide : 1 < 4)
      exact ⟨8*4^b-1,by omega,lethPortion b⟩
    exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/8)
      (le_limsup_of_frequently_le h (fractionUpper std leth))
  · rintro ⟨t,B,hB,h⟩
    obtain ⟨b,hb⟩ := hB.nonempty
    obtain ⟨c,hc,hl⟩ := farEntry (e:=PNat.val) (fun _ _ e => Subtype.ext e) (3*b.val+t.val) hB
    obtain ⟨k,hk,k'⟩ := h b hb c hc
    obtain ⟨j,hj,j'⟩ := h c hc c hc
    simp only [PNat.add_coe] at hk k' hj j'
    by_cases hle : j.val ≤ k.val
    · have := Nat.pow_le_pow_right (by decide : 0 < 4) hle
      omega
    · have he := Nat.pow_le_pow_right (by decide : 0 < 4)
        (show k.val + 1 ≤ j.val by omega)
      rw [pow_succ] at he
      omega

theorem pluV (n : ℕ) : (plu n).val = n+1 := rfl
def peak (k : ℕ) : N := ⟨2^(k+1), by positivity⟩
theorem gapWide (k : ℕ) : 2*(k+1) ≤ 2^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega
theorem memSp (k : ℕ) (x : N) :
    x ∈ sparseIntervals k ↔ 2^(k+1) ≤ x.val ∧ x.val < 2^(k+1)+(k+1) := by
  have := gapWide k
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    replace hj := Finset.mem_range.mp hj
    simp only [pluV]
    omega
  · rintro ⟨h1,h2⟩
    exact Finset.mem_image.mpr ⟨x.val - 2^(k+1), Finset.mem_range.mpr (by omega),
      Subtype.ext (by change 2^(k+1)-1+(x.val-2^(k+1))+1 = x.val; omega)⟩
theorem folSp : fol sparseIntervals := by
  let a := fun k : ℕ => 2^(k+1)-1
  let b := fun k : ℕ => a k+(k+1)
  have e : sparseIntervals = fun k => (Finset.Ico (a k) (b k)).image plu := by
    funext k
    ext x
    rw [memSp,Finset.mem_image]
    have := gapWide k
    constructor
    · rintro ⟨lo,hi⟩
      exact ⟨x.val-1,Finset.mem_Ico.mpr (by unfold b a; omega),
        Subtype.ext (Nat.sub_add_cancel x.2)⟩
    · rintro ⟨n,hn,rfl⟩
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hn
      simp only [b,a,pluV] at *
      omega
  rw [e]
  apply prove_claim_51 a b (by intro j; unfold b; omega)
  simp only [b,Nat.add_sub_cancel_left]
  exact tendsto_add_atTop_nat 1
theorem spCard (k : ℕ) : (sparseIntervals k).card = k+1 := by
  unfold sparseIntervals
  rw [Finset.card_image_of_injective,Finset.card_range]
  intro i j h
  exact Nat.add_left_cancel (Nat.succ.inj (congrArg PNat.val h))
theorem spPeak (k : ℕ) : peak k ∈ sparseIntervals k :=
  (memSp _ _).mpr ⟨le_rfl,by change 2^(k+1) < _; omega⟩
theorem spValue (k : ℕ) : spikes (peak k) = (Real.sqrt (k+1) : ℂ) := by
  unfold spikes
  rw [tsum_eq_single k]
  · simp [peak]
  · intro j hj
    exact if_neg (fun h => hj (Nat.succ.inj ((pow_right_strictMono₀
      (show (1:ℕ) < 2 by decide)).injective h.symm)))
theorem spOff (k : ℕ) (x : N) (lo : 2^(k+1) < x.val)
    (hi : x.val < 2^(k+1)+2^(k+1)) : spikes x = 0 := by
  have h (j : ℕ) : x.val ≠ 2^(j+1) := by
    by_cases hl : j ≤ k
    · exact (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.succ_le_succ hl)) lo).ne'
    · have h' := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show k+1+1 ≤ j+1 by omega)
      rw [pow_succ 2 (k+1)] at h'
      omega
  simp [spikes,h]
theorem spNot (k : ℕ) (x : N) (hx : x ∈ sparseIntervals k) (h : x ≠ peak k) :
    spikes x = 0 := by
  have := gapWide k
  have ne : x.val ≠ 2^(k+1) := fun e => h (Subtype.ext e)
  rw [memSp] at hx
  exact spOff k x (by omega) (by omega)
theorem spEnergy (k : ℕ) : energy sparseIntervals spikes k = 1 := by
  unfold energy avgR
  rw [Finset.sum_eq_single_of_mem (peak k) (spPeak k),spValue,spCard,
      Complex.norm_real,Real.norm_eq_abs, sq_abs,Real.sq_sqrt (by positivity)]
  · push_cast
    exact div_self (by positivity)
  · intro j hj h
    simp [spNot k j hj h]
theorem spNorm : sn sparseIntervals spikes = 1 := by
  simp [sn,spEnergy]
theorem snZeroEv (F : W N) (f : CF N) (h : ∀ᶠ k in atTop, ∀ x ∈ F k, f x = 0) :
    sn F f = 0 := by
  have he : rootEnergy F f =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [h] with k hk
    have hs := Finset.sum_eq_zero (s:= F k) (f:=fun i => ‖f i‖^2)
      (fun i hi => by simp [hk i hi])
    simp [rootEnergy,energy,avgR,hs]
  exact (limsup_congr he).trans (by simp)

theorem spWide : Tendsto (fun k : ℕ => Real.sqrt (k+1)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (show Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop from
    tendsto_atTop_mono (f:=fun k : ℕ => (k:ℝ)) (fun k => by linarith) tendsto_natCast_atTop_atTop)
theorem prove_claim_31 : claim_31 := by
  have hn : inL sparseIntervals spikes := by unfold inL;rw [spNorm]; simp
  refine ⟨folSp,hn,fun j => ⟨?_,spEnergy j⟩,?_,?_⟩
  · rw [spEnergy,sq_abs,Real.sq_sqrt (by positivity),one_div,inv_mul_cancel₀ (by positivity)]
  · intro h
    obtain ⟨v,⟨M,hM⟩,hv⟩ := h (1/2) (by norm_num)
    apply hv.not_ge
    have hle : (fun _ : ℕ => ENNReal.ofReal (1/2)) ≤ᶠ[atTop]
        rootEnergy sparseIntervals (spikes-v) := by
      filter_upwards [spWide.eventually (eventually_ge_atTop (2*M))] with k hk
      rw [rootAsCell,spCard,Nat.cast_add,Nat.cast_one]
      apply ENNReal.ofReal_le_ofReal
      apply (le_div_iff₀ (by positivity)).mpr
      have h0 : ‖(spikes-v) (peak k)‖ ≤ cellNorm sparseIntervals k (spikes-v) := by
        apply Real.le_sqrt_of_sq_le
        exact Finset.single_le_sum (f:=fun i => ‖(spikes-v) i‖^2)
          (fun _ _ => sq_nonneg _) (spPeak k)
      refine le_trans ?_ h0
      rw [Pi.sub_apply,spValue]
      have q := norm_sub_norm_le (Real.sqrt (k+1) : ℂ) (v (peak k))
      rw [Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at q
      change 2*M ≤ Real.sqrt (k+1) at hk
      linarith [hM (peak k)]
    have he := limsup_le_limsup hle
    rw [limsup_const] at he
    exact he
  · apply tendsto_const_nhds.congr
    intro t
    symm
    apply snZeroEv
    filter_upwards [spWide.eventually (eventually_gt_atTop (t:ℝ))] with k hk x hx
    by_cases e : x = peak k
    · subst x
      simp [spValue,not_le.mpr (show (t:ℝ) < Real.sqrt (k+1) from hk)]
    · simp [spNot k x hx e]

theorem spShift (m : N) :
    ∀ᶠ k in atTop, ∀ x ∈ sparseIntervals k, shift spikes m x = 0 := by
  filter_upwards [eventually_ge_atTop m.val] with k hk x hx
  rw [memSp] at hx
  have := gapWide k
  have hp : 0 < m.val := m.2
  exact spOff k (x+m) (by change _ < x.val+m.val; omega)
    (by change x.val+m.val < _; omega)
theorem spIn : inL sparseIntervals spikes := by
  unfold inL
  rw [spNorm]
  simp
theorem spCompact : cmp sparseIntervals spikes := by
  refine ⟨spIn,fun ε he => ⟨1,fun m => ⟨1,le_rfl,?_⟩⟩⟩
  have hh : sn sparseIntervals (shift spikes m - shift spikes 1) = 0 := by
    apply snZeroEv
    filter_upwards [spShift m,spShift 1] with k hm h1 x hx
    simp [hm x hx,h1 x hx]
  rw [hh]
  exact ENNReal.ofReal_pos.mpr he
theorem subSelf (F : W N) : subW F F := ⟨id,strictMono_id,rfl⟩
theorem zeroZ (F : W N) (z : CF N) (hz : ∀ n, z n = 0) (ε : ℝ) (he : 0 < ε) :
    upper F {n | ε < ‖z n‖} = 0 := by
  have e : {n | ε < ‖z n‖} = ∅ := by ext n; simp [hz,not_lt.mpr he.le]
  rw [e]
  simp [upper,upperD,proportion]
theorem spMix : wm sparseIntervals spikes := by
  refine ⟨spIn,?_⟩
  rintro h _ _ ⟨r,hr,rfl⟩ z hz
  apply zeroZ
  intro n
  apply tendsto_nhds_unique (hz n)
  apply tendsto_const_nhds.congr'
  filter_upwards [hr.tendsto_atTop.eventually (spShift n)] with i hi
  have he := Finset.sum_eq_zero (s:=sparseIntervals (r i))
    (f:=fun x => shift spikes n x * star (h x)) (fun x hx => by simp [hi x hx])
  simp only [avr,Function.comp_apply,he,zero_div]
theorem refute_claim_23 : ¬ claim_23 := by
  intro h
  have E := h _ folSp _ _ spCompact spMix
  have one : ip sparseIntervals spikes spikes 1 := by
    apply tendsto_const_nhds.congr
    intro k
    unfold avr
    rw [Finset.sum_eq_single_of_mem (peak k) (spPeak k),spValue,spCard]
    · simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (show 0 ≤ (k:ℝ)+1 by positivity), Complex.ofReal_add, Complex.ofReal_natCast,
        Complex.ofReal_one,Nat.cast_add,Nat.cast_one]
      symm
      apply div_self
      exact_mod_cast (show k+1 ≠ 0 by omega)
    · intro j hj h'
      simp [spNot k j hj h']
  exact zero_ne_one (tendsto_nhds_unique E one)

theorem zeroCmp (F : W N) : cmp F 0 := by
  refine ⟨by unfold inL;rw [snZero];simp,fun ε he => ⟨1,fun m => ⟨1,le_rfl,?_⟩⟩⟩
  change sn F (0-0) < _
  rw [sub_self,snZero]
  exact ENNReal.ofReal_pos.mpr he
theorem zeroReturn (B : Set N) (hb : bohr B true) : B.Nonempty := by
  obtain ⟨K,hk,hd,hc,ht,a,V,ha,hV,rfl⟩ := hb
  obtain ⟨H,hH⟩ := prove_claim_35 K a ha
  have hone : (1:K) ∈ closure (Set.range a) := hH ▸ H.one_mem
  obtain ⟨y,hy,⟨n,rfl⟩⟩ := mem_closure_iff.mp hone V hV.1 (hV.2.2.1 rfl)
  exact ⟨n,hy⟩
theorem refute_claim_37 : ¬ claim_37 := by
  intro h
  obtain ⟨B,hb,hh⟩ := h _ folSp _ spCompact 1 zero_lt_one
  obtain ⟨n,hn⟩ := zeroReturn B hb
  have he : rootEnergy sparseIntervals (shift spikes n-spikes) =ᶠ[atTop]
      rootEnergy sparseIntervals spikes := by
    filter_upwards [spShift n] with i hi
    unfold rootEnergy energy avgR
    congr 3
    exact Finset.sum_congr rfl fun x hx => by simp [hi x hx]
  have eq : sn sparseIntervals (shift spikes n-spikes) = sn sparseIntervals spikes :=
    limsup_congr he
  have hu := hh n hn
  rw [eq,spNorm,ENNReal.ofReal_one] at hu
  exact lt_irrefl _ hu

theorem closedEssential (F : W X) : IsClosed {p : U X | ess F p} := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro p hp
  change ¬ ∀ A ∈ p, 0 < upper F A at hp
  push Not at hp
  obtain ⟨A,hA,h⟩ := hp
  exact ⟨coneU A,fun q hq hq' => (not_lt_of_ge h) (hq' A hq),ultrafilter_isOpen_basic A,hA⟩
theorem measEssential (F : W X) : measured F {p | ess F p} true := by
  letI : MeasurableSpace (U X) := borel (U X)
  haveI : BorelSpace (U X) := ⟨rfl⟩
  refine ⟨fun _ => (closedEssential F).measurableSet,?_⟩
  rintro μ hm reg ⟨p,hp,h⟩
  have hs : μ.support ⊆ {p | ess F p} := by
    intro q hq A ha
    have hc : IsClopen (coneU A) :=
      ⟨ultrafilter_isClosed_basic A,ultrafilter_isOpen_basic A⟩
    have hμ := (Measure.mem_support_iff_forall q).mp hq _ (hc.isOpen.mem_nhds ha)
    have ht := h _ (hc.continuous_indicator (continuous_const (y:=(1:ℝ))))
    have hi : (∫ y, (coneU A).indicator (fun _ => (1:ℝ)) y ∂μ) = (μ (coneU A)).toReal := by
      refine (integral_indicator (μ := μ) (f := fun _ => (1:ℝ)) hc.isOpen.measurableSet).trans ?_
      rw [setIntegral_const]
      simp [Measure.real]
    rw [hi] at ht
    have he : avgR F (fun x => (coneU A).indicator (fun _ => (1:ℝ)) (pure x)) =
        (fun n => proportion A (F n)) := by
      funext n
      simp [avgR,proportion,Set.indicator,coneU, ← Finset.sum_filter]
    rw [he] at ht
    have hl : MapClusterPt ((μ (coneU A)).toReal) atTop (fun n => proportion A (F n)) :=
      mapClusterPt_iff_ultrafilter.mpr ⟨p,by rw [← Nat.cofinite_eq_atTop];exact hp,ht⟩
    exact (ENNReal.toReal_pos hμ.ne' (measure_ne_top _ _)).trans_le
      (hl.le_limsup (fractionUpper F A))
  have ae : {q | ess F q} ∈ MeasureTheory.ae μ :=
    mem_of_superset (Measure.support_mem_ae_of_innerRegularWRT_isCompact_isOpen
      reg.innerRegular) hs
  have ha : {q | ess F q} =ᵐ[μ] Set.univ := by
    filter_upwards [ae] with x hx
    exact ⟨fun _ => trivial,fun _ => hx⟩
  exact (measure_congr ha).trans (measure_univ)
theorem prove_claim_33 : claim_33 := fun F _ => measEssential F

def behind : W N := fun k =>
  (Finset.Ico (2^(k+3)-1-(k+3)) (2^(k+3)-1)).image plu
theorem gapTail (k : ℕ) : k+3 < 2^(k+2) := by
  have : 2*(k+2) ≤ 2^(k+2) := gapWide (k+1)
  omega
theorem tailCardNat (k : ℕ) : 2^(k+3)-1-(2^(k+3)-1-(k+3)) = k+3 := by
  have : 2*(k+3) ≤ 2^(k+3) := gapWide (k+2)
  omega
theorem tailCard (k : ℕ) : (behind k).card = k+3 := by
  unfold behind
  rw [intervalCard,tailCardNat]
theorem folTail : fol behind := by
  apply prove_claim_51 (fun k => 2^(k+3)-1-(k+3)) (fun k => 2^(k+3)-1)
  · intro k
    have : 2*(k+3) ≤ 2^(k+3) := gapWide (k+2)
    omega
  · simp only [tailCardNat]
    exact tendsto_add_atTop_nat 3
theorem tailMem (k : ℕ) (x : N) :
    x ∈ behind k ↔ 2^(k+3) ≤ x.val+(k+3) ∧ x.val < 2^(k+3) := by
  have : 2*(k+3) ≤ 2^(k+3) := gapWide (k+2)
  unfold behind
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [Finset.mem_Ico] at hj
    rw [pluV]
    omega
  · intro hx
    exact ⟨x.val-1,Finset.mem_Ico.mpr (by omega),Subtype.ext (Nat.sub_add_cancel x.2)⟩
theorem tailLow (k : ℕ) (x : N) (hx : x ∈ behind k) : 2^(k+2) < x.val := by
  rw [tailMem,pow_succ 2 (k+2)] at hx
  have := gapTail k
  omega
theorem tailOff (k : ℕ) (x : N) (hx : x ∈ behind k) : spikes x = 0 := by
  apply spOff (k+1) x (tailLow k x hx)
  change x.val < 2^(k+2)+2^(k+2)
  rw [tailMem,pow_succ 2 (k+2)] at hx
  omega
theorem tailHit (k : ℕ) (m : N) (hm : m.val ≤ k+3) :
    ∃ x ∈ behind k, x+m = peak (k+2) := by
  have : 2*(k+3) ≤ 2^(k+3) := gapWide (k+2)
  have hp : 0 < m.val := m.2
  refine ⟨⟨2^(k+3)-m.val,by omega⟩, (tailMem _ _).mpr ?_,Subtype.ext ?_⟩
  · change 2^(k+3) ≤ 2^(k+3)-m.val+(k+3) ∧ 2^(k+3)-m.val < 2^(k+3)
    omega
  · change 2^(k+3)-m.val+m.val = 2^(k+3)
    omega
theorem tailFar (k : ℕ) (m : N) (hm : m.val ≤ k+3) (x : N) (hx : x ∈ behind k)
    (hne : x+m ≠ peak (k+2)) : shift spikes m x = 0 := by
  have hl := tailLow k x hx
  have hu := ((tailMem k x).mp hx).2
  have hne' : x.val+m.val ≠ 2^(k+3) := fun he => hne (Subtype.ext he)
  rcases hne'.lt_or_gt with h|h
  · apply spOff (k+1) (x+m) (by change 2^(k+2) < x.val+m.val;omega)
    rw [pow_succ 2 (k+2)] at h
    change x.val+m.val < 2^(k+2)+2^(k+2)
    omega
  · apply spOff (k+2) (x+m) h
    have : 2*(k+3) ≤ 2^(k+3) := gapWide (k+2)
    change x.val+m.val < 2^(k+3)+2^(k+3)
    omega
theorem refute_claim_65 : ¬ claim_65 := by
  intro h
  have hn : sn behind spikes = 0 :=
    snZeroEv _ _ (Eventually.of_forall tailOff)
  have hh := (h behind folTail).2.2.1 spikes (by unfold inL;rw [hn];simp)
    (fun ε he => ⟨0,zeroCmp _,by rw [sub_zero,hn]; exact ENNReal.ofReal_pos.mpr he⟩)
  obtain ⟨K,hK⟩ := hh.2 1 zero_lt_one
  let m : N := K+1
  obtain ⟨n,hn',hnm⟩ := hK m
  have ne : n ≠ m := by
    change n ≠ K+1
    apply ne_of_lt
    change n.val < K.val+1
    exact Nat.lt_succ_of_le hn'
  have hl : (fun _ : ℕ => (1:ℝ≥0∞)) ≤ᶠ[atTop] rootEnergy behind (shift spikes m-shift spikes n) := by
    filter_upwards [eventually_ge_atTop m.val,eventually_ge_atTop n.val] with k hm hnn
    obtain ⟨x,hx,hxm⟩ := tailHit k m (by omega)
    have hxn := tailFar k n (by omega) x hx (by rw [← hxm];exact fun he => ne (add_left_cancel he))
    rw [rootAsCell,tailCard]
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (by positivity)).mpr
    rw [one_mul]
    apply Real.sqrt_le_sqrt
    refine le_trans ?_ (Finset.single_le_sum (f:=fun i => ‖(shift spikes m-shift spikes n) i‖^2)
      (fun i _ => sq_nonneg _) hx)
    rw [Pi.sub_apply,hxn,sub_zero,show shift spikes m x = spikes (peak (k+2)) from congrArg spikes hxm,
      spValue,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]
    push_cast
    linarith
  have he := limsup_le_limsup hl
  rw [limsup_const] at he
  rw [ENNReal.ofReal_one] at hnm
  exact hnm.not_ge he

def cubeIdx (k : ℕ) := (k+3)^3-3
theorem cubeLen (k : ℕ) : cubeIdx k + 3 = (k+3)^3 := by
  exact Nat.sub_add_cancel (by nlinarith [sq_nonneg k, Nat.zero_le (k^3)])
theorem cubeLe (k : ℕ) : k ≤ cubeIdx k := by
  have := cubeLen k
  nlinarith [sq_nonneg k,Nat.zero_le (k^3)]
theorem cubeMono : StrictMono cubeIdx := by
  intro i j hij
  have := Nat.pow_lt_pow_left (show i+3 < j+3 by omega) (by decide : 3 ≠ 0)
  rw [← cubeLen,← cubeLen] at this
  omega
def cw : W N := behind ∘ cubeIdx
theorem folSub (F B : W N) (hf : fol F) (hb : subW F B) : fol B := by
  obtain ⟨r,hr,rfl⟩ := hb
  exact ⟨fun k => hf.1 _,fun m => (hf.2 m).comp hr.tendsto_atTop⟩
theorem cwFol : fol cw := folSub _ _ folTail ⟨cubeIdx,cubeMono,rfl⟩
theorem cCard (k : ℕ) : (cw k).card = (k+3)^3 := (tailCard _).trans (cubeLen k)
def rowCube (k : ℕ) (x : N) := 2^(cubeIdx k+2) < x.val ∧ x.val ≤ 2^(cubeIdx k+3)
theorem cMem (k : ℕ) (x : N) (hx : x ∈ cw k) : rowCube k x :=
  ⟨tailLow _ _ hx,((tailMem _ _).mp hx).2.le⟩
theorem cEq (i j : ℕ) (x : N) (hi : rowCube i x) (hj : rowCube j x) : i = j := by
  have he (m n : ℕ) (hm : rowCube m x) (hn : rowCube n x) : n ≤ m := by
    by_contra! h
    have := cubeMono h
    exact hn.1.not_ge (hm.2.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
  exact le_antisymm (he j i hj hi) (he i j hi hj)
noncomputable def rowId (x : N) : ℕ :=
  if h : ∃ k, rowCube k x then h.choose else 0
theorem rowAt (k : ℕ) (x : N) (hx : rowCube k x) : rowId x = k := by
  have he : ∃ j, rowCube j x := ⟨k,hx⟩
  unfold rowId
  rw [dif_pos he]
  exact cEq _ _ x he.choose_spec hx
noncomputable def cfHigh (x : N) : ℂ :=
  if spikes x = 0 then 0 else ((rowId x:ℂ)+3)^2
noncomputable def cfTest (x : N) : ℂ :=
  let k := rowId x
  if 2^(cubeIdx k+3) ≤ x.val + (k+3) then (k:ℂ)+3 else 0
theorem cHighPeak (k : ℕ) : cfHigh (peak (cubeIdx k+2)) = ((k:ℂ)+3)^2 := by
  have hr : rowCube k (peak (cubeIdx k+2)) := by
    refine ⟨?_,le_rfl⟩
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (show cubeIdx k+2 < cubeIdx k+3 by omega)
  have hp : spikes (peak (cubeIdx k+2)) ≠ 0 := by
    rw [spValue,Complex.ofReal_ne_zero]
    positivity
  simp [cfHigh,hp,rowAt k _ hr]
theorem cHit (k : ℕ) (m : N) (hm : m.val ≤ k+3) :
    ∃ x ∈ cw k, shift cfHigh m x = ((k:ℂ)+3)^2 ∧ cfTest x = (k:ℂ)+3 ∧
      ∀ y ∈ cw k, y ≠ x → shift cfHigh m y = 0 := by
  have hmk := hm.trans (Nat.add_le_add_right (cubeLe k) 3)
  obtain ⟨x,hx,h⟩ := tailHit (cubeIdx k) m hmk
  refine ⟨x,hx,by rw [shift,h,cHighPeak],?_,?_⟩
  · have he : x.val+m.val = 2^(cubeIdx k+3) := congrArg PNat.val h
    have hl : 2^(cubeIdx k+3) ≤ x.val+(k+3) := by omega
    simp [cfTest,rowAt k _ (cMem _ _ hx),hl]
  · intro y hy hn
    have he := tailFar (cubeIdx k) m hmk y hy (by rw [← h]; exact fun e => hn (add_right_cancel e))
    change spikes (y+m) = 0 at he
    simp [shift,cfHigh,he]
theorem cTestIn : inL cw cfTest := by
  have he (k : ℕ) : energy cw cfTest k ≤ 1 := by
    let p := 2^(cubeIdx k+3)
    let D := (Finset.Ico (p-1-(k+3)) (p-1)).image plu
    let E := (cw k).filter fun x => p ≤ x.val+(k+3)
    have hn : E ⊆ D := by
      intro x hx
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hx
      change p ≤ x.val+(k+3) at h2
      have hx0 : 0 < x.val := x.2
      have h3 : x.val < p := ((tailMem _ _).mp h1).2
      exact Finset.mem_image.mpr ⟨x.val-1,Finset.mem_Ico.mpr (by omega),
        Subtype.ext (Nat.sub_add_cancel x.2)⟩
    have hle : E.card ≤ k+3 := by
      apply le_trans (Finset.card_le_card hn)
      unfold D
      rw [intervalCard]
      omega
    have he : (∑ x ∈ cw k, ‖cfTest x‖^2) = (E.card:ℝ)*((k:ℝ)+3)^2 := by
      rw [← nsmul_eq_mul,← Finset.sum_const]
      unfold E
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x hx
      simp only [cfTest,rowAt k _ (cMem k x hx),p]
      split
      · rw [← Complex.ofReal_natCast,show (3:ℂ) = Complex.ofReal 3 from by norm_num,
          ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      · simp
    unfold energy avgR
    rw [he,cCard]
    apply (div_le_one (by positivity)).mpr
    push_cast
    rw [show ((k:ℝ)+3)^3 = (k+3)*((k:ℝ)+3)^2 by ring]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (sq_nonneg _)
  have hs : sn cw cfTest ≤ 1 := by
    apply limsup_le_of_le isCobounded_le_of_bot
    apply Eventually.of_forall
    intro k
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt (he k)).trans (by simp))
  exact hs.trans_lt (by simp)
theorem cOne (m : N) : ip cw (shift cfHigh m) cfTest 1 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop m.val] with k hk
  obtain ⟨x,hx,hh,ht,ho⟩ := cHit k m (by omega)
  unfold avr
  rw [Finset.sum_eq_single_of_mem x hx,hh,ht,cCard]
  · simp only [Complex.star_def,map_add,map_natCast,map_ofNat,Nat.cast_pow,Nat.cast_add,
      Nat.cast_ofNat,← pow_succ]
    symm
    apply div_self
    exact_mod_cast (show (k+3)^3 ≠ 0 by positivity)
  · intro y hy hn
    rw [ho y hy hn,zero_mul]
theorem cZero (m : N) (h : CF N) (hb : bd h) : ip cw (shift cfHigh m) h 0 := by
  obtain ⟨M,hM⟩ := hb
  have ht : Tendsto (fun k : ℕ => M / ((k:ℝ)+3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (f:=fun k : ℕ => (k:ℝ))
      (fun k => by linarith) tendsto_natCast_atTop_atTop)
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_ge_atTop m.val] with k hk
  obtain ⟨x,hx,hh,_,ho⟩ := cHit k m (by omega)
  unfold avr
  rw [Finset.sum_eq_single_of_mem x hx,hh,cCard]
  · rw [norm_div,norm_mul,norm_pow,norm_star,Complex.norm_natCast,← Complex.ofReal_natCast,
        show (3:ℂ) = Complex.ofReal 3 from by norm_num,← Complex.ofReal_add,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    push_cast
    have hp : 0 < (k:ℝ)+3 := by positivity
    field_simp
    exact hM _
  · intro y hy hn
    rw [ho y hy hn,zero_mul]
theorem cWeak : wm cw cfHigh := by
  have he : sn cw cfHigh = 0 := by
    apply snZeroEv
    apply Eventually.of_forall
    intro k x hx
    simp [cfHigh,tailOff _ _ hx]
  refine ⟨by unfold inL;rw [he];simp,?_⟩
  rintro h hb _ ⟨r,hr,rfl⟩ z hz
  apply zeroZ
  exact fun n => tendsto_nhds_unique (hz n) ((cZero n h hb).comp hr.tendsto_atTop)
theorem refute_claim_22 : ¬ claim_22 := by
  intro h
  have hh := h _ cwFol _ cWeak _ (subSelf _) _ cTestIn (fun _ => 1) cOne
  have hu : Tendsto (avgR cw fun _ => ‖(1:ℂ)‖) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr
    intro k
    simp only [avgR,norm_one,Finset.sum_const,nsmul_eq_mul,mul_one,cCard]
    exact (div_self (by positivity)).symm
  exact one_ne_zero (tendsto_nhds_unique hu hh)

def deltas (A : Finset N) (z : N) : Finset ℤ :=
  A.image fun x => (x.val : ℤ) - z.val
def inflated (A S : Finset N) : Finset ℤ :=
  (A.image fun x => (x.val : ℤ)) ∪ S.biUnion (fun z =>
    deltas (A \ A.image (· + z)) z)
theorem oneDelta (A S : Finset N) (x z : N) (hx : x ∈ A) (hz : z ∈ S) :
    (x.val : ℤ) - z.val ∈ inflated A S := by
  by_cases h : x ∈ A.image (· + z)
  · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
      ⟨y,hy,by simp [PNat.add_coe]⟩))
  · exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
      ⟨z,hz,Finset.mem_image_of_mem (fun u : N => (u.val : ℤ) - z.val)
        (Finset.mem_sdiff.mpr ⟨hx,h⟩)⟩))
theorem eventualInflated (F : W N) (hf : fol F) (S : Finset N) :
    ∀ᶠ n in atTop, ((inflated (F n) S).card : ℝ) ≤ 2 * (F n).card := by
  have hh (z : N) : ∀ᶠ n in atTop,
      ((deltas (F n \ (F n).image (· + z)) z).card : ℝ) ≤ (F n).card / ((S.card:ℝ)+1) := by
    have ht := hf.2 z
    unfold stableShifts gapSet at ht
    have eq : (fun a b : N => Classical.propDecidable (a=b)) = instDecidableEqPNat :=
      Subsingleton.elim _ _
    rw [eq] at ht
    filter_upwards [ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(S.card+1:ℝ)))] with n hn
    have hp : (0:ℝ) < (F n).card := by exact_mod_cast (hf.1 n).card_pos
    have h := (div_lt_iff₀ hp).mp hn
    rw [one_div,inv_mul_eq_div] at h
    refine le_trans ?_ h.le
    norm_cast
    exact le_trans Finset.card_image_le (Finset.card_le_card Finset.subset_union_left)
  filter_upwards [(eventually_all_finite S.finite_toSet).mpr fun z _ => hh z] with n hn
  let T := fun z : N => deltas (F n \ (F n).image (· + z)) z
  have hd : ((S.biUnion T).card : ℝ) ≤ ∑ z ∈ S, ((T z).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have hs := hd.trans (Finset.sum_le_sum (fun z hz => hn z hz))
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc] at hs
  have hp : ((S.biUnion T).card : ℝ) ≤ (F n).card := by
    apply le_trans hs
    rw [div_le_iff₀ (by positivity : (0:ℝ)<S.card+1)]
    nlinarith
  apply le_trans (Nat.cast_le.mpr (Finset.card_union_le _ _))
  rw [Nat.cast_add,two_mul]
  exact add_le_add (Nat.cast_le.mpr Finset.card_image_le) hp
theorem prove_claim_69 : claim_69 := by
  intro F hf
  let S := fun k => (Finset.range (k+1)).biUnion F
  have hn (k : ℕ) : ∃ j, k < j ∧ ((inflated (F j) (S k)).card : ℝ) ≤ 2 * (F j).card :=
    ((eventually_gt_atTop k).and (eventualInflated F hf (S k))).exists
  choose nextI gt good using hn
  let r := fun k => nextI^[k] 0
  have rs (k : ℕ) : r (k+1) = nextI (r k) := Function.iterate_succ_apply' _ _ _
  have hr : StrictMono r := strictMono_nat_of_lt_succ (fun k => (gt _).trans_eq (rs k).symm)
  refine ⟨F ∘ r,⟨r,hr,rfl⟩,⟨fun n => hf.1 (r n),fun m =>
    (show Tendsto _ _ _ from hf.2 m).comp hr.tendsto_atTop⟩,2,by norm_num,?_⟩
  intro n
  simp only [Function.comp_apply,rs n]
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (good (r n))
  intro y hy
  obtain ⟨k,hk,h⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨⟨x,z⟩,hz,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hx,hz⟩ := Finset.mem_product.mp hz
  exact oneDelta _ _ x z hx (Finset.mem_biUnion.mpr ⟨r k,Finset.mem_range.mpr
    (Nat.lt_succ_of_le (hr.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))),hz⟩)

theorem phaseMul (θ : ℝ) (m n : N) : chi θ (m+n) = chi θ m * chi θ n := by
  unfold chi
  rw [← Complex.exp_add, show (m+n).val = m.val+n.val from rfl,Nat.cast_add]
  congr 1
  ring
theorem phaseUnit (θ : ℝ) (n : N) : ‖chi θ n‖ = 1 := by
  simp [chi,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
theorem phaseDiff (θ φ : ℝ) (n : N) :
    chi θ n * star (chi φ n) = chi (θ-φ) n := by
  unfold chi
  rw [Complex.star_def, ← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp only [map_mul, map_natCast,map_ofNat,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_sub]
  ring
theorem phaseNe (θ : ℝ) (h0 : -1 < θ) (h1 : θ < 1) (hne : θ ≠ 0) :
    chi θ 1 - 1 ≠ 0 := by
  intro he
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp he)
  have hi : (θ:ℂ) = (n:ℂ) := by
    apply mul_right_cancel₀ (show 2 * (Real.pi:ℂ) * Complex.I ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)
    rw [← hn,show (1 : N).val = 1 from rfl,Nat.cast_one]
    ring
  have hr : θ = (n:ℝ) := by exact_mod_cast hi
  rw [hr] at h0 h1 hne
  have lo : -1 < n := by exact_mod_cast h0
  have hu : n < 1 := by exact_mod_cast h1
  exact hne (by simp [show n = 0 by omega])
theorem phaseAvg (F : W N) (hf : fol F) (θ : ℝ) (h0 : -1 < θ)
    (h1 : θ < 1) (hne : θ ≠ 0) : Tendsto (avr F (chi θ)) atTop (𝓝 0) := by
  let z := chi θ 1 - 1
  have hz : z ≠ 0 := phaseNe θ h0 h1 hne
  have hh : Tendsto (fun i => avr F (chi θ) i * z) atTop (𝓝 0) := by
    have eq : (fun a b : N => Classical.propDecidable (a=b)) = instDecidableEqPNat :=
      Subsingleton.elim _ _
    have tt := hf.2 1
    unfold stableShifts at tt
    rw [eq] at tt
    apply squeeze_zero_norm' _ tt
    apply Eventually.of_forall
    intro i
    let D := (F i).image (· + (1:N))
    have he : (∑ x ∈ F i, chi θ x)*chi θ 1 = ∑ x ∈ D, chi θ x := by
      unfold D
      rw [Finset.sum_image (by intro x _ y _ e; exact add_right_cancel e), Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => (phaseMul _ _ _).symm
    have hb (E : Finset N) : ‖∑ x ∈ E, chi θ x‖ ≤ E.card :=
      (norm_sum_le _ _).trans (by simp [phaseUnit])
    have hd : Disjoint (F i \ D) (D \ F i) := by
      exact Finset.disjoint_left.mpr fun _ h h' =>
        (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp h').1
    change ‖avr F (chi θ) i * (chi θ 1 - 1)‖ ≤ gapSet (F i) D
    unfold avr gapSet
    rw [eq]
    rw [div_mul_eq_mul_div,mul_sub,he,mul_one,norm_div,Complex.norm_natCast,
        ← Finset.sum_sdiff_sub_sum_sdiff, Finset.card_union_of_disjoint hd,Nat.cast_add,add_comm]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hb _) (hb _)))
      (by positivity)
  have hd := hh.div_const z
  simpa [hz] using hd
theorem avrStar (F : W N) (g : CF N) (k : ℕ) :
    star (avr F g k) = avr F (fun n => star (g n)) k := by
  simp [avr,Complex.star_def, map_sum]
theorem ipFlip {F : W N} {f g : CF N} {z : ℂ} (h : ip F f g z) :
    ip F g f (star z) := by
  unfold ip at *
  apply h.star.congr
  intro k
  rw [avrStar]
  simp only [star_mul,star_star]
theorem ipSum {ι : Type} {F : W N} (S : Finset ι) (c : ι → ℂ)
    (v : ι → CF N) (g : CF N) (w : ι → ℂ) (h : ∀ j, ip F (v j) g (w j)) :
    ip F (fun n => ∑ j ∈ S, c j * v j n) g (∑ j ∈ S, c j * w j) := by
  apply (tendsto_finsetSum S (fun j _ =>
    (show Tendsto _ atTop _ from h j).const_mul (c j))).congr
  intro i
  simp only [avr,← mul_div_assoc,Finset.mul_sum,Finset.sum_mul,← Finset.sum_div,mul_assoc]
  rw [Finset.sum_comm]
theorem ipPhase (F : W N) (hf : fol F) (θ φ : ℝ)
    (ht : 0 ≤ θ ∧ θ < 1) (hp : 0 ≤ φ ∧ φ < 1) :
    ip F (chi θ) (chi φ) (if θ=φ then 1 else 0) := by
  unfold ip
  simp only [phaseDiff]
  split
  · next he =>
    subst φ
    apply tendsto_const_nhds.congr
    intro i
    have hp := Finset.card_pos.mpr (hf.1 i)
    simp [avr,chi,div_self (show ((F i).card:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne')]
  · next he =>
    exact phaseAvg F hf (θ-φ) (by linarith [ht.1,hp.2])
      (by linarith [ht.2,hp.1]) (sub_ne_zero.mpr he)
theorem ipWave {r t : ℕ} (F : W N) (hf : fol F) (c : Fin r → ℂ) (d : Fin t → ℂ)
    (θ : Fin r → ℝ) (φ : Fin t → ℝ) (ht : ∀ i, 0 ≤ θ i ∧ θ i < 1) (hp : ∀ i, 0 ≤ φ i ∧ φ i < 1) :
    ip F (fun n => ∑ i, c i * chi (θ i) n) (fun n => ∑ i, d i * chi (φ i) n)
      (∑ i, c i * star (∑ j, d j * (if φ j = θ i then 1 else 0))) := by
  apply ipSum _ _ (fun i => chi (θ i))
  intro i
  apply ipFlip
  apply ipSum _ _ (fun j => chi (φ j))
  exact fun j => ipPhase _ hf _ _ (hp j) (ht i)
theorem prove_claim_15 : claim_15 := by
  intro F hf
  refine ⟨fun θ h l => phaseAvg F hf θ (by linarith) l h.ne',?_⟩
  rintro f g ⟨r,c,θ,ht,e⟩ ⟨t,d,φ,hp,h⟩
  rw [funext e,funext h]
  exact ⟨_,ipWave F hf c d θ φ ht hp⟩

theorem energyEqSelf (F : W N) (f : CF N) (k : ℕ) :
    avr F (fun n => f n * star (f n)) k = Complex.ofReal (energy F f k) := by
  simp [avr,energy,avgR,Complex.star_def,Complex.mul_conj']
theorem tendSelf {F : W N} {f : CF N} {z : ℂ} (h : ip F f f z) :
    Tendsto (energy F f) atTop (𝓝 z.re) := by
  apply (Complex.continuous_re.continuousAt.tendsto.comp (show Tendsto _ _ _ from h)).congr
  intro k
  simp only [Function.comp_apply,energyEqSelf,Complex.ofReal_re]
theorem snSelf {F : W N} {f : CF N} {z : ℂ} (h : ip F f f z) :
    sn F f = ENNReal.ofReal (Real.sqrt z.re) :=
  (ENNReal.tendsto_ofReal ((tendSelf h).sqrt)).limsup_eq
theorem phaseLim (p : U N) (θ : ℝ) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ Tendsto (chi θ) p.toFilter (𝓝 w) := by
  obtain ⟨w,hw,hh⟩ := (isCompact_sphere (0:ℂ) 1).ultrafilter_le_nhds' (p.map (chi θ))
    (by change {n | chi θ n ∈ Metric.sphere (0:ℂ) 1} ∈ p
        exact Filter.Eventually.of_forall fun n => by simp [Metric.mem_sphere,phaseUnit])
  exact ⟨w,by simpa [Metric.mem_sphere] using hw,hh⟩
theorem prove_claim_40 : claim_40 := by
  rintro F hf f ⟨r,c,θ,ht,he⟩ p
  choose z hz hez using phaseLim p
  let d := fun i => c i * z (θ i)
  refine ⟨fun n => ∑ i, d i * chi (θ i) n,?_,⟨r,d,θ,ht,fun _ => rfl⟩,?_⟩
  · intro n
    apply (tendsto_finsetSum Finset.univ (fun i _ =>
      ((hez (θ i)).const_mul (c i)).mul_const (chi (θ i) n))).congr
    intro j
    rw [he]
    exact Finset.sum_congr rfl fun i _ => by rw [phaseMul];ring
  · rw [funext he,snSelf (ipWave F hf d d θ θ ht ht),snSelf (ipWave F hf c c θ θ ht ht)]
    congr 3
    apply Finset.sum_congr rfl
    intro i _
    simp only [Complex.star_def,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases q : θ j = θ i
    · have hh : z (θ i) * star (z (θ i)) = 1 := by
        rw [Complex.star_def,Complex.mul_conj',hz]; norm_num
      simp only [q,if_true,d,mul_one,map_mul]
      rw [Complex.star_def] at hh
      linear_combination c i * (starRingEnd ℂ) (c j) * hh
    · simp [q]
theorem phaseConj (θ : ℝ) (n : N) : star (chi θ n) = chi (1-θ) n := by
  have hh : chi 1 n = 1 := by
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨(n.val:ℤ),?_⟩
    push_cast
    ring
  rw [← phaseDiff,hh,one_mul]
theorem oppWave {F : W N} {h : CF N} (ha : anti F h) (θ : ℝ) (ht : 0 ≤ θ ∧ θ < 1) :
    ip F (chi θ) h 0 := by
  have he : ip F h (chi θ) 0 := by
    rcases ht.1.eq_or_lt with q|q
    · subst θ
      simpa [ip,chi] using ha.2 0 le_rfl zero_lt_one
    · simp only [ip,phaseConj]
      exact ha.2 (1-θ) (by linarith [ht.2]) (by linarith)
  simpa only [star_zero] using ipFlip he
theorem trigOpp {F : W N} {h v : CF N} (ha : anti F h) (hv : trig v) : ip F v h 0 := by
  obtain ⟨r,c,θ,ht,e⟩ := hv
  rw [funext e]
  simpa only [mul_zero,Finset.sum_const_zero] using
    ipSum Finset.univ c (fun i => chi (θ i)) h (fun _ => 0) (fun i => oppWave ha _ (ht i))
theorem prove_claim_62 : claim_62 := by
  intro F _ f hf h hh
  obtain ⟨C,hC,bc⟩ := rootBound hh.1
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε/2 / (C.toReal+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨v,hv,hfv⟩ := hf δ hd
  have hl := Metric.tendsto_nhds.mp (trigOpp hh hv) (ε/2) (by positivity)
  have hb : ∀ᶠ i in atTop, rootEnergy F (f-v) i < ENNReal.ofReal δ :=
    eventually_lt_of_limsup_lt hfv
  filter_upwards [hl,hb,bc] with i hi hi' hj
  let b (g : CF N) := avr F (fun n => g n * star (h n)) i
  have hle := (rowCS F (f-v) h i).trans (mul_le_mul' hi'.le hj.le)
  have h' : ‖b (f-v)‖ ≤ (ENNReal.ofReal δ*C).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC)).mp hle
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hd.le] at h'
  have hs : δ*(C.toReal+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  have hu : b f = b (f-v) + b v := by
    simp [b,avr,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,sub_div]
  rw [dist_zero_right] at hi ⊢
  change ‖b v‖ < ε/2 at hi
  change ‖b f‖ < ε
  rw [hu]
  exact (norm_add_le _ _).trans_lt (by linarith)

noncomputable def pairA (F : W N) (f g : CF N) :=
  avr F (fun n => f n * star (g n))
theorem pFlip (F : W N) (f g : CF N) (i : ℕ) :
    pairA F g f i = star (pairA F f g i) := by
  unfold pairA
  rw [avrStar]
  simp only [star_mul,star_star]
theorem pSub (F : W N) (f g u : CF N) (i : ℕ) :
    pairA F (f-g) u i = pairA F f u i - pairA F g u i := by
  simp [pairA,avr,sub_mul,Finset.sum_sub_distrib,sub_div]
theorem pScale (F : W N) (f g : CF N) (i : ℕ) (z : ℂ) :
    pairA F (z • f) g i = z * pairA F f g i := by
  simp [pairA,avr,← mul_div_assoc,Finset.mul_sum,mul_assoc]
theorem enerRe (F : W N) (f : CF N) (i : ℕ) :
    (pairA F f f i).re = energy F f i := by rw [pairA,energyEqSelf,Complex.ofReal_re]
theorem enerPos (F : W N) (f : CF N) (i : ℕ) : 0 ≤ energy F f i := by
  unfold energy avgR
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
theorem enerSub (F : W N) (f g : CF N) (i : ℕ) :
    energy F (f-g) i = energy F f i + energy F g i - 2*(pairA F g f i).re := by
  have hu (a b : CF N) : (pairA F b a i).re = (pairA F a b i).re := by
    rw [pFlip,Complex.star_def,Complex.conj_re]
  rw [← enerRe,pSub,Complex.sub_re,hu _ f,hu _ g,pSub,pSub,Complex.sub_re,Complex.sub_re,
    enerRe,enerRe,hu f g]
  ring
theorem enerPlus (F : W N) (f g : CF N) (i : ℕ) :
    energy F (f+g) i = energy F f i + energy F g i + 2*(pairA F g f i).re := by
  have h := enerSub F f ((-1:ℂ) • g) i
  rw [pScale,neg_one_smul,sub_neg_eq_add] at h
  have he : energy F (-g) i = energy F g i := by simp [energy]
  rw [h,he,neg_one_mul,Complex.neg_re]
  ring
theorem topEner {F : W N} {f : CF N} (hf : inL F f) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
      Tendsto (energy F f ∘ r) atTop (𝓝 ((sn F f).toReal^2)) := by
  obtain ⟨r,hr,h⟩ := exists_seq_tendsto_limsup (u:=rootEnergy F f) (f:=atTop)
  refine ⟨r,h,?_⟩
  have ht : Tendsto (rootEnergy F f ∘ r) atTop (𝓝 (sn F f)) := hr
  apply ((ENNReal.tendsto_toReal (show sn F f ≠ ⊤ from hf.ne)).comp ht |>.pow 2).congr
  intro i
  simp [rootEnergy,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),Real.sq_sqrt (enerPos _ _ _)]
theorem boundEner {F : W N} {f : CF N} {L : ℝ} {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (hl : Tendsto (energy F f ∘ r) atTop (𝓝 L)) (hf : inL F f) :
    L ≤ (sn F f).toReal^2 := by
  have hh := ENNReal.tendsto_ofReal hl.sqrt
  have hc : ENNReal.ofReal (Real.sqrt L) ≤ sn F f :=
    hh.limsup_eq.symm.trans_le (hr.limsup_comp_le_limsup (u:=rootEnergy F f))
  exact (Real.sqrt_le_iff.mp
    ((ENNReal.ofReal_le_iff_le_toReal (show sn F f ≠ ⊤ from hf.ne)).mp hc)).2

theorem prove_claim_19 : claim_19 := by
  intro P hP F hf f _ B hB u hu
  have hb := folSub F B hf hB
  have H := hP B hb
  have hdiff (v : CF N) (hv : v ∈ P B) : u-v ∈ P B := by
    have h := H.1.2.2.1 u hu.2.1.1 _ (H.1.2.2.2 (-1) v hv)
    rw [neg_one_smul,← sub_eq_add_neg] at h
    exact h
  constructor
  · intro v hv h
    let w := u-v
    have hw := hdiff v hv
    have he : ip B w w 0 := by
      have hs : Tendsto (fun i => pairA B w (f-v) i - pairA B w (f-u) i) atTop (𝓝 (0-0)) :=
        (show Tendsto _ _ _ from h.2 _ hw).sub (hu.1.2 _ hw)
      rw [sub_zero] at hs
      apply hs.congr
      intro i
      have hEq : w = (f-v)-(f-u) := by unfold w;abel
      change _ = pairA B w w i
      rw [pFlip B (f-v),pFlip B (f-u),← star_sub,← pSub,← hEq,← pFlip]
    rw [snSelf he]
    simp
  · intro v hv h
    let w := u-v
    have hw := hdiff v hv
    obtain ⟨z,hz⟩ := H.2.2.2.1 _ hw _ hw
    obtain ⟨r,hr,ht⟩ := topEner hu.1.1
    have ho : Tendsto (fun i => (pairA B w (f-u) i).re) atTop (𝓝 0) := by
      exact Complex.continuous_re.continuousAt.tendsto.comp (hu.1.2 _ hw)
    have hlim : Tendsto (energy B (f-v) ∘ r) atTop
        (𝓝 ((sn B (f-u)).toReal^2 + z.re + 2*0)) := by
      apply ((ht.add ((tendSelf hz).comp hr)).add ((ho.comp hr).const_mul 2)).congr
      intro i
      have he : f-v = (f-u)+w := by unfold w;abel
      simp only [Function.comp_apply,he,enerPlus,w]
    have eq := le_antisymm (h.2 _ hu.2.1.1) (hu.2.1.2 _ hv)
    have hh := boundEner hr hlim (eq.trans_lt hu.1.1)
    rw [eq] at hh
    rw [snSelf hz,Real.sqrt_eq_zero_of_nonpos (by linarith : z.re ≤ 0),ENNReal.ofReal_zero]

theorem enerScale (F : W N) (v : CF N) (z : ℂ) (i : ℕ) :
    energy F (z • v) i = ‖z‖^2 * energy F v i := by
  simp [energy,avgR,norm_mul,mul_pow,← Finset.mul_sum,mul_div_assoc]
theorem enerUpper {F : W N} {v : CF N} (hv : inL F v) (e : ℝ) (he : 0 < e) :
    ∀ᶠ i in atTop, energy F v i < (sn F v).toReal^2 + e := by
  let C := (sn F v).toReal^2 + e
  have hc : sn F v < ENNReal.ofReal (Real.sqrt C) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal (show sn F v ≠ ⊤ from hv.ne)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by unfold C; positivity)).mpr
      (Real.lt_sqrt_of_sq_lt (by unfold C;linarith))
  filter_upwards [eventually_lt_of_limsup_lt hc] with i hi
  change ENNReal.ofReal (Real.sqrt (energy F v i)) < _ at hi
  have hh := (ENNReal.ofReal_lt_ofReal_iff (by unfold C; positivity)).mp hi
  exact lt_of_not_ge fun h => hh.not_ge (Real.sqrt_le_sqrt h)
theorem besStep {F : W N} {v u : CF N} {z : ℂ} (hu : sn F u = 1)
    (hv : ip F v u z) (e : ℝ) (he : 0 < e) :
    ∀ᶠ i in atTop, energy F (v-z • u) i + ‖z‖^2 ≤ energy F v i + e := by
  let A := ‖z‖^2
  let δ := e/2/(A+1)
  have hA : 0 ≤ A := sq_nonneg _
  have hd : 0 < δ := by unfold δ; positivity
  have hl := enerUpper (show inL F u by unfold inL;rw [hu];simp) δ hd
  rw [hu,ENNReal.toReal_one,one_pow] at hl
  have h2 : Tendsto (fun i => (pairA F (z • u) v i).re) atTop (𝓝 A) := by
    have hc : Tendsto (fun i => pairA F (z • u) v i) atTop (𝓝 (z*star z)) := by
      apply ((show Tendsto _ _ _ from ipFlip hv).const_mul z).congr
      intro i
      rw [pScale]
      rfl
    have ha : (z*star z).re = A := by rw [Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]
    rw [← ha]
    exact Complex.continuous_re.continuousAt.tendsto.comp hc
  have eq : δ*(A+1) = e/2 := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hl,h2.eventually (lt_mem_nhds (show A-e/4 < A by linarith))] with i hi hi'
  rw [enerSub,enerScale]
  change A-e/4 < (pairA F (z • u) v i).re at hi'
  change energy F v i + A * energy F u i - 2 * _ + A ≤ _
  linarith [mul_le_mul_of_nonneg_left hi.le hA]
theorem prove_claim_13 : claim_13 := by
  intro F hf u hu ho v hv z hz
  have hh (S : Finset ℕ) (g : CF N) (hg : ∀ j ∈ S, ip F g (u j) (z j))
      (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in atTop, ∑ j ∈ S, ‖z j‖^2 ≤ energy F g i + ε := by
    induction S using Finset.induction_on generalizing g ε with
    | empty =>
      simp only [Finset.sum_empty]
      exact Eventually.of_forall fun i => add_nonneg (enerPos _ _ _) he.le
    | @insert a S ha ih =>
      have hn (j : ℕ) (hj : j ∈ S) : ip F (g - z a • u a) (u j) (z j) := by
        have hc := (show Tendsto _ _ _ from hg j (Finset.mem_insert_of_mem hj)).sub
          ((show Tendsto _ _ _ from ho a j (fun e => ha (e.symm ▸ hj))).const_mul (z a))
        rw [mul_zero,sub_zero] at hc
        apply hc.congr
        intro i
        change _ = pairA F (g - z a • u a) (u j) i
        rw [pSub,pScale]
        rfl
      have hw := besStep (hu a).2 (hg a (Finset.mem_insert_self _ _)) (ε/2) (by positivity)
      filter_upwards [hw,ih _ hn (ε/2) (by positivity)] with i hi hi'
      rw [Finset.sum_insert ha]
      linarith
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  have hle : ∑ j ∈ S, ‖z j‖^2 ≤ (sn F v).toReal^2 := by
    by_contra! hn
    let δ := (∑ j ∈ S, ‖z j‖^2) - (sn F v).toReal^2
    have hd : 0 < δ/2 := half_pos (sub_pos.mpr hn)
    obtain ⟨i,hi,h⟩ := ((hh S v (fun j _ => hz j) _ hd).and (enerUpper hv _ hd)).exists
    unfold δ at hi h
    linarith
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _)]
  exact (ENNReal.ofReal_le_ofReal hle).trans (by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hv.ne])

noncomputable def rms (F : W N) (i : ℕ) (f : CF N) :=
  cellNorm F i f / Real.sqrt (F i).card
theorem rmsAdd (F : W N) (i : ℕ) (f g : CF N) :
    rms F i (f+g) ≤ rms F i f + rms F i g := by
  unfold rms
  rw [← add_div]
  exact div_le_div_of_nonneg_right (cellAdd F f g i) (Real.sqrt_nonneg _)
theorem rmsMono (F : W N) (i : ℕ) (f g : CF N) (h : ∀ x ∈ F i, ‖f x‖ ≤ ‖g x‖) :
    rms F i f ≤ rms F i g := by
  unfold rms cellNorm
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun x hx => pow_le_pow_left₀ (norm_nonneg _) (h x hx) 2
theorem rmsZero (F : W N) (i : ℕ) : rms F i 0 = 0 := by simp [rms,cellNorm]
theorem vanishes (F : W N) (hf : fol F) (v : CF N) (S : Finset N)
    (hz : ∀ x, x ∉ S → v x = 0) : sn F v = 0 := by
  have ht : Tendsto (fun i => ((F i).card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (cardGrows F hf.1 (· + ·) (fun _ _ _ h => add_left_cancel h) hf.2)
  let M := ∑ x ∈ S, ‖v x‖^2
  have hb (i : ℕ) : energy F v i ≤ M / (F i).card := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ = ∑ x ∈ F i ∩ S, ‖v x‖^2 := by
        symm
        apply Finset.sum_subset (Finset.inter_subset_left)
        intro x hx h
        have nh : x ∉ S := fun hu => h (Finset.mem_inter.mpr ⟨hx,hu⟩)
        simp [hz _ nh]
      _ ≤ M := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun x _ _ => sq_nonneg _)
  have hu := squeeze_zero (enerPos F v) hb ((tendsto_const_nhds (x:=M)).div_atTop ht)
  simpa only [sn,Real.sqrt_zero,ENNReal.ofReal_zero] using
    (ENNReal.tendsto_ofReal hu.sqrt).limsup_eq
noncomputable def rate (j : ℕ) : ℝ := (1/2:ℝ)^j
theorem rateP (j : ℕ) : 0 < rate j := by unfold rate;positivity
theorem together (F : W N) (hf : fol F) (f : ℕ → CF N) (hc : seqC F f) :
    ∃ v, convL F f v ∧ (∀ a b : ℝ, a ≤ b → (∀ j, withinI (f j) a b) → withinI v a b) := by
  choose c hd0 using fun j => hc.2 _ (half_pos (rateP (j+1)))
  have hd (j m : ℕ) (hm : m ≥ c j) (n : ℕ) (hn : n ≥ c j) :
      sn F (f m - f n) < ENNReal.ofReal (rate (j+1)) :=
    (hd0 j m hm n hn).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (rateP _)).mpr (half_lt_self (rateP _)))
  let r := fun k => k + (Finset.range (k+1)).sup c
  have hr (j k : ℕ) (h : j ≤ k) : c j ≤ r k :=
    le_trans (Finset.le_sup (f:=c) (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
      (Nat.le_add_left _ _)
  have ht (j : ℕ) : ∃ L, ∀ i ≥ L, rms F i (f (r (j+1)) - f (r j)) < rate (j+1) := by
    apply eventually_atTop.1
    filter_upwards [eventually_lt_of_limsup_lt (hd j _ (hr _ _ (by omega : j ≤ j+1))
      _ (hr _ _ le_rfl))] with i hi
    change rootEnergy F _ i < _ at hi
    rw [rootAsCell] at hi
    exact (ENNReal.ofReal_lt_ofReal_iff (rateP _)).mp hi
  choose L hL using ht
  let S := fun j => (Finset.range (L j)).biUnion F
  let cond := fun (x : N) (j : ℕ) => x.val ≤ j ∨ x ∈ S j
  have he (x : N) : ∃ j, cond x j := ⟨x.val,Or.inl le_rfl⟩
  let m := fun x => Nat.find (he x)
  let p := fun (j : ℕ) (x : N) => f (r (min j (m x))) x
  let v := fun x => f (r (m x)) x
  have hstep (j i : ℕ) : rms F i (p (j+1)-p j) ≤ rate (j+1) := by
    by_cases h : i ≥ L j
    · refine (rmsMono F i _ _ ?_).trans (hL j i h).le
      intro x hx
      by_cases hu : j < m x
      · simp [p,min_eq_left hu.le,min_eq_left (Nat.succ_le_iff.mpr hu)]
      · have hn : m x ≤ j := le_of_not_gt hu
        simp [p,min_eq_right hn,min_eq_right (show m x ≤ j+1 by omega)]
    · refine (rmsMono F i _ 0 ?_).trans (by rw [rmsZero]; exact (rateP _).le)
      intro x hx
      have hn : m x ≤ j := Nat.find_min' (he x)
        (Or.inr (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by omega),hx⟩))
      simp [p,min_eq_right hn,min_eq_right (show m x ≤ j+1 by omega)]
  have hdist (j k : ℕ) (hk : j ≤ k) (i : ℕ) :
      rms F i (p k-p j) ≤ rate j - rate k := by
    induction k, hk using Nat.le_induction with
    | base => rw [sub_self,rmsZero,sub_self]
    | succ k _ ih =>
      rw [show p (k+1)-p j = p (k+1)-p k + (p k-p j) by abel]
      refine (rmsAdd _ _ _ _).trans ?_
      have hrate : rate (k+1) = rate k / 2 := by unfold rate;rw [pow_succ];ring
      linarith [hstep k i]
  have hv (j : ℕ) : sn F (v-p j) ≤ ENNReal.ofReal (rate j) := by
    refine limsup_le_of_le isCobounded_le_of_bot (Eventually.of_forall fun i => ?_)
    change rootEnergy F _ i ≤ _
    rw [rootAsCell]
    apply ENNReal.ofReal_le_ofReal
    let k := max j ((F i).sup m)
    refine (rmsMono F i (v-p j) (p k-p j) ?_).trans
      ((hdist j k (le_max_left _ _) i).trans (sub_le_self _ (rateP _).le))
    intro x hx
    have hm : m x ≤ k := le_trans (Finset.le_sup hx) (le_max_right _ _)
    simp only [p,v,min_eq_right hm,Pi.sub_apply,le_refl]
  have hp (j : ℕ) : sn F (p j - f (r j)) = 0 := by
    let D := (Finset.range j).image plu ∪ (Finset.range j).biUnion S
    apply vanishes F hf _ D
    intro x hx
    have hm : j ≤ m x := by
      by_contra! hh
      have h : cond x (m x) := Nat.find_spec (he x)
      apply hx
      apply Finset.mem_union.mpr
      rcases h with h|h
      · exact Or.inl (Finset.mem_image.mpr ⟨x.val-1,Finset.mem_range.mpr (by omega),
          Subtype.ext (Nat.sub_add_cancel x.2)⟩)
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨m x,Finset.mem_range.mpr hh,h⟩)
    simp [p,min_eq_left hm]
  have heq (j : ℕ) : sn F (v-f (r j)) ≤ ENNReal.ofReal (rate j) := by
    rw [show v-f (r j) = v-p j + (p j - f (r j)) by abel]
    exact (snAdd _ _ _).trans (by rw [hp,add_zero];exact hv _)
  refine ⟨v,⟨?_,?_⟩,?_⟩
  · have hd0 := snAdd F (v-f (r 0)) (f (r 0))
    rw [sub_add_cancel] at hd0
    exact hd0.trans_lt (ENNReal.add_lt_top.mpr
      ⟨(heq 0).trans_lt ENNReal.ofReal_lt_top,hc.1 _⟩)
  · have ht0 : Tendsto rate atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    apply tendsto_order.2
    constructor
    · exact fun b hb => (not_lt_of_ge bot_le hb).elim
    intro b hb
    have hz : Tendsto (fun j => ENNReal.ofReal (rate j) + ENNReal.ofReal (rate (j+1)))
        atTop (𝓝 0) := by
      simpa using (ENNReal.tendsto_ofReal ht0).add
        (ENNReal.tendsto_ofReal (ht0.comp (tendsto_add_atTop_nat 1)))
    obtain ⟨j,hj⟩ := (hz.eventually (gt_mem_nhds hb)).exists
    filter_upwards [eventually_ge_atTop (c j)] with i hi
    rw [show v-f i = v-f (r j) + (f (r j)-f i) by abel]
    exact (snAdd _ _ _).trans_lt ((add_le_add (heq j) (hd j _ (hr _ _ le_rfl) i hi).le).trans_lt hj)
  · exact fun a b _ ha => ⟨fun x => (ha (r (m x))).1 x,fun x => (ha (r (m x))).2 x⟩
theorem prove_claim_11 : claim_11 := by
  intro F hf f hc
  exact ⟨F,_,subSelf F,(together F hf f hc).choose_spec⟩
theorem prove_claim_12 : claim_12 := by
  intro F hf _ f hc
  obtain ⟨v,hv,_⟩ := together F hf f hc
  exact ⟨v,hv⟩

abbrev MG := Multiplicative ℤ
def gz (a : ℤ) : MG := Multiplicative.ofAdd a
def gseg (a b : ℤ) := (Finset.Ico a b).image gz
def gpeak (k : ℕ) : MG := gz ((2:ℤ)^(k+1))
def gwin (k : ℕ) : Finset MG := insert (gpeak k) (gseg (-2*(k:ℤ)-1) (-k))
theorem gsegMem (a b : ℤ) (x : MG) :
    x ∈ gseg a b ↔ a ≤ x.toAdd ∧ x.toAdd < b := by
  unfold gseg
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact Finset.mem_Ico.mp hi
  · intro h
    exact ⟨x.toAdd,Finset.mem_Ico.mpr h,rfl⟩
theorem gsegCard (a b : ℤ) : (gseg a b).card = (b-a).toNat := by
  unfold gseg
  rw [Finset.card_image_of_injective _ (show Function.Injective gz from Multiplicative.ofAdd.injective),Int.card_Ico]
theorem gneg (k : ℕ) : gpeak k ∉ gseg (-2*(k:ℤ)-1) (-k) := by
  rw [gsegMem]
  change ¬ (_ ∧ (2:ℤ)^(k+1) < -(k:ℤ))
  have : 0 < (2:ℤ)^(k+1) := by positivity
  omega
theorem gcard (k : ℕ) : (gwin k).card = k+2 := by
  rw [gwin,Finset.card_insert_of_notMem (gneg k),gsegCard]
  omega
theorem gbound (k : ℕ) (g : MG) :
    ((gwin k) \ (gwin k).image (· * g)).card ≤ 1+g.toAdd.natAbs+g.toAdd.natAbs := by
  let a := -2*(k:ℤ)-1
  let b := -(k:ℤ)
  let t : ℤ := g.toAdd.natAbs
  have hs : (gwin k) \ (gwin k).image (· * g) ⊆
      (insert (gpeak k) (gseg a (a+t))) ∪ (gseg (b-t) b) := by
    intro x hx
    obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_insert.mp hw with he|he
    · exact Finset.mem_union_left _ (Finset.mem_insert.mpr (.inl he))
    change x ∈ gseg a b at he
    rw [gsegMem] at he
    rw [Finset.mem_union,Finset.mem_insert,gsegMem,gsegMem]
    by_contra! h
    apply hn
    refine Finset.mem_image.mpr ⟨x*g⁻¹,Finset.mem_insert.mpr (.inr ?_),inv_mul_cancel_right _ _⟩
    rw [gsegMem]
    change a ≤ x.toAdd + -g.toAdd ∧ x.toAdd + -g.toAdd < b
    unfold t at h
    omega
  have hh := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  apply le_trans hh
  have hz := Finset.card_insert_le (gpeak k) (gseg a (a+t))
  rw [gsegCard] at hz ⊢
  unfold t at *
  omega
theorem gFol : folG gwin := by
  refine ⟨fun k => ⟨_,Finset.mem_insert_self _ _⟩,fun g => ?_⟩
  have hs : smallMove gwin (· * g) := by
    let C := 1+g.toAdd.natAbs+g.toAdd.natAbs
    have ht : Tendsto (fun i => ((gwin i).card:ℝ)) atTop atTop := by
      simp only [gcard]
      exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    unfold smallMove stableShifts gapSet
    have eq : (fun a b : MG => Classical.propDecidable (a=b)) =
        (inferInstance : DecidableEq MG) := Subsingleton.elim _ _
    rw [eq]
    apply squeeze_zero (fun _ => by positivity) _ ((tendsto_const_nhds (x:=((C+C:ℕ):ℝ))).div_atTop ht)
    intro k
    apply div_le_div_of_nonneg_right _ (by positivity)
    have he : ((gwin k).image (· * g)).card = (gwin k).card :=
      Finset.card_image_of_injective _ (fun _ _ h => mul_right_cancel h)
    exact_mod_cast (Finset.card_union_le _ _).trans
      (Nat.add_le_add (gbound k g) ((Finset.card_sdiff_comm he).trans_le (gbound k g)))
  exact ⟨hs,by simpa only [mul_comm g] using hs⟩
noncomputable def gspike (x : MG) : ℂ :=
  ∑' k : ℕ, if x = gpeak k then (Real.sqrt (k+2) : ℂ) else 0
theorem gpInj : Function.Injective gpeak := by
  intro i j h
  have he : (2:ℤ)^(i+1) = (2:ℤ)^(j+1) := congrArg Multiplicative.toAdd h
  exact Nat.succ.inj ((pow_right_strictMono₀ (show (1:ℤ) < 2 by decide)).injective he)
theorem gsPeak (k : ℕ) : gspike (gpeak k) = (Real.sqrt (k+2) : ℂ) := by
  unfold gspike
  rw [tsum_eq_single k]
  · simp
  · exact fun j hj => if_neg fun h => hj (gpInj h.symm)
theorem gsLow (x : MG) (hu : x.toAdd ≤ 0) : gspike x = 0 := by
  have he (j : ℕ) : x ≠ gpeak j := by
    rintro rfl
    exact (show (0:ℤ) < 2^(j+1) by positivity).not_ge hu
  simp [gspike,he]
theorem gsNorm : sn gwin gspike = 1 := by
  have he (k : ℕ) : energy gwin gspike k = 1 := by
    unfold energy avgR
    rw [Finset.sum_eq_single_of_mem (gpeak k) (show gpeak k ∈ gwin k from Finset.mem_insert_self _ _),gcard,
        gsPeak,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]
    · push_cast
      exact div_self (by positivity)
    · intro x hx hn
      have hm := (gsegMem _ _ _).mp ((Finset.mem_insert.mp hx).resolve_left hn)
      simp [gsLow x (by omega)]
  simp [sn,he]
theorem gsGone (g : MG) (hg : g ≠ 1) :
    ∀ᶠ k in atTop, ∀ x ∈ gwin k, gShift gspike g x = 0 := by
  filter_upwards [eventually_gt_atTop g.toAdd.natAbs] with k hk x hx
  rcases Finset.mem_insert.mp hx with rfl|h
  · have hgap : (k:ℤ) < 2^k := by exact_mod_cast Nat.lt_two_pow_self
    have hz : g.toAdd ≠ 0 := fun h => hg (congrArg gz h)
    have hn (j : ℕ) : gpeak k * g ≠ gpeak j := by
      intro he
      have e : (2:ℤ)^(k+1)+g.toAdd = (2:ℤ)^(j+1) := congrArg Multiplicative.toAdd he
      rcases lt_trichotomy j k with h|h|h
      · have hl := pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) (show j+1 ≤ k by omega)
        rw [pow_succ 2 k] at e
        omega
      · subst j; omega
      · have hl := pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) (show k+1+1 ≤ j+1 by omega)
        rw [pow_succ 2 (k+1),pow_succ 2 k] at hl
        rw [pow_succ 2 k] at e
        omega
    simp [gShift,gspike,hn]
  · rw [gsegMem] at h
    exact gsLow (x*g) (by change x.toAdd + g.toAdd ≤ 0; omega)
theorem gsCompare (g h : MG) (hg : g ≠ 1) (hh : h ≠ 1) :
    sn gwin (gShift gspike g-gShift gspike h) = 0 := by
  have he : rootEnergy gwin (gShift gspike g-gShift gspike h) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [gsGone g hg,gsGone h hh] with k hx hy
    have hs := Finset.sum_eq_zero (s:=gwin k)
      (f:=fun i => ‖(gShift gspike g-gShift gspike h) i‖^2)
      (fun i hi => by simp [hx i hi,hy i hi])
    simp only [rootEnergy,energy,avgR,hs,zero_div,Real.sqrt_zero,ENNReal.ofReal_zero]
  exact (limsup_congr he).trans (by simp)
theorem gsCompact : gCmp gwin gspike := by
  refine ⟨by unfold inL;rw [gsNorm];simp,?_⟩
  intro ε h
  refine ⟨{1,gz 1},fun g => ?_⟩
  by_cases hg : g = 1
  · refine ⟨1,by simp,?_⟩
    simp [hg,sn,energy,avgR,h]
  · refine ⟨gz 1,by simp,?_⟩
    rw [gsCompare _ _ hg (show gz 1 ≠ 1 by decide)]
    exact ENNReal.ofReal_pos.mpr h
theorem gsNonzero (B : Set MG) (hb : gBohr B true) : ∃ g ∈ B, g ≠ 1 := by
  obtain ⟨K,hk,hd,h2,hc,ht,a,V,ha,rfl⟩ := hb
  have ho := ha.1.mem_nhds (ha.2.2.1 rfl)
  have hh : ∃ n : ℕ, a (gz 1)^n ∈ V ∧ 0 < n := by
    have cl := mapClusterPt_one_atTop_pow (a (gz 1))
    obtain ⟨n,hn,hp⟩ := ((mapClusterPt_iff_frequently.mp cl V ho).and_eventually
      (eventually_gt_atTop 0)).exists
    exact ⟨n,hn,hp⟩
  obtain ⟨n,hn,hp⟩ := hh
  refine ⟨gz 1 ^ n,?_,?_⟩
  · change a (gz 1 ^ n) ∈ V
    rwa [map_pow]
  · intro e
    have eq : n • (1:ℤ) = 0 := congrArg Multiplicative.toAdd e
    simp [hp.ne'] at eq
theorem refute_claim_48 : ¬ claim_48 := by
  intro h
  letI : Countable MG := inferInstanceAs (Countable ℤ)
  obtain ⟨B,hB,hh⟩ := h MG gwin gFol _ gsCompact 1 zero_lt_one
  obtain ⟨g,hg,hn⟩ := gsNonzero B hB
  have he : rootEnergy gwin (gShift gspike g-gspike) =ᶠ[atTop] rootEnergy gwin gspike := by
    filter_upwards [gsGone g hn] with i hi
    unfold rootEnergy energy avgR
    congr 3
    exact Finset.sum_congr rfl fun x hx => by simp [hi x hx]
  have eq : sn gwin (gShift gspike g-gspike) = sn gwin gspike :=
    limsup_congr he
  have hu := hh g hg
  rw [eq,gsNorm,ENNReal.ofReal_one] at hu
  exact lt_irrefl _ hu

def claim_76 : Prop := ∀ F, fol F → ∃ f, inL F f ∧ f ≠ 0 ∧ sn F f = 0
def claim_77 : Prop := ∃ F, fol F ∧ ∃ f h, inL F f ∧ inL F h ∧ ¬ hasIP F f h
def claim_78 : Prop := ∃ F, fol F ∧ ∃ f, seqC F f ∧ ¬ ∃ v, convL F f v
theorem prove_claim_76 : claim_76 := by
  intro F hf
  have hz : sn F (ind {1}) = 0 := vanishes F hf _ {1} fun x hx => by
    simp only [Finset.mem_singleton] at hx
    simp [ind,hx]
  refine ⟨ind {1},by unfold inL;rw [hz];simp,?_,hz⟩
  intro he
  have hh := congrFun he (1:N)
  simp [ind] at hh
theorem refute_claim_78 : ¬ claim_78 := by
  rintro ⟨F,hf,f,hc,hn⟩
  obtain ⟨v,hv,_⟩ := together F hf f hc
  exact hn ⟨v,hv⟩
theorem sparseUnique (i j : ℕ) (x : N) (hi : x ∈ sparseIntervals i) (hj : x ∈ sparseIntervals j) :
    i=j := by
  have step (a b : ℕ) (ha : x ∈ sparseIntervals a) (hb : x ∈ sparseIntervals b) : b ≤ a := by
    by_contra! hn
    rw [memSp] at ha hb
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show a+1+1 ≤ b+1 by omega)
    rw [pow_succ 2 (a+1)] at he
    have := gapWide a
    omega
  exact le_antisymm (step j i hj hi) (step i j hi hj)
theorem prove_claim_77 : claim_77 := by
  let f := ind {x | ∃ j, x ∈ sparseIntervals (2*j)}
  have he (j : ℕ) (x : N) (hx : x ∈ sparseIntervals (2*j)) : f x = 1 := by
    exact if_pos (show ∃ i, x ∈ sparseIntervals (2*i) from ⟨j,hx⟩)
  have ho (j : ℕ) (x : N) (hx : x ∈ sparseIntervals (2*j+1)) : f x = 0 := by
    apply if_neg
    rintro ⟨m,hm⟩
    have := sparseUnique _ _ _ hx hm
    omega
  have ee (j : ℕ) : energy sparseIntervals f (2*j) = 1 := by
    unfold energy avgR
    rw [Finset.sum_congr rfl (g:=fun _ => (1:ℝ)) (fun x hx => by simp [he j x hx])]
    simp [spCard,div_self (show 2*(j:ℝ)+1 ≠ 0 by positivity)]
  have eo (j : ℕ) : energy sparseIntervals f (2*j+1) = 0 := by
    unfold energy avgR
    rw [Finset.sum_eq_zero (fun x hx => by simp [ho j x hx]),zero_div]
  have hle : sn sparseIntervals f ≤ 1 := by
    apply limsup_le_of_le isCobounded_le_of_bot
    apply Eventually.of_forall
    intro i
    by_cases h : i%2 = 0
    · rw [show i = 2*(i/2) by omega,ee];simp
    · rw [show i = 2*(i/2)+1 by omega,eo];simp
  have hf : inL sparseIntervals f := hle.trans_lt (by simp)
  refine ⟨_,folSp,f,f,hf,hf,?_⟩
  rintro ⟨z,h⟩
  have ht (a : ℕ) : Tendsto (fun j : ℕ => 2*j+a) atTop atTop :=
    (show StrictMono (fun j : ℕ => 2*j+a) by intro i j h; dsimp;omega).tendsto_atTop
  have e : Tendsto (energy sparseIntervals f ∘ fun j => 2*j+0) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun j => (ee j).symm
  have o : Tendsto (energy sparseIntervals f ∘ fun j => 2*j+1) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun j => (eo j).symm
  exact one_ne_zero ((tendsto_nhds_unique e ((tendSelf h).comp (ht 0))).trans
    (tendsto_nhds_unique ((tendSelf h).comp (ht 1)) o))

-- Theorem 5.13, page 50, as an open formula. No relation between the
-- parameters Φ and Ψ is added here. This is evidence for a skipped item.
def printed50 {Y : Type} [Group Y] [Countable Y] (Φ Ψ : W Y) : Prop :=
  folG Φ → folG Ψ →
  ∀ f : Y → ℝ, (∃ L : ℝ, ∀ x, |f x| ≤ L) →
    gAnti Ψ (fun x => (f x : ℂ)) →
  ∀ B : Set Y, B.Nonempty → gBohr B false →
  ∀ h : Y → ℝ, (∃ M : ℝ, ∀ x, |h x| ≤ M) →
    measured Ψ {p | ess Φ p ∧ B ∈ p ∧ ∃ u : Y → ℝ,
      (∀ x : Y, Tendsto (fun g => f (x*g)) p.toFilter (𝓝 (u x))) ∧
      0 ≤ limsup (avgR Ψ (fun x => h x * u x)) atTop} false false

theorem subseqEss50 {Y : Type} {Φ Ψ : W Y} (h : subW Φ Ψ) :
    {p | ess Ψ p} ⊆ {p | ess Φ p} := by
  obtain ⟨r, hr, rfl⟩ := h
  intro p hp A hA
  have lo : (map r atTop).IsBoundedUnder (· ≥ ·) (fun n => proportion A (Φ n)) :=
    ⟨0,eventually_map.mpr (Eventually.of_forall fun i => by change 0 ≤ proportion A (Φ i); unfold proportion; positivity)⟩
  exact (hp A hA).trans_le (hr.tendsto_atTop.limsup_comp_le_limsup
    lo.isCoboundedUnder_le (fractionUpper Φ A))

/- Evidence only. Two unrelated two-sided Følner sequences on ℤ. -/
def block50 (a : ℕ → ℤ) : W MG := fun k => gseg (a k) (a k + k + 1)
theorem card50 (a : ℕ → ℤ) (k : ℕ) : (block50 a k).card = k+1 := by
  rw [block50,gsegCard]
  omega
theorem bound50 (u : ℕ → ℤ) (k : ℕ) (g : MG) :
    ((block50 u k) \ (block50 u k).image (· * g)).card ≤ g.toAdd.natAbs+g.toAdd.natAbs := by
  let a := u k
  let b := u k + k + 1
  let t : ℤ := g.toAdd.natAbs
  have hs : (block50 u k) \ (block50 u k).image (· * g) ⊆
      gseg a (a+t) ∪ gseg (b-t) b := by
    intro x hx
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp hx
    change x ∈ gseg a b at he
    rw [gsegMem] at he
    rw [Finset.mem_union,gsegMem,gsegMem]
    by_contra! h
    apply hn
    refine Finset.mem_image.mpr ⟨x*g⁻¹,?_,inv_mul_cancel_right _ _⟩
    change x*g⁻¹ ∈ gseg a b
    rw [gsegMem]
    change a ≤ x.toAdd + -g.toAdd ∧ x.toAdd + -g.toAdd < b
    unfold t at h
    omega
  apply le_trans ((Finset.card_le_card hs).trans (Finset.card_union_le _ _))
  rw [gsegCard,gsegCard]
  unfold t
  omega
theorem fol50 (u : ℕ → ℤ) : folG (block50 u) := by
  refine ⟨fun k => Finset.card_pos.mp (by rw [card50]; omega),fun g => ?_⟩
  have hs : smallMove (block50 u) (· * g) := by
    let C := g.toAdd.natAbs+g.toAdd.natAbs
    have ht : Tendsto (fun i => ((block50 u i).card:ℝ)) atTop atTop := by
      simp only [card50]
      exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    unfold smallMove stableShifts gapSet
    have eq : (fun a b : MG => Classical.propDecidable (a=b)) =
        (inferInstance : DecidableEq MG) := Subsingleton.elim _ _
    rw [eq]
    apply squeeze_zero (fun _ => by positivity) _ ((tendsto_const_nhds (x:=((C+C:ℕ):ℝ))).div_atTop ht)
    intro k
    apply div_le_div_of_nonneg_right _ (by positivity)
    have he : ((block50 u k).image (· * g)).card = (block50 u k).card :=
      Finset.card_image_of_injective _ (fun _ _ h => mul_right_cancel h)
    exact_mod_cast (Finset.card_union_le _ _).trans
      (Nat.add_le_add (bound50 u k g) ((Finset.card_sdiff_comm he).trans_le (bound50 u k g)))
  exact ⟨hs,by simpa only [mul_comm g] using hs⟩

def east50 := block50 (fun _ => 0)
def west50 := block50 (fun k => -(k:ℤ)-1)
theorem zero50 {Y : Type} (Φ : W Y) (A : Set Y) (h : ∀ i, ∀ x ∈ Φ i, x ∉ A) :
    upper Φ A = 0 := by
  have he (i : ℕ) : proportion A (Φ i) = 0 := by
    unfold proportion
    rw [Finset.filter_eq_empty_iff.mpr (h i)]
    simp
  unfold upper upperD
  simp_rw [he]
  exact tendsto_const_nhds.limsup_eq
theorem separate50 :
    folG east50 ∧ folG west50 ∧ Disjoint {p | ess east50 p} {p | ess west50 p} := by
  refine ⟨fol50 _,fol50 _,Set.disjoint_left.mpr ?_⟩
  intro p he hw
  let A : Set MG := {x | 0 ≤ x.toAdd}
  by_cases h : A ∈ p
  · apply (ne_of_gt (hw A h))
    apply zero50
    intro i x hx
    rw [west50,block50,gsegMem] at hx
    change ¬ 0 ≤ x.toAdd
    omega
  · apply (ne_of_gt (he Aᶜ (Ultrafilter.compl_mem_iff_notMem.mpr h)))
    apply zero50
    intro i x hx
    rw [east50,block50,gsegMem] at hx
    exact fun hh => hh hx.1

/- In the preceding pair any event restricted to Ess(east50)
   has measure zero under each empirical cluster measure of west50. -/
theorem zeroEvent50 (S : Set (U MG)) (hS : S ⊆ {p | ess east50 p}) :
    letI := topU MG
    letI := borel (U MG)
    ∀ μ : Measure (U MG), IsProbabilityMeasure μ → Measure.Regular μ →
      (∃ p : U ℕ, free p ∧ ∀ f : U MG → ℝ, Continuous f →
        Tendsto (avgR west50 (fun x => f (pure x))) p.toFilter (𝓝 (∫ y, f y ∂μ))) →
      μ S = 0 := by
  letI : MeasurableSpace (U MG) := borel (U MG)
  haveI : BorelSpace (U MG) := ⟨rfl⟩
  intro μ hm reg hμ
  have h1 : μ {p | ess west50 p} = 1 := (measEssential west50).2 μ hm reg hμ
  have h0 : μ {p | ess west50 p}ᶜ = 0 := by
    exact (measure_compl (μ := μ) (closedEssential west50).measurableSet (measure_ne_top μ _)).trans (by rw [h1,measure_univ,tsub_self])
  apply measure_mono_null _ h0
  exact fun x hx hh => (Set.disjoint_left.mp separate50.2.2) (hS hx) hh

end Audit.A3307
