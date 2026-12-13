import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace Audit.A3039

open Classical
open Filter
open MeasureTheory
open scoped ENNReal

noncomputable def l2Norm {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  Real.sqrt (∑ r : Fin k, (x r) ^ 2)

def PolyGrowth {k : ℕ} (p : ℝ) (f : (Fin k → ℝ) → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : Fin k → ℝ, |f x| ≤ C * (1 + (l2Norm x) ^ p)

def TendstoW {k : ℕ} (x : (n : ℕ) → Fin k → Fin n → ℝ)
    (μ : Measure (Fin k → ℝ)) : Prop :=
  ∀ p : ℝ, 1 ≤ p → ∀ f : (Fin k → ℝ) → ℝ,
    Continuous f → PolyGrowth p f →
    Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) * ∑ i : Fin n, f (fun r => x n r i))
      atTop (nhds (∫ z, f z ∂μ))

def HasFiniteMoments {k : ℕ} (μ : Measure (Fin k → ℝ)) : Prop :=
  ∀ r : ℕ, Integrable (fun x : Fin k → ℝ => ‖x‖ ^ r) μ

noncomputable def symEdgeEval {V : Type*} {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (idx : V → Fin n) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => (W (idx u) (idx v) + W (idx v) (idx u)) / 2,
    fun u v => by ring⟩ e

noncomputable def valTree {V : Type*} [Fintype V] [DecidableEq V] {k n : ℕ}
    (G : SimpleGraph V) (q : V → MvPolynomial (Fin k) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin k → Fin n → ℝ) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ idx : V → Fin n,
    (∏ v : V, MvPolynomial.eval (fun r => x r (idx v)) (q v)) *
    (∏ e ∈ G.edgeFinset, symEdgeEval W idx e)

structure DiagTensorNetwork (k : ℕ) where
  numVertsMinusOne : ℕ
  graph : SimpleGraph (Fin (numVertsMinusOne + 1))
  isTree : graph.IsTree
  label : Fin (numVertsMinusOne + 1) → MvPolynomial (Fin k) ℝ

noncomputable def symAmpState {k n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (u₁ : Fin n → ℝ) (f : Fin k → Fin n → ℝ)
    (b : (s : ℕ) → Fin (s + 1) → ℝ)
    (uPoly : (s : ℕ) → MvPolynomial (Fin (s + 1) ⊕ Fin k) ℝ) :
    (s : ℕ) → (Fin (s + 1) → Fin n → ℝ) × (Fin (s + 1) → Fin n → ℝ)
  | 0 =>
    let u0 : Fin 1 → Fin n → ℝ := fun _ => u₁
    let z0 : Fin 1 → Fin n → ℝ := fun _ i =>
      (∑ j : Fin n, W i j * u₁ j) - b 0 0 * u₁ i
    (u0, z0)
  | s + 1 =>
    let prev := symAmpState W u₁ f b uPoly s
    let u_next : Fin n → ℝ := fun i =>
      MvPolynomial.eval (Sum.elim (fun r => prev.2 r i) (fun r => f r i)) (uPoly s)
    let u_all : Fin (s + 2) → Fin n → ℝ := Fin.snoc prev.1 u_next
    let z_next : Fin n → ℝ := fun i =>
      (∑ j : Fin n, W i j * u_next j) - ∑ r : Fin (s + 2), b (s + 1) r * u_all r i
    let z_all : Fin (s + 2) → Fin n → ℝ := Fin.snoc prev.2 z_next
    (u_all, z_all)

def PolyDenseL2 {m : ℕ} (μ : Measure (Fin m → ℝ)) : Prop :=
  Dense { f : Lp ℝ 2 μ | ∃ p : MvPolynomial (Fin m) ℝ, ∀ᵐ x ∂μ, f x = MvPolynomial.eval x p }

def PolyDenseL2Prod {m n : ℕ} (μX : Measure (Fin m → ℝ)) (μY : Measure (Fin n → ℝ)) : Prop :=
  Dense { f : Lp ℝ 2 (μX.prod μY) |
    ∃ p : MvPolynomial (Fin m ⊕ Fin n) ℝ,
      ∀ᵐ z ∂(μX.prod μY), f z = MvPolynomial.eval (Sum.elim z.1 z.2) p }


def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (k : ℕ) (x : Ω → (n : ℕ) → Fin k → Fin n → ℝ)
    (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (S : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ) (C : ℝ),
    HasFiniteMoments μ →
    (∀ᵐ ω ∂ℙ, TendstoW (x ω) μ) →
    (∀ n, (S n).IsSymm) →
    0 < C →
    (∀ n i j, 0 ≤ S n i j ∧ S n i j ≤ C) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin n, |((n : ℝ)⁻¹) * (∑ j : Fin n, S n i j) - 1| < ε) →
    (∀ q : MvPolynomial (Fin k) ℝ, ∀ᵐ ω ∂ℙ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin n,
        |((n : ℝ)⁻¹) * (∑ j : Fin n, MvPolynomial.eval (fun r => x ω n r j) q * S n i j) -
         (((n : ℝ)⁻¹) * (∑ j : Fin n, MvPolynomial.eval (fun r => x ω n r j) q)) *
         (((n : ℝ)⁻¹) * (∑ j : Fin n, S n i j))| < ε) →
    ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (_hTree : G.IsTree) (q : V → MvPolynomial (Fin k) ℝ),
      ∀ᵐ ω ∂ℙ,
        Tendsto (fun n : ℕ => valTree G q (((n : ℝ)⁻¹) • S n) (x ω n))
          atTop (nhds (∏ v : V, ∫ z, MvPolynomial.eval z (q v) ∂μ))

def claim_2 : Prop :=
  ∀ (k : ℕ) (x : (n : ℕ) → Fin k → Fin n → ℝ)
    (μ : Measure (Fin k → ℝ)),
    IsProbabilityMeasure μ →
    TendstoW x μ →
    ∀ (S : Type) [Fintype S] [DecidableEq S]
      (q : S → (Fin k → ℝ) → ℝ),
      (∀ s, Continuous (q s)) →
      (∀ s, ∃ p : ℝ, 1 ≤ p ∧ PolyGrowth p (q s)) →
      Tendsto (fun n : ℕ =>
        ((n : ℝ) ^ Fintype.card S)⁻¹ *
          ∑ idx ∈ Finset.univ.filter (fun idx : S → Fin n => Function.Injective idx),
            ∏ s : S, q s (fun r => x n r (idx s)))
        atTop (nhds (∏ s : S, ∫ z, q s z ∂μ)) ∧
      Tendsto (fun n : ℕ =>
        ((n : ℝ) ^ Fintype.card S)⁻¹ *
          ∑ idx : S → Fin n,
            ∏ s : S, q s (fun r => x n r (idx s)))
        atTop (nhds (∏ s : S, ∫ z, q s z ∂μ))

def claim_3 : Prop :=
  ∀ (t k : ℕ) (ht : 1 ≤ t),
    ∀ (b : (s : ℕ) → Fin (s + 1) → ℝ)
      (uPoly : (s : ℕ) → MvPolynomial (Fin (s + 1) ⊕ Fin k) ℝ)
      (p : MvPolynomial (Fin t ⊕ Fin t ⊕ Fin k) ℝ),
      ∃ F : Finset (DiagTensorNetwork (k + 1)),
        ∀ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ), W.IsSymm →
          ∀ (u₁ : Fin n → ℝ) (f : Fin k → Fin n → ℝ),
            let st := symAmpState W u₁ f b uPoly (t - 1)
            let hteq : t - 1 + 1 = t := Nat.sub_add_cancel ht
            ((n : ℝ)⁻¹) * ∑ i : Fin n,
              MvPolynomial.eval
                (Sum.elim (fun r : Fin t => st.1 (r.cast hteq.symm) i)
                  (Sum.elim (fun r : Fin t => st.2 (r.cast hteq.symm) i)
                    (fun r : Fin k => f r i))) p =
            ∑ T ∈ F, valTree T.graph T.label W (Fin.cons u₁ f)

def claim_4 : Prop :=
  ∀ (m n : ℕ) (μX : Measure (Fin m → ℝ)) (μY : Measure (Fin n → ℝ)),
    IsProbabilityMeasure μX →
    IsProbabilityMeasure μY →
    HasFiniteMoments μX →
    HasFiniteMoments μY →
    PolyDenseL2 μX →
    PolyDenseL2 μY →
    PolyDenseL2Prod μX μY


private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, l i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

private lemma tendsto_finset_prod' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun n => ∏ i ∈ s, f i n) atTop (nhds (∏ i ∈ s, l i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.prod_cons]
    exact (h a (Finset.mem_cons_self a s)).mul (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

private lemma finset_prod_le_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have h1 := hf a (Finset.mem_cons_self a s)
    have h2 := hfg a (Finset.mem_cons_self a s)
    have h3 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have h4 := ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)) (fun i hi => hfg i (Finset.mem_cons_of_mem hi))
    exact mul_le_mul h2 h4 h3 (le_trans h1 h2)

private lemma finset_sum_biUnion_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

private lemma list_map_toList_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ a ∈ s, f a := by
  change (s.toList.map f).sum = (s.val.map f).sum
  simp

private lemma eval_bind₁' {σ τ : Type*} (f : τ → ℝ) (g : σ → MvPolynomial τ ℝ)
    (φ : MvPolynomial σ ℝ) :
    MvPolynomial.eval f (MvPolynomial.bind₁ g φ) =
    MvPolynomial.eval (fun i => MvPolynomial.eval f (g i)) φ :=
  MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℝ) f g φ

private lemma list_map_flatten_sum {α β : Type*} (L : List α) (f : α → List β) (g : β → ℝ) :
    ((L.map f).flatten.map g).sum = (L.map (fun a => ((f a).map g).sum)).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, List.sum_cons, ih]

private lemma list_map_comp_sum {α β : Type*} (L : List α) (f : α → β) (g : β → ℝ) :
    ((L.map f).map g).sum = (L.map (fun a => g (f a))).sum := by
  rw [List.map_map]; rfl

private lemma prod_edgeFinset_eq_one_of_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : ∀ a b, ¬ G.Adj a b) (f : Sym2 V → ℝ) :
    ∏ e ∈ G.edgeFinset, f e = 1 :=
  Finset.prod_eq_one fun e he => by
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b => exact False.elim (hG a b he)

private lemma l2Norm_nonneg {k : ℕ} (x : Fin k → ℝ) : 0 ≤ l2Norm x :=
  Real.sqrt_nonneg _

private lemma abs_coord_le_l2Norm {k : ℕ} (x : Fin k → ℝ) (r : Fin k) :
    |x r| ≤ l2Norm x := by
  have hsq : (x r) ^ 2 ≤ ∑ j : Fin k, (x j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ r)
  have h1 := Real.sqrt_le_sqrt hsq
  simpa [l2Norm, Real.sqrt_sq_eq_abs] using h1

private lemma norm_le_l2Norm {k : ℕ} (x : Fin k → ℝ) : ‖x‖ ≤ l2Norm x := by
  rw [pi_norm_le_iff_of_nonneg (l2Norm_nonneg x)]
  intro r
  simpa [Real.norm_eq_abs] using abs_coord_le_l2Norm x r

private lemma l2Norm_le_sqrt_mul_norm {k : ℕ} (x : Fin k → ℝ) :
    l2Norm x ≤ Real.sqrt k * ‖x‖ := by
  have hsq : ∑ r : Fin k, (x r) ^ 2 ≤ (k : ℝ) * ‖x‖ ^ 2 := by
    calc ∑ r : Fin k, (x r) ^ 2
        ≤ ∑ _r : Fin k, ‖x‖ ^ 2 := by
          refine Finset.sum_le_sum fun r _ => ?_
          have h1 : |x r| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x r
          nlinarith [abs_nonneg (x r), norm_nonneg x, sq_abs (x r)]
      _ = (k : ℝ) * ‖x‖ ^ 2 := by simp
  calc l2Norm x = Real.sqrt (∑ r : Fin k, (x r) ^ 2) := rfl
    _ ≤ Real.sqrt ((k : ℝ) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt k * Real.sqrt (‖x‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg k) _
    _ = Real.sqrt k * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]

private lemma mvPolynomial_continuous {k : ℕ} (q : MvPolynomial (Fin k) ℝ) :
    Continuous (fun z : Fin k → ℝ => MvPolynomial.eval z q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using (continuous_const : Continuous (fun _ : Fin k → ℝ => a))
  | add p q hp hq =>
    have heq : (fun z : Fin k → ℝ => MvPolynomial.eval z (p + q)) =
        (fun z => MvPolynomial.eval z p + MvPolynomial.eval z q) := by
      ext z; simp
    rw [heq]; exact hp.add hq
  | mul_X p r hp =>
    have heq : (fun z : Fin k → ℝ => MvPolynomial.eval z (p * MvPolynomial.X r)) =
        (fun z => MvPolynomial.eval z p * z r) := by
      ext z; simp
    rw [heq]; exact hp.mul (continuous_apply r)

private lemma polyGrowth_of_nat_bound {k : ℕ} {f : (Fin k → ℝ) → ℝ} (d : ℕ)
    (C : ℝ) (hC : 0 < C) (hbd : ∀ z : Fin k → ℝ, |f z| ≤ C * (1 + (l2Norm z) ^ d)) :
    PolyGrowth (max 1 (d : ℝ)) f := by
  refine ⟨2 * C, by positivity, fun z => ?_⟩
  have hr : 0 ≤ l2Norm z := l2Norm_nonneg z
  have hpow : (l2Norm z) ^ d ≤ 1 + (l2Norm z) ^ (max 1 (d : ℝ)) := by
    by_cases h1 : l2Norm z ≤ 1
    · have hle : (l2Norm z) ^ d ≤ 1 := pow_le_one₀ hr h1
      have hnn : 0 ≤ (l2Norm z) ^ (max 1 (d : ℝ)) := Real.rpow_nonneg hr _
      linarith
    · push Not at h1
      have hle : (l2Norm z) ^ (d : ℝ) ≤ (l2Norm z) ^ (max 1 (d : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le h1.le (le_max_right 1 (d : ℝ))
      rw [Real.rpow_natCast] at hle
      linarith
  have h1 := hbd z
  have h2 : 1 + (l2Norm z) ^ d ≤ 2 * (1 + (l2Norm z) ^ (max 1 (d : ℝ))) := by
    linarith [Real.rpow_nonneg hr (max 1 (d : ℝ))]
  nlinarith

private lemma mvPolynomial_polyBound {k : ℕ} (q : MvPolynomial (Fin k) ℝ) :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ z : Fin k → ℝ, |MvPolynomial.eval z q| ≤ C * (1 + (l2Norm z) ^ d) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, |a| + 1, by positivity, fun z => ?_⟩
    simp only [MvPolynomial.eval_C, pow_zero]
    linarith [abs_nonneg a]
  | add p q hp hq =>
    rcases hp with ⟨d1, C1, hC1, hbd1⟩
    rcases hq with ⟨d2, C2, hC2, hbd2⟩
    refine ⟨max d1 d2, 2 * (C1 + C2), by positivity, fun z => ?_⟩
    have hr : 0 ≤ l2Norm z := l2Norm_nonneg z
    have hpow1 : (l2Norm z) ^ d1 ≤ 1 + (l2Norm z) ^ max d1 d2 := by
      by_cases h1 : l2Norm z ≤ 1
      · linarith [pow_le_one₀ (n := d1) hr h1, pow_nonneg hr (max d1 d2)]
      · push Not at h1
        linarith [pow_le_pow_right₀ h1.le (le_max_left d1 d2)]
    have hpow2 : (l2Norm z) ^ d2 ≤ 1 + (l2Norm z) ^ max d1 d2 := by
      by_cases h1 : l2Norm z ≤ 1
      · linarith [pow_le_one₀ (n := d2) hr h1, pow_nonneg hr (max d1 d2)]
      · push Not at h1
        linarith [pow_le_pow_right₀ h1.le (le_max_right d1 d2)]
    have htri : |MvPolynomial.eval z (p + q)| ≤ |MvPolynomial.eval z p| + |MvPolynomial.eval z q| := by
      rw [map_add]; exact abs_add_le _ _
    have h1 := hbd1 z
    have h2 := hbd2 z
    have h1' : |MvPolynomial.eval z p| ≤ 2 * C1 * (1 + (l2Norm z) ^ max d1 d2) := by
      nlinarith [pow_nonneg hr (max d1 d2)]
    have h2' : |MvPolynomial.eval z q| ≤ 2 * C2 * (1 + (l2Norm z) ^ max d1 d2) := by
      nlinarith [pow_nonneg hr (max d1 d2)]
    nlinarith
  | mul_X p r hp =>
    rcases hp with ⟨d, C, hC, hbd⟩
    refine ⟨d + 1, 2 * C, by positivity, fun z => ?_⟩
    have hr : 0 ≤ l2Norm z := l2Norm_nonneg z
    have hx : |z r| ≤ l2Norm z := abs_coord_le_l2Norm z r
    have hmul : |MvPolynomial.eval z (p * MvPolynomial.X r)| ≤ C * (1 + (l2Norm z) ^ d) * l2Norm z := by
      rw [map_mul, MvPolynomial.eval_X, abs_mul]
      exact mul_le_mul (hbd z) hx (abs_nonneg _) (by positivity)
    have hpow : (1 + (l2Norm z) ^ d) * l2Norm z ≤ 2 * (1 + (l2Norm z) ^ (d + 1)) := by
      by_cases h1 : l2Norm z ≤ 1
      · have hle : (l2Norm z) ^ d ≤ 1 := pow_le_one₀ hr h1
        have hnn : 0 ≤ (l2Norm z) ^ (d + 1) := pow_nonneg hr _
        nlinarith
      · push Not at h1
        have hle : l2Norm z ≤ (l2Norm z) ^ (d + 1) := by
          have : (l2Norm z) ^ 1 ≤ (l2Norm z) ^ (d + 1) := pow_le_pow_right₀ h1.le (by omega)
          simpa using this
        have hpow_eq : (l2Norm z) ^ d * l2Norm z = (l2Norm z) ^ (d + 1) := by ring
        nlinarith
    nlinarith

private lemma mvPolynomial_polyGrowth {k : ℕ} (q : MvPolynomial (Fin k) ℝ) :
    ∃ p : ℝ, 1 ≤ p ∧ PolyGrowth p (fun z => MvPolynomial.eval z q) := by
  rcases mvPolynomial_polyBound q with ⟨d, C, hC, hbd⟩
  exact ⟨max 1 (d : ℝ), le_max_left 1 _, polyGrowth_of_nat_bound d C hC hbd⟩

private lemma polyGrowth_abs {k : ℕ} {p : ℝ} {f : (Fin k → ℝ) → ℝ}
    (hf : PolyGrowth p f) : PolyGrowth p (fun z => |f z|) := by
  rcases hf with ⟨C, hC, hbd⟩
  exact ⟨C, hC, fun z => by simpa [abs_abs] using hbd z⟩

private lemma polyGrowth_mul {k : ℕ} {p1 p2 : ℝ} {f1 f2 : (Fin k → ℝ) → ℝ}
    (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2) (hf1 : PolyGrowth p1 f1) (hf2 : PolyGrowth p2 f2) :
    PolyGrowth (p1 + p2) (fun z => f1 z * f2 z) := by
  rcases hf1 with ⟨C1, hC1, hbd1⟩
  rcases hf2 with ⟨C2, hC2, hbd2⟩
  refine ⟨4 * C1 * C2, by positivity, fun z => ?_⟩
  have hr : 0 ≤ l2Norm z := l2Norm_nonneg z
  have hmul : |f1 z * f2 z| ≤ C1 * C2 * ((1 + (l2Norm z) ^ p1) * (1 + (l2Norm z) ^ p2)) := by
    rw [abs_mul]
    have h1 := hbd1 z
    have h2 := hbd2 z
    have hnn1 : 0 ≤ C1 * (1 + (l2Norm z) ^ p1) := by
      have := Real.rpow_nonneg hr p1; positivity
    have hprod := mul_le_mul h1 h2 (abs_nonneg _) hnn1
    linarith
  have hineq : (1 + (l2Norm z) ^ p1) * (1 + (l2Norm z) ^ p2) ≤ 4 * (1 + (l2Norm z) ^ (p1 + p2)) := by
    by_cases h1 : l2Norm z ≤ 1
    · have ha : (l2Norm z) ^ p1 ≤ 1 := Real.rpow_le_one hr h1 (by linarith)
      have hb : (l2Norm z) ^ p2 ≤ 1 := Real.rpow_le_one hr h1 (by linarith)
      have hc : 0 ≤ (l2Norm z) ^ (p1 + p2) := Real.rpow_nonneg hr _
      have ha0 : 0 ≤ (l2Norm z) ^ p1 := Real.rpow_nonneg hr _
      have hb0 : 0 ≤ (l2Norm z) ^ p2 := Real.rpow_nonneg hr _
      nlinarith
    · push Not at h1
      have ha : 1 ≤ (l2Norm z) ^ p1 := Real.one_le_rpow h1.le (by linarith)
      have hb : 1 ≤ (l2Norm z) ^ p2 := Real.one_le_rpow h1.le (by linarith)
      have hadd : (l2Norm z) ^ p1 * (l2Norm z) ^ p2 = (l2Norm z) ^ (p1 + p2) :=
        (Real.rpow_add (by linarith : 0 < l2Norm z) p1 p2).symm
      nlinarith
  have hC12 : 0 ≤ C1 * C2 := by positivity
  nlinarith

-- ============================================================
-- Proof of claim_1 (Lemma 3.2)
-- ============================================================

private lemma isTree_delete_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hTree : G.IsTree) {v₀ u₀ : V}
    (hdeg : G.degree v₀ = 1) (hadj : G.Adj v₀ u₀) :
    (G.induce {w : V | w ≠ v₀}).IsTree := by
  have hunique : ∀ w : V, G.Adj v₀ w → w = u₀ := by
    intro w hw
    have hcard : (G.neighborFinset v₀).card = 1 := hdeg
    rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
    have hu_mem : u₀ ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ u₀).mpr hadj
    have hw_mem : w ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ w).mpr hw
    rw [ha, Finset.mem_singleton] at hu_mem hw_mem
    rw [hw_mem, hu_mem]
  have hne_u : u₀ ≠ v₀ := hadj.ne.symm
  have hne_sub : Nonempty {w : V | w ≠ v₀} := ⟨⟨u₀, hne_u⟩⟩
  refine ⟨⟨?_⟩, ?_⟩
  · intro ⟨a, ha⟩ ⟨b, hb⟩
    rcases hTree.1 a b with ⟨p⟩
    let q := p.toPath
    have hpath_no_v0 : ∀ {x y : V} (w : G.Walk x y), w.IsPath → v₀ ≠ x → v₀ ≠ y → v₀ ∉ w.support := by
      intro x y w hw hx hy hmem
      have hv_deg2 : ∃ p1 p2 : V, p1 ≠ p2 ∧ G.Adj v₀ p1 ∧ G.Adj v₀ p2 := by
        induction w with
        | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
          exact absurd hmem hx
        | @cons x y z hxy rest ih =>
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
          rcases hmem with rfl | hmem'
          · exact absurd rfl hx
          · by_cases hyv : v₀ = y
            · subst hyv
              cases rest with
              | nil => exact absurd rfl hy
              | @cons _ w' _ hyw rest' =>
                refine ⟨x, w', ?_, hxy.symm, hyw⟩
                intro hxw
                subst hxw
                have hnd := hw.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support rest'))
            · exact ih hw.of_cons hyv hy hmem'
      rcases hv_deg2 with ⟨p1, p2, hpne, hp1, hp2⟩
      exact hpne ((hunique p1 hp1).trans (hunique p2 hp2).symm)
    have hq_not_mem : v₀ ∉ q.1.support := hpath_no_v0 q.1 q.2 ha.symm hb.symm
    have liftWalk : ∀ {x y : V} (hx : x ≠ v₀) (hy : y ≠ v₀) (w : G.Walk x y),
        v₀ ∉ w.support → (G.induce {w : V | w ≠ v₀}).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hx hy w hw
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy rest ih =>
        have hy' : y ≠ v₀ := by
          intro h; apply hw; rw [SimpleGraph.Walk.support_cons]; right; rw [← h]
          exact SimpleGraph.Walk.start_mem_support rest
        have hrest : v₀ ∉ rest.support := by
          intro h; apply hw; rw [SimpleGraph.Walk.support_cons]; right; exact h
        exact (SimpleGraph.Adj.reachable (G := G.induce {w : V | w ≠ v₀})
          (u := ⟨x, hx⟩) (v := ⟨y, hy'⟩) hxy).trans (ih hy' hy hrest)
    exact liftWalk ha hb q.1 hq_not_mem
  · intro ⟨a, ha⟩ c hc
    let f : (G.induce {w : V | w ≠ v₀}) →g G := SimpleGraph.Embedding.induce {w : V | w ≠ v₀} |>.toHom
    have hcyc : (c.map f).IsCycle := hc.map (SimpleGraph.Embedding.induce (G := G) {w : V | w ≠ v₀}).injective
    exact hTree.2 (c.map f) hcyc

private lemma card_edgeFinset_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v₀ u₀ : V} (hdeg : G.degree v₀ = 1) (hadj : G.Adj v₀ u₀) :
    G.edgeFinset = insert s(v₀, u₀) ((G.induce {w : V | w ≠ v₀}).edgeFinset.map
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩) ∧
    s(v₀, u₀) ∉ ((G.induce {w : V | w ≠ v₀}).edgeFinset.map
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩) := by
  have hunique : ∀ w : V, G.Adj v₀ w → w = u₀ := by
    intro w hw
    rcases Finset.card_eq_one.mp hdeg with ⟨a, ha⟩
    have hu_mem : u₀ ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ u₀).mpr hadj
    have hw_mem : w ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ w).mpr hw
    rw [ha, Finset.mem_singleton] at hu_mem hw_mem
    rw [hw_mem, hu_mem]
  constructor
  · ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hxy
        by_cases hx : x = v₀
        · subst hx; left; rw [hunique y hxy]
        · by_cases hy : y = v₀
          · subst hy; left; rw [hunique x hxy.symm, Sym2.eq_swap]
          · right
            refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩
            exact hxy
      · rintro (heq | ⟨e', he', heq⟩)
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadj
          · exact hadj.symm
        · induction e' using Sym2.ind with
          | _ a b =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he'
            · exact he'.symm
  · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, SimpleGraph.mem_edgeFinset,
      not_exists, not_and]
    intro e' _ heq
    induction e' using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact a.2 ha
      · exact b.2 hb

private lemma valTree_le_abs_bound {V : Type*} [Fintype V] [DecidableEq V] {k n : ℕ}
    (G : SimpleGraph V) (hTree : G.IsTree) (q : V → MvPolynomial (Fin k) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (C : ℝ) (_hC : 0 < C)
    (hS : ∀ i j, 0 ≤ S i j ∧ S i j ≤ C)
    (x : Fin k → Fin n → ℝ) (hn : 0 < n) :
    ((n : ℝ)⁻¹) * ∑ idx : V → Fin n,
      (∏ v : V, |MvPolynomial.eval (fun r => x r (idx v)) (q v)|) *
      (∏ e ∈ G.edgeFinset, |symEdgeEval (((n : ℝ)⁻¹) • S) idx e|) ≤
    C ^ (Fintype.card V - 1) *
      ∏ v : V, (((n : ℝ)⁻¹) * ∑ i : Fin n, |MvPolynomial.eval (fun r => x r i) (q v)|) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hedge_le : ∀ (idx : V → Fin n) (e : Sym2 V),
      |symEdgeEval (((n : ℝ)⁻¹) • S) idx e| ≤ C * (n : ℝ)⁻¹ := by
    intro idx e
    induction e using Sym2.ind with
    | _ a b =>
      dsimp only [symEdgeEval, Sym2.lift_mk]
      simp only [Matrix.smul_apply, smul_eq_mul]
      have h1 := hS (idx a) (idx b)
      have h2 := hS (idx b) (idx a)
      have hn_inv_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
      have hnn : 0 ≤ ((n : ℝ)⁻¹ * S (idx a) (idx b) + (n : ℝ)⁻¹ * S (idx b) (idx a)) / 2 := by nlinarith
      rw [abs_of_nonneg hnn]
      nlinarith
  have hcardE : G.edgeFinset.card = Fintype.card V - 1 := by
    have h := hTree.card_edgeFinset
    omega
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hTree.1.nonempty
  have hsum_le : ∑ idx : V → Fin n,
      (∏ v : V, |MvPolynomial.eval (fun r => x r (idx v)) (q v)|) *
      (∏ e ∈ G.edgeFinset, |symEdgeEval (((n : ℝ)⁻¹) • S) idx e|) ≤
      (C * (n : ℝ)⁻¹) ^ (Fintype.card V - 1) *
      ∑ idx : V → Fin n, ∏ v : V, |MvPolynomial.eval (fun r => x r (idx v)) (q v)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun idx _ => ?_
    have hprod_le : ∏ e ∈ G.edgeFinset, |symEdgeEval (((n : ℝ)⁻¹) • S) idx e| ≤
        (C * (n : ℝ)⁻¹) ^ (Fintype.card V - 1) := by
      calc ∏ e ∈ G.edgeFinset, |symEdgeEval (((n : ℝ)⁻¹) • S) idx e|
          ≤ ∏ _e ∈ G.edgeFinset, (C * (n : ℝ)⁻¹) :=
            finset_prod_le_of_nonneg G.edgeFinset (fun _ _ => abs_nonneg _) (fun e _ => hedge_le idx e)
        _ = (C * (n : ℝ)⁻¹) ^ G.edgeFinset.card := Finset.prod_const _
        _ = (C * (n : ℝ)⁻¹) ^ (Fintype.card V - 1) := by rw [hcardE]
    have hq_nn : 0 ≤ ∏ v : V, |MvPolynomial.eval (fun r => x r (idx v)) (q v)| :=
      Finset.prod_nonneg fun _ _ => abs_nonneg _
    nlinarith
  have hfactor : ∑ idx : V → Fin n, ∏ v : V, |MvPolynomial.eval (fun r => x r (idx v)) (q v)| =
      ∏ v : V, ∑ i : Fin n, |MvPolynomial.eval (fun r => x r i) (q v)| :=
    (Fintype.prod_sum (fun v i => |MvPolynomial.eval (fun r => x r i) (q v)|)).symm
  have hpow_eq : (n : ℝ)⁻¹ * ((C * (n : ℝ)⁻¹) ^ (Fintype.card V - 1) *
      ∏ v : V, ∑ i : Fin n, |MvPolynomial.eval (fun r => x r i) (q v)|) =
      C ^ (Fintype.card V - 1) *
      ∏ v : V, (((n : ℝ)⁻¹) * ∑ i : Fin n, |MvPolynomial.eval (fun r => x r i) (q v)|) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_pow]
    have hcard_eq : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel hV_pos
    have hinv : (n : ℝ)⁻¹ * ((n : ℝ)⁻¹) ^ (Fintype.card V - 1) = ((n : ℝ)⁻¹) ^ Fintype.card V := by
      rw [← pow_succ', hcard_eq]
    calc (n : ℝ)⁻¹ * (C ^ (Fintype.card V - 1) * ((n : ℝ)⁻¹) ^ (Fintype.card V - 1) *
          ∏ v : V, ∑ i : Fin n, |MvPolynomial.eval (fun r => x r i) (q v)|)
        = C ^ (Fintype.card V - 1) * (((n : ℝ)⁻¹ * ((n : ℝ)⁻¹) ^ (Fintype.card V - 1)) *
          ∏ v : V, ∑ i : Fin n, |MvPolynomial.eval (fun r => x r i) (q v)|) := by ring
      _ = C ^ (Fintype.card V - 1) * (((n : ℝ)⁻¹) ^ Fintype.card V *
          ∏ v : V, ∑ i : Fin n, |MvPolynomial.eval (fun r => x r i) (q v)|) := by rw [hinv]
  calc ((n : ℝ)⁻¹) * ∑ idx : V → Fin n,
        (∏ v : V, |MvPolynomial.eval (fun r => x r (idx v)) (q v)|) *
        (∏ e ∈ G.edgeFinset, |symEdgeEval (((n : ℝ)⁻¹) • S) idx e|)
      ≤ ((n : ℝ)⁻¹) * ((C * (n : ℝ)⁻¹) ^ (Fintype.card V - 1) *
        ∑ idx : V → Fin n, ∏ v : V, |MvPolynomial.eval (fun r => x r (idx v)) (q v)|) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = C ^ (Fintype.card V - 1) *
        ∏ v : V, (((n : ℝ)⁻¹) * ∑ i : Fin n, |MvPolynomial.eval (fun r => x r i) (q v)|) := by
        rw [hfactor, hpow_eq]

private lemma claim_1_det {k : ℕ} (x : (n : ℕ) → Fin k → Fin n → ℝ)
    (μ : Measure (Fin k → ℝ))
    (S : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ) (C : ℝ)
    (hW : TendstoW x μ)
    (hS_symm : ∀ n, (S n).IsSymm)
    (hC : 0 < C)
    (hS : ∀ n i j, 0 ≤ S n i j ∧ S n i j ≤ C)
    (hS_row : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin n, |((n : ℝ)⁻¹) * (∑ j : Fin n, S n i j) - 1| < ε) :
    ∀ (m : ℕ) (V : Type) [Fintype V] [DecidableEq V],
      Fintype.card V = m →
      ∀ (G : SimpleGraph V) (_hTree : G.IsTree) (q : V → MvPolynomial (Fin k) ℝ),
        (∀ v : V, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
          ∀ i : Fin n,
            |((n : ℝ)⁻¹) * (∑ j : Fin n, MvPolynomial.eval (fun r => x n r j) (q v) * S n i j) -
             (((n : ℝ)⁻¹) * (∑ j : Fin n, MvPolynomial.eval (fun r => x n r j) (q v))) *
             (((n : ℝ)⁻¹) * (∑ j : Fin n, S n i j))| < ε) →
        Tendsto (fun n : ℕ => valTree G q (((n : ℝ)⁻¹) • S n) (x n))
          atTop (nhds (∏ v : V, ∫ z, MvPolynomial.eval z (q v) ∂μ)) := by
  intro m
  induction m with
  | zero =>
    intro V _ _ hcard G hTree
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hTree.1.nonempty
    omega
  | succ m ih =>
    intro V _ _ hcard G hTree q hVP
    by_cases hm : m = 0
    · subst hm
      have hcard1 : Fintype.card V = 1 := hcard
      rcases Fintype.card_eq_one_iff.mp hcard1 with ⟨v₀, hv₀⟩
      have hedge_empty : G.edgeFinset = ∅ := by
        have h := hTree.card_edgeFinset
        have h0 : G.edgeFinset.card = 0 := by omega
        exact Finset.card_eq_zero.mp h0
      have hval_eq : ∀ n : ℕ, valTree G q (((n : ℝ)⁻¹) • S n) (x n) =
          ((n : ℝ)⁻¹) * ∑ i : Fin n, MvPolynomial.eval (fun r => x n r i) (q v₀) := by
        intro n
        let eV : (V → Fin n) ≃ Fin n :=
          { toFun := fun idx => idx v₀
            invFun := fun i _ => i
            left_inv := fun idx => by funext v; rw [hv₀ v]
            right_inv := fun _ => rfl }
        dsimp only [valTree]
        simp only [hedge_empty, Finset.prod_empty, mul_one]
        congr 1
        refine Fintype.sum_equiv eV _ _ fun idx => ?_
        have : Finset.univ = ({v₀} : Finset V) := by
          ext v; simp [hv₀ v]
        rw [this, Finset.prod_singleton]
        rfl
      have hprod_eq : ∏ v : V, ∫ z, MvPolynomial.eval z (q v) ∂μ =
          ∫ z, MvPolynomial.eval z (q v₀) ∂μ := by
        have : Finset.univ = ({v₀} : Finset V) := by ext v; simp [hv₀ v]
        rw [this, Finset.prod_singleton]
      rw [hprod_eq]
      simp_rw [hval_eq]
      rcases mvPolynomial_polyGrowth (q v₀) with ⟨p, hp1, hpg⟩
      exact hW p hp1 _ (mvPolynomial_continuous (q v₀)) hpg
    · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      rcases hTree.exists_vert_degree_one_of_nontrivial with ⟨v₀, hdeg⟩
      have hnb_ne : (G.neighborFinset v₀).Nonempty := Finset.card_pos.mp (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]; exact one_pos)
      rcases hnb_ne with ⟨u₀, hu₀_mem⟩
      have hadj : G.Adj v₀ u₀ := (G.mem_neighborFinset v₀ u₀).mp hu₀_mem
      have hu₀_ne : u₀ ≠ v₀ := hadj.ne.symm
      let V' := {w : V | w ≠ v₀}
      let G' : SimpleGraph V' := G.induce V'
      have hTree' : G'.IsTree := isTree_delete_leaf hTree hdeg hadj
      have hcard' : Fintype.card V' = m := by
        have h1 : Fintype.card V' = Fintype.card V - Fintype.card {w : V // w = v₀} :=
          Fintype.card_subtype_compl (fun w : V => w = v₀)
        have h2 : Fintype.card {w : V // w = v₀} = 1 := Fintype.card_unique
        omega
      let q' : V' → MvPolynomial (Fin k) ℝ := fun v => q v.1
      have hVP' : ∀ v : V', ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
          ∀ i : Fin n,
            |((n : ℝ)⁻¹) * (∑ j : Fin n, MvPolynomial.eval (fun r => x n r j) (q' v) * S n i j) -
             (((n : ℝ)⁻¹) * (∑ j : Fin n, MvPolynomial.eval (fun r => x n r j) (q' v))) *
             (((n : ℝ)⁻¹) * (∑ j : Fin n, S n i j))| < ε := fun v => hVP v.1
      have hih := ih V' hcard' G' hTree' q' hVP'
      have hprod_split : ∏ v : V, ∫ z, MvPolynomial.eval z (q v) ∂μ =
          (∫ z, MvPolynomial.eval z (q v₀) ∂μ) * ∏ v : V', ∫ z, MvPolynomial.eval z (q' v) ∂μ := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
        congr 1
        refine (Finset.prod_bij (fun (v : V') _ => v.1) ?_ ?_ ?_ ?_).symm
        · intro v _; exact Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩
        · intro a _ b _ hab; exact Subtype.ext hab
        · intro v hv
          have hv' : v ≠ v₀ := (Finset.mem_erase.mp hv).1
          exact ⟨⟨v, hv'⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      have hsplit_val : ∀ n : ℕ, 0 < n →
          valTree G q (((n : ℝ)⁻¹) • S n) (x n) -
          (∫ z, MvPolynomial.eval z (q v₀) ∂μ) * valTree G' q' (((n : ℝ)⁻¹) • S n) (x n) =
          ((n : ℝ)⁻¹) * ∑ idx' : V' → Fin n,
            (∏ v : V', MvPolynomial.eval (fun r => x n r (idx' v)) (q' v)) *
            (∏ e ∈ G'.edgeFinset, symEdgeEval (((n : ℝ)⁻¹) • S n) idx' e) *
            (((n : ℝ)⁻¹) * (∑ j : Fin n, MvPolynomial.eval (fun r => x n r j) (q v₀) *
                S n (idx' ⟨u₀, hu₀_ne⟩) j) -
              ∫ z, MvPolynomial.eval z (q v₀) ∂μ) := by
        intro n _
        have hdecomp : valTree G q (((n : ℝ)⁻¹) • S n) (x n) =
            ((n : ℝ)⁻¹) * ∑ idx' : V' → Fin n,
              (∏ v : V', MvPolynomial.eval (fun r => x n r (idx' v)) (q' v)) *
              (∏ e ∈ G'.edgeFinset, symEdgeEval (((n : ℝ)⁻¹) • S n) idx' e) *
              (((n : ℝ)⁻¹) * ∑ j : Fin n, MvPolynomial.eval (fun r => x n r j) (q v₀) *
                S n (idx' ⟨u₀, hu₀_ne⟩) j) := by
          dsimp only [valTree]
          congr 1
          let eEquiv : (V → Fin n) ≃ (Fin n × (V' → Fin n)) :=
            { toFun := fun idx => (idx v₀, fun v => idx v.1)
              invFun := fun p v => if hv : v = v₀ then p.1 else p.2 ⟨v, hv⟩
              left_inv := fun idx => by ext v; by_cases hv : v = v₀ <;> simp [hv]
              right_inv := fun ⟨j, idx'⟩ => by
                refine Prod.ext (by simp) ?_
                funext v
                have hv : v.1 ≠ v₀ := v.2
                simp [hv] }
          rw [Fintype.sum_equiv eEquiv _
            (fun p =>
              (MvPolynomial.eval (fun r => x n r p.1) (q v₀) *
                ∏ v : V', MvPolynomial.eval (fun r => x n r (p.2 v)) (q' v)) *
              (((n : ℝ)⁻¹ * S n (p.2 ⟨u₀, hu₀_ne⟩) p.1) *
                ∏ e ∈ G'.edgeFinset, symEdgeEval (((n : ℝ)⁻¹) • S n) p.2 e))]
          · rw [Fintype.sum_prod_type_right]
            refine Finset.sum_congr rfl fun idx' _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
          · intro idx
            have hq_split : ∏ v : V, MvPolynomial.eval (fun r => x n r (idx v)) (q v) =
                MvPolynomial.eval (fun r => x n r (idx v₀)) (q v₀) *
                ∏ v : V', MvPolynomial.eval (fun r => x n r (idx v.1)) (q' v) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
              congr 1
              refine (Finset.prod_bij (fun (v : V') _ => v.1) ?_ ?_ ?_ ?_).symm
              · intro v _; exact Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩
              · intro a _ b _ hab; exact Subtype.ext hab
              · intro v hv; exact ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩
              · intro _ _; rfl
            rcases card_edgeFinset_sub_one hdeg hadj with ⟨hedge_eq, hnotmem⟩
            have he_split : ∏ e ∈ G.edgeFinset, symEdgeEval (((n : ℝ)⁻¹) • S n) idx e =
                ((n : ℝ)⁻¹ * S n (idx u₀) (idx v₀)) *
                ∏ e ∈ G'.edgeFinset, symEdgeEval (((n : ℝ)⁻¹) • S n) (fun v => idx v.1) e := by
              rw [hedge_eq, Finset.prod_insert hnotmem, Finset.prod_map]
              congr 1
              · dsimp only [symEdgeEval, Sym2.lift_mk]
                simp only [Matrix.smul_apply, smul_eq_mul]
                have hsym : S n (idx v₀) (idx u₀) = S n (idx u₀) (idx v₀) := by
                  have h := congrFun (congrFun (hS_symm n) (idx u₀)) (idx v₀)
                  simpa [Matrix.transpose_apply] using h
                rw [hsym]; ring
              · refine Finset.prod_congr rfl fun e _ => ?_
                induction e using Sym2.ind with
                | _ a b => rfl
            rw [hq_split, he_split]
            rfl
        rw [hdecomp]
        dsimp only [valTree]
        rw [← mul_assoc, mul_comm (∫ z, MvPolynomial.eval z (q v₀) ∂μ) ((n : ℝ)⁻¹), mul_assoc,
          ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun idx' _ => ?_
        have hring : ∀ A B D : ℝ, A * B - D * A = A * (B - D) := fun _ _ _ => by ring
        exact hring _ _ _
      have hdelta : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i : Fin n,
          |((n : ℝ)⁻¹) * (∑ j : Fin n, MvPolynomial.eval (fun r => x n r j) (q v₀) * S n i j) -
            ∫ z, MvPolynomial.eval z (q v₀) ∂μ| < ε := by
        intro ε hε
        rcases mvPolynomial_polyGrowth (q v₀) with ⟨p0, hp0, hpg0⟩
        have hq0_lim := hW p0 hp0 _ (mvPolynomial_continuous (q v₀)) hpg0
        set L0 := ∫ z, MvPolynomial.eval z (q v₀) ∂μ
        have h1 : ∀ᶠ n : ℕ in atTop,
            |((n : ℝ)⁻¹) * (∑ j : Fin n, MvPolynomial.eval (fun r => x n r j) (q v₀)) - L0| <
            min (ε / 3) 1 := by
          rcases Metric.tendsto_atTop.mp hq0_lim (min (ε / 3) 1) (lt_min (by linarith) one_pos) with ⟨N, hN⟩
          exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
        have h2 := hVP v₀ (ε / 3) (by linarith)
        have h3 := hS_row (ε / (3 * (|L0| + 1))) (by positivity)
        filter_upwards [h1, h2, h3] with n hn1 hn2 hn3 i
        set A := ((n : ℝ)⁻¹) * ∑ j : Fin n, MvPolynomial.eval (fun r => x n r j) (q v₀) * S n i j
        set B := ((n : ℝ)⁻¹) * ∑ j : Fin n, MvPolynomial.eval (fun r => x n r j) (q v₀)
        set D := ((n : ℝ)⁻¹) * ∑ j : Fin n, S n i j
        have hB_le : |B| ≤ |L0| + 1 := by
          have : |B - L0| < 1 := lt_of_lt_of_le hn1 (min_le_right _ _)
          have htri := abs_sub_abs_le_abs_sub B L0
          linarith
        have htri : |A - L0| ≤ |A - B * D| + |B| * |D - 1| + |B - L0| := by
          have heq : A - L0 = (A - B * D) + B * (D - 1) + (B - L0) := by ring
          rw [heq]
          calc |(A - B * D) + B * (D - 1) + (B - L0)|
              ≤ |(A - B * D) + B * (D - 1)| + |B - L0| := abs_add_le _ _
            _ ≤ |A - B * D| + |B * (D - 1)| + |B - L0| := by linarith [abs_add_le (A - B * D) (B * (D - 1))]
            _ = |A - B * D| + |B| * |D - 1| + |B - L0| := by rw [abs_mul]
        have hBD : |B| * |D - 1| < ε / 3 := by
          have hD := hn3 i
          have h1' : |B| * |D - 1| ≤ (|L0| + 1) * |D - 1| :=
            mul_le_mul_of_nonneg_right hB_le (abs_nonneg _)
          have h2' : (|L0| + 1) * |D - 1| < (|L0| + 1) * (ε / (3 * (|L0| + 1))) :=
            mul_lt_mul_of_pos_left hD (by positivity)
          have h3' : (|L0| + 1) * (ε / (3 * (|L0| + 1))) = ε / 3 := by
            field_simp [(by positivity : (|L0| + 1 : ℝ) ≠ 0)]
          linarith
        have hBL : |B - L0| < ε / 3 := lt_of_lt_of_le hn1 (min_le_left _ _)
        linarith [hn2 i]
      have habs_bdd : ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop,
          C ^ (Fintype.card V' - 1) *
            ∏ v : V', (((n : ℝ)⁻¹) * ∑ i : Fin n, |MvPolynomial.eval (fun r => x n r i) (q' v)|) ≤ M := by
        have hlim : Tendsto (fun n : ℕ =>
            C ^ (Fintype.card V' - 1) *
              ∏ v : V', (((n : ℝ)⁻¹) * ∑ i : Fin n, |MvPolynomial.eval (fun r => x n r i) (q' v)|))
            atTop (nhds (C ^ (Fintype.card V' - 1) *
              ∏ v : V', ∫ z, |MvPolynomial.eval z (q' v)| ∂μ)) := by
          refine tendsto_const_nhds.mul (tendsto_finset_prod' Finset.univ fun v _ => ?_)
          rcases mvPolynomial_polyGrowth (q' v) with ⟨pv, hpv, hpgv⟩
          exact hW pv hpv _ (mvPolynomial_continuous (q' v)).abs (polyGrowth_abs hpgv)
        set L := C ^ (Fintype.card V' - 1) * ∏ v : V', ∫ z, |MvPolynomial.eval z (q' v)| ∂μ
        refine ⟨|L| + 1, by positivity, ?_⟩
        rcases Metric.tendsto_atTop.mp hlim 1 one_pos with ⟨N, hN⟩
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
        have hn' := hN n hn
        rw [Real.dist_eq] at hn'
        linarith [(abs_lt.mp hn').2, le_abs_self L]
      have hdiff_zero : Tendsto (fun n : ℕ =>
          valTree G q (((n : ℝ)⁻¹) • S n) (x n) -
          (∫ z, MvPolynomial.eval z (q v₀) ∂μ) * valTree G' q' (((n : ℝ)⁻¹) • S n) (x n))
          atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        rcases habs_bdd with ⟨M, hM, hMev⟩
        have hpos : ∀ᶠ n : ℕ in atTop, 0 < n := Filter.eventually_gt_atTop 0
        have hdev2 := hdelta (ε / (2 * M)) (by positivity)
        have hev2 : ∀ᶠ n : ℕ in atTop,
            |valTree G q (((n : ℝ)⁻¹) • S n) (x n) -
             (∫ z, MvPolynomial.eval z (q v₀) ∂μ) * valTree G' q' (((n : ℝ)⁻¹) • S n) (x n)| < ε := by
          filter_upwards [hpos, hMev, hdev2] with n hn hMn hdn
          rw [hsplit_val n hn, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
          have hsum_le : |∑ idx' : V' → Fin n,
              (∏ v : V', MvPolynomial.eval (fun r => x n r (idx' v)) (q' v)) *
              (∏ e ∈ G'.edgeFinset, symEdgeEval (((n : ℝ)⁻¹) • S n) idx' e) *
              (((n : ℝ)⁻¹) * (∑ j : Fin n, MvPolynomial.eval (fun r => x n r j) (q v₀) *
                  S n (idx' ⟨u₀, hu₀_ne⟩) j) -
                ∫ z, MvPolynomial.eval z (q v₀) ∂μ)| ≤
              (ε / (2 * M)) * ∑ idx' : V' → Fin n,
                (∏ v : V', |MvPolynomial.eval (fun r => x n r (idx' v)) (q' v)|) *
                (∏ e ∈ G'.edgeFinset, |symEdgeEval (((n : ℝ)⁻¹) • S n) idx' e|) := by
            calc |∑ idx' : V' → Fin n, _|
                ≤ ∑ idx' : V' → Fin n,
                    |(∏ v : V', MvPolynomial.eval (fun r => x n r (idx' v)) (q' v)) *
                     (∏ e ∈ G'.edgeFinset, symEdgeEval (((n : ℝ)⁻¹) • S n) idx' e) *
                     (((n : ℝ)⁻¹) * (∑ j : Fin n, MvPolynomial.eval (fun r => x n r j) (q v₀) *
                         S n (idx' ⟨u₀, hu₀_ne⟩) j) -
                       ∫ z, MvPolynomial.eval z (q v₀) ∂μ)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ idx' : V' → Fin n,
                    (ε / (2 * M)) * ((∏ v : V', |MvPolynomial.eval (fun r => x n r (idx' v)) (q' v)|) *
                     (∏ e ∈ G'.edgeFinset, |symEdgeEval (((n : ℝ)⁻¹) • S n) idx' e|)) := by
                  refine Finset.sum_le_sum fun idx' _ => ?_
                  rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
                  have hd := (hdn (idx' ⟨u₀, hu₀_ne⟩)).le
                  have hnn : 0 ≤ (∏ v : V', |MvPolynomial.eval (fun r => x n r (idx' v)) (q' v)|) *
                      (∏ e ∈ G'.edgeFinset, |symEdgeEval (((n : ℝ)⁻¹) • S n) idx' e|) :=
                    mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                      (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                  nlinarith
              _ = _ := by rw [← Finset.mul_sum]
          have hbd := valTree_le_abs_bound G' hTree' q' (S n) C hC (hS n) (x n) hn
          have ha := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
          have hb : (n : ℝ)⁻¹ * ((ε / (2 * M)) * ∑ idx' : V' → Fin n,
              (∏ v : V', |MvPolynomial.eval (fun r => x n r (idx' v)) (q' v)|) *
              (∏ e ∈ G'.edgeFinset, |symEdgeEval (((n : ℝ)⁻¹) • S n) idx' e|)) =
              (ε / (2 * M)) * ((n : ℝ)⁻¹ * ∑ idx' : V' → Fin n,
              (∏ v : V', |MvPolynomial.eval (fun r => x n r (idx' v)) (q' v)|) *
              (∏ e ∈ G'.edgeFinset, |symEdgeEval (((n : ℝ)⁻¹) • S n) idx' e|)) := by ring
          have hc : (ε / (2 * M)) * ((n : ℝ)⁻¹ * ∑ idx' : V' → Fin n,
              (∏ v : V', |MvPolynomial.eval (fun r => x n r (idx' v)) (q' v)|) *
              (∏ e ∈ G'.edgeFinset, |symEdgeEval (((n : ℝ)⁻¹) • S n) idx' e|)) ≤ (ε / (2 * M)) * M :=
            mul_le_mul_of_nonneg_left (le_trans hbd hMn) (by positivity)
          have hcancel : (ε / (2 * M)) * M = ε / 2 := by field_simp [hM.ne']
          linarith
        rcases Filter.eventually_atTop.mp hev2 with ⟨N, hN⟩
        exact ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
      rw [hprod_split]
      have hprod_lim : Tendsto (fun n : ℕ =>
          (∫ z, MvPolynomial.eval z (q v₀) ∂μ) * valTree G' q' (((n : ℝ)⁻¹) • S n) (x n))
          atTop (nhds ((∫ z, MvPolynomial.eval z (q v₀) ∂μ) *
            ∏ v : V', ∫ z, MvPolynomial.eval z (q' v) ∂μ)) :=
        tendsto_const_nhds.mul hih
      have htot := hdiff_zero.add hprod_lim
      simpa [sub_add_cancel, zero_add] using htot

theorem prove_claim_1 : claim_1 := by
  intro Ω _ ℙ _ k x μ _ S C _ hW hS_symm hC hS hS_row hVP V _ _ G hTree q
  have hVP_fin : ∀ᵐ ω ∂ℙ, ∀ v : V, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin n,
        |((n : ℝ)⁻¹) * (∑ j : Fin n, MvPolynomial.eval (fun r => x ω n r j) (q v) * S n i j) -
         (((n : ℝ)⁻¹) * (∑ j : Fin n, MvPolynomial.eval (fun r => x ω n r j) (q v))) *
         (((n : ℝ)⁻¹) * (∑ j : Fin n, S n i j))| < ε :=
    ae_all_iff.mpr fun v => hVP (q v)
  filter_upwards [hW, hVP_fin] with ω hWω hVPω
  exact claim_1_det (x ω) μ S C hWω hS_symm hC hS hS_row (Fintype.card V) V rfl G hTree q hVPω

-- ============================================================
-- Proof of claim_2 (Lemma 3.3)
-- ============================================================

theorem prove_claim_2 : claim_2 := by
  intro k x μ _ hW S _ _ q hq_cont hq_pg
  have hfull : Tendsto (fun n : ℕ =>
      ((n : ℝ) ^ Fintype.card S)⁻¹ *
        ∑ idx : S → Fin n, ∏ s : S, q s (fun r => x n r (idx s)))
      atTop (nhds (∏ s : S, ∫ z, q s z ∂μ)) := by
    have heq : ∀ n : ℕ,
        ((n : ℝ) ^ Fintype.card S)⁻¹ *
          ∑ idx : S → Fin n, ∏ s : S, q s (fun r => x n r (idx s)) =
        ∏ s : S, (((n : ℝ)⁻¹) * ∑ i : Fin n, q s (fun r => x n r i)) := by
      intro n
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, inv_pow,
        Fintype.prod_sum]
    simp_rw [heq]
    refine tendsto_finset_prod' Finset.univ fun s _ => ?_
    rcases hq_pg s with ⟨p, hp1, hpg⟩
    exact hW p hp1 (q s) (hq_cont s) hpg
  refine ⟨?_, hfull⟩
  have hdiff_zero : Tendsto (fun n : ℕ =>
      ((n : ℝ) ^ Fintype.card S)⁻¹ *
        ∑ idx ∈ Finset.univ.filter (fun idx : S → Fin n => Function.Injective idx),
          ∏ s : S, q s (fun r => x n r (idx s)) -
      ((n : ℝ) ^ Fintype.card S)⁻¹ *
        ∑ idx : S → Fin n, ∏ s : S, q s (fun r => x n r (idx s)))
      atTop (nhds 0) := by
    let B : ℕ → ℝ := fun n =>
      ((n : ℝ)⁻¹) * ∑ a : S, ∑ b ∈ Finset.univ.erase a,
        (((n : ℝ)⁻¹) * ∑ j : Fin n, |q a (fun r => x n r j) * q b (fun r => x n r j)|) *
        ∏ s ∈ (Finset.univ.erase a).erase b,
          (((n : ℝ)⁻¹) * ∑ j : Fin n, |q s (fun r => x n r j)|)
    have hB_lim : Tendsto B atTop (nhds 0) := by
      have hinner : Tendsto (fun n : ℕ =>
          ∑ a : S, ∑ b ∈ Finset.univ.erase a,
            (((n : ℝ)⁻¹) * ∑ j : Fin n, |q a (fun r => x n r j) * q b (fun r => x n r j)|) *
            ∏ s ∈ (Finset.univ.erase a).erase b,
              (((n : ℝ)⁻¹) * ∑ j : Fin n, |q s (fun r => x n r j)|))
          atTop (nhds (∑ a : S, ∑ b ∈ Finset.univ.erase a,
            (∫ z, |q a z * q b z| ∂μ) *
            ∏ s ∈ (Finset.univ.erase a).erase b, (∫ z, |q s z| ∂μ))) := by
        refine tendsto_finset_sum' Finset.univ fun a _ =>
          tendsto_finset_sum' _ fun b _ => Tendsto.mul ?_ ?_
        · rcases hq_pg a with ⟨pa, hpa, hpga⟩
          rcases hq_pg b with ⟨pb, hpb, hpgb⟩
          exact hW (pa + pb) (by linarith) (fun z => |q a z * q b z|)
            ((hq_cont a).mul (hq_cont b)).abs
            (polyGrowth_abs (polyGrowth_mul hpa hpb hpga hpgb))
        · refine tendsto_finset_prod' _ fun s _ => ?_
          rcases hq_pg s with ⟨ps, hps, hpgs⟩
          exact hW ps hps (fun z => |q s z|) (hq_cont s).abs (polyGrowth_abs hpgs)
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [B, zero_mul] using hinv.mul hinner
    refine squeeze_zero_norm' ?_ hB_lim
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    rw [Real.norm_eq_abs]
    let sInj : Finset (S → Fin n) := Finset.univ.filter (fun idx : S → Fin n => Function.Injective idx)
    let sNonInj : Finset (S → Fin n) := Finset.univ.filter (fun idx : S → Fin n => ¬ Function.Injective idx)
    let fProd : (S → Fin n) → ℝ := fun idx => ∏ s : S, q s (fun r => x n r (idx s))
    let fAbs : (S → Fin n) → ℝ := fun idx => ∏ s : S, |q s (fun r => x n r (idx s))|
    have hsub : ((n : ℝ) ^ Fintype.card S)⁻¹ * ∑ idx ∈ sInj, fProd idx -
        ((n : ℝ) ^ Fintype.card S)⁻¹ * ∑ idx : S → Fin n, fProd idx =
        -(((n : ℝ) ^ Fintype.card S)⁻¹ * ∑ idx ∈ sNonInj, fProd idx) := by
      have hpart : ∑ idx ∈ sInj, fProd idx + ∑ idx ∈ sNonInj, fProd idx = ∑ idx : S → Fin n, fProd idx :=
        Finset.sum_filter_add_sum_filter_not Finset.univ (fun idx : S → Fin n => Function.Injective idx) fProd
      have hmul := congrArg (fun t => ((n : ℝ) ^ Fintype.card S)⁻¹ * t) hpart
      rw [mul_add] at hmul
      linarith
    change |((n : ℝ) ^ Fintype.card S)⁻¹ * ∑ idx ∈ sInj, fProd idx -
        ((n : ℝ) ^ Fintype.card S)⁻¹ * ∑ idx : S → Fin n, fProd idx| ≤ B n
    rw [hsub, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) ^ Fintype.card S)⁻¹)]
    have h1 : |∑ idx ∈ sNonInj, fProd idx| ≤ ∑ idx ∈ sNonInj, fAbs idx := by
      calc |∑ idx ∈ sNonInj, fProd idx| ≤ ∑ idx ∈ sNonInj, |fProd idx| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ idx ∈ sNonInj, fAbs idx := Finset.sum_congr rfl fun idx _ => Finset.abs_prod _ _
    let sPair (a b : S) : Finset (S → Fin n) := Finset.univ.filter (fun idx : S → Fin n => idx a = idx b)
    have h2 : ∑ idx ∈ sNonInj, fAbs idx ≤
        ∑ a : S, ∑ b ∈ Finset.univ.erase a, ∑ idx ∈ sPair a b, fAbs idx := by
      have hpair : ∀ idx : S → Fin n, ¬ Function.Injective idx →
          ∃ a : S, ∃ b ∈ Finset.univ.erase a, idx a = idx b := by
        intro idx hni
        unfold Function.Injective at hni
        push Not at hni
        rcases hni with ⟨a, b, hab, hne⟩
        exact ⟨a, b, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩, hab⟩
      have hsub_union : sNonInj ⊆ Finset.univ.biUnion (fun a : S => (Finset.univ.erase a).biUnion (sPair a)) := by
        intro idx hidx
        rw [Finset.mem_filter] at hidx
        rcases hpair idx hidx.2 with ⟨a, b, hb, hab⟩
        rw [Finset.mem_biUnion]
        refine ⟨a, Finset.mem_univ a, ?_⟩
        rw [Finset.mem_biUnion]
        exact ⟨b, hb, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hab⟩⟩
      have hfAbs_nn : ∀ idx : S → Fin n, 0 ≤ fAbs idx := fun _ => Finset.prod_nonneg fun _ _ => abs_nonneg _
      calc ∑ idx ∈ sNonInj, fAbs idx
          ≤ ∑ idx ∈ Finset.univ.biUnion (fun a : S => (Finset.univ.erase a).biUnion (sPair a)), fAbs idx :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun idx _ _ => hfAbs_nn idx)
        _ ≤ ∑ a : S, ∑ idx ∈ (Finset.univ.erase a).biUnion (sPair a), fAbs idx :=
            finset_sum_biUnion_le Finset.univ (fun a : S => (Finset.univ.erase a).biUnion (sPair a)) hfAbs_nn
        _ ≤ ∑ a : S, ∑ b ∈ Finset.univ.erase a, ∑ idx ∈ sPair a b, fAbs idx :=
            Finset.sum_le_sum fun a _ => finset_sum_biUnion_le (Finset.univ.erase a) (sPair a) hfAbs_nn
    have hterm_eq : ∀ (a : S) (b : S), b ∈ Finset.univ.erase a →
        ((n : ℝ) ^ Fintype.card S)⁻¹ * ∑ idx ∈ sPair a b, fAbs idx =
        ((n : ℝ)⁻¹) *
          ((((n : ℝ)⁻¹) * ∑ j : Fin n, |q a (fun r => x n r j) * q b (fun r => x n r j)|) *
          ∏ s ∈ (Finset.univ.erase a).erase b,
            (((n : ℝ)⁻¹) * ∑ j : Fin n, |q s (fun r => x n r j)|)) := by
      intro a b hb
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      let T : Finset S := (Finset.univ.erase a).erase b
      have hcardT : T.card + 2 = Fintype.card S := by
        have h1' : (Finset.univ.erase a).card + 1 = Fintype.card S :=
          Finset.card_erase_add_one (Finset.mem_univ a)
        have h2' : T.card + 1 = (Finset.univ.erase a).card :=
          Finset.card_erase_add_one hb
        omega
      have hsum_eq : ∑ idx ∈ sPair a b, fAbs idx =
          (∑ j : Fin n, |q a (fun r => x n r j) * q b (fun r => x n r j)|) *
          ∏ s ∈ T, ∑ j : Fin n, |q s (fun r => x n r j)| := by
        have hbij : ∑ idx ∈ sPair a b, fAbs idx =
            ∑ p : Fin n × (T → Fin n),
              |q a (fun r => x n r p.1) * q b (fun r => x n r p.1)| *
              ∏ s : T, |q s.1 (fun r => x n r (p.2 s))| := by
          refine Finset.sum_bij (fun idx _ => (idx a, fun s : T => idx s.1)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro idx1 h1' idx2 h2' heq
            rw [Finset.mem_filter] at h1' h2'
            have ha_eq : idx1 a = idx2 a := congrArg Prod.fst heq
            have hT_eq : (fun s : T => idx1 s.1) = (fun s : T => idx2 s.1) := congrArg Prod.snd heq
            funext s
            by_cases hsa : s = a
            · rw [hsa, ha_eq]
            · by_cases hsb : s = b
              · rw [hsb, ← h1'.2, ← h2'.2, ha_eq]
              · have hsT : s ∈ T := Finset.mem_erase.mpr ⟨hsb, Finset.mem_erase.mpr ⟨hsa, Finset.mem_univ s⟩⟩
                exact congrFun hT_eq ⟨s, hsT⟩
          · intro ⟨j, rest⟩ _
            let idx : S → Fin n := fun s =>
              if hs : s ∈ T then rest ⟨s, hs⟩ else j
            refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, ?_⟩, ?_⟩
            · have haT : a ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
              have hbT : b ∉ T := fun h => (Finset.mem_erase.mp h).1 rfl
              simp [idx, haT, hbT]
            · refine Prod.ext ?_ ?_
              · have haT : a ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
                simp [idx, haT]
              · ext s; simp [idx, s.2]
          · intro idx hidx
            rw [Finset.mem_filter] at hidx
            dsimp only [fAbs]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
              ← Finset.mul_prod_erase (Finset.univ.erase a) _ hb,
              ← mul_assoc, hidx.2, ← abs_mul]
            congr 1
            exact (Finset.prod_attach T (fun s => |q s (fun r => x n r (idx s))|)).symm
        rw [hbij, Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (s : T) (j : Fin n) => |q s.1 (fun r => x n r j)|),
          Finset.prod_coe_sort T (fun s => ∑ j : Fin n, |q s (fun r => x n r j)|)]
      rw [hsum_eq, Finset.prod_mul_distrib, Finset.prod_const, inv_pow, ← hcardT, pow_add, pow_two]
      ring
    have hmul := mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity : (0 : ℝ) ≤ ((n : ℝ) ^ Fintype.card S)⁻¹)
    rw [Finset.mul_sum] at hmul
    have hB_eq : ∑ a : S, ((n : ℝ) ^ Fintype.card S)⁻¹ *
        ∑ b ∈ Finset.univ.erase a, ∑ idx ∈ sPair a b, fAbs idx = B n := by
      dsimp only [B]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => hterm_eq a b hb
    linarith
  have htot := hdiff_zero.add hfull
  simpa [sub_add_cancel, zero_add] using htot

-- ============================================================
-- Proof of claim_3 (Lemma 3.10)
-- ============================================================

private lemma mvPoly_option_expand {σ : Type*} (q : MvPolynomial (Option σ) ℝ) :
    ∀ (x : σ → ℝ) (z : ℝ),
      MvPolynomial.eval (Option.elim' z x) q =
      ∑ d ∈ Finset.range ((MvPolynomial.optionEquivLeft ℝ σ q).natDegree + 1),
        (MvPolynomial.eval x ((MvPolynomial.optionEquivLeft ℝ σ q).coeff d)) * z ^ d := by
  intro x z
  let P := MvPolynomial.optionEquivLeft ℝ σ q
  have h1 : MvPolynomial.eval (Option.elim' z x) q =
      Polynomial.eval z (P.map (MvPolynomial.eval x)) := by
    induction q using MvPolynomial.induction_on with
    | C a =>
      simp [P, MvPolynomial.optionEquivLeft_C]
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [P, map_add, Polynomial.map_add, Polynomial.eval_add] at hp₁ hp₂ ⊢
      rw [hp₁, hp₂]
    | mul_X p₁ o hp₁ =>
      cases o with
      | none =>
        simp only [P, map_mul, MvPolynomial.optionEquivLeft_X_none,
          Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X,
          MvPolynomial.eval_X, Option.elim'_none] at hp₁ ⊢
        rw [hp₁]
      | some s =>
        simp only [P, map_mul, MvPolynomial.optionEquivLeft_X_some,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
          MvPolynomial.eval_X, Option.elim'_some] at hp₁ ⊢
        rw [hp₁]
  rw [h1, Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (Polynomial.natDegree_map_le (f := MvPolynomial.eval x) (p := P)) (Nat.lt_succ_self _))]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Polynomial.coeff_map]

private def graftGraph {V : Type*} (G : SimpleGraph V) (θ : V → ℕ) :
    SimpleGraph (V ⊕ (Σ v : V, Fin (θ v))) where
  Adj a b :=
    match a, b with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr ⟨v, _⟩ => u = v
    | Sum.inr ⟨u, _⟩, Sum.inl v => u = v
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (u | ⟨u, r⟩) (v | ⟨v, s⟩) h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h⟩
  loopless := ⟨by
    rintro (u | ⟨u, r⟩) h
    · exact G.loopless.irrefl u h
    · exact h⟩

private lemma graftGraph_isTree {V : Type*} {G : SimpleGraph V} (hTree : G.IsTree)
    (θ : V → ℕ) : (graftGraph G θ).IsTree := by
  have hne : Nonempty (V ⊕ (Σ v : V, Fin (θ v))) := ⟨Sum.inl (Classical.choice hTree.1.nonempty)⟩
  have hlift : ∀ {u v : V}, G.Reachable u v → (graftGraph G θ).Reachable (Sum.inl u) (Sum.inl v) := by
    intro u v h
    rcases h with ⟨w⟩
    let f : G →g graftGraph G θ := ⟨Sum.inl, fun h => h⟩
    exact ⟨w.map f⟩
  refine ⟨⟨?_⟩, ?_⟩
  · rintro (u | ⟨u, r⟩) (v | ⟨v, s⟩)
    · exact hlift (hTree.1 u v)
    · exact (hlift (hTree.1 u v)).trans (SimpleGraph.Adj.reachable (show (graftGraph G θ).Adj (Sum.inl v) (Sum.inr ⟨v, s⟩) from rfl))
    · exact (SimpleGraph.Adj.reachable (show (graftGraph G θ).Adj (Sum.inr ⟨u, r⟩) (Sum.inl u) from rfl)).trans (hlift (hTree.1 u v))
    · exact (SimpleGraph.Adj.reachable (show (graftGraph G θ).Adj (Sum.inr ⟨u, r⟩) (Sum.inl u) from rfl)).trans
        ((hlift (hTree.1 u v)).trans (SimpleGraph.Adj.reachable (show (graftGraph G θ).Adj (Sum.inl v) (Sum.inr ⟨v, s⟩) from rfl)))
  · intro a c hc
    have hno_leaf : ∀ w : Σ v : V, Fin (θ v), Sum.inr w ∉ c.support := by
      intro w hmem
      have hreach_edge : ∀ {x y : V ⊕ (Σ v : V, Fin (θ v))}
          (p : (graftGraph G θ).Walk x y),
          y = Sum.inr w → x ≠ Sum.inr w → s(Sum.inr w, Sum.inl w.1) ∈ p.edges := by
        intro x y p
        induction p with
        | nil => intro hy hne; exact absurd hy hne
        | @cons x y _ hxy rest ih =>
          intro hdst _
          by_cases hy : y = Sum.inr w
          · subst hy
            cases x with
            | inr _ => exact False.elim hxy
            | inl u =>
              have hu : u = w.1 := hxy
              subst hu
              rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
              left
              exact Sym2.eq_swap
          · rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
            right
            exact ih hdst hy
      have hno_cycle_at : ∀ {a b : V ⊕ (Σ v : V, Fin (θ v))} (c' : (graftGraph G θ).Walk a b),
          a = Sum.inr w → b = Sum.inr w → c'.edges.Nodup → c'.length ≠ 0 → False := by
        intro a b c' ha hb hnd hne
        cases c' with
        | nil => exact hne rfl
        | @cons _ d _ hab rest =>
          subst ha; subst hb
          cases d with
          | inr _ => exact False.elim hab
          | inl u =>
            have hu : u = w.1 := hab.symm
            subst hu
            rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
            exact hnd.1 (hreach_edge rest rfl (by simp))
      exact hno_cycle_at (c.rotate (Sum.inr w) hmem) rfl rfl (hc.rotate hmem).edges_nodup
        (by have := (hc.rotate hmem).three_le_length; omega)
    cases a with
    | inr w => exact hno_leaf w (SimpleGraph.Walk.start_mem_support c)
    | inl v0 =>
      let emb : G →g graftGraph G θ := ⟨Sum.inl, fun h => h⟩
      have projectWalk : ∀ {a b : V ⊕ (Σ v : V, Fin (θ v))} (w : (graftGraph G θ).Walk a b)
          (x y : V) (hx : a = Sum.inl x) (hy : b = Sum.inl y),
          (∀ z, Sum.inr z ∉ w.support) →
          ∃ p : G.Walk x y, p.map emb = cast (by rw [hx, hy]; rfl) w := by
        intro a b w
        induction w with
        | nil =>
          intro x y hx hy _
          have hxy : x = y := Sum.inl.inj (hx.symm.trans hy)
          subst hxy
          cases hx
          exact ⟨SimpleGraph.Walk.nil, rfl⟩
        | @cons a b d hab rest ih =>
          intro x y hx hy hw
          subst hx
          cases b with
          | inr z =>
            exfalso
            apply hw z
            rw [SimpleGraph.Walk.support_cons]
            right
            exact SimpleGraph.Walk.start_mem_support rest
          | inl u =>
            have hrest : ∀ z, Sum.inr z ∉ rest.support := fun z hz =>
              hw z (by rw [SimpleGraph.Walk.support_cons]; right; exact hz)
            rcases ih u y rfl hy hrest with ⟨p, hp⟩
            subst hy
            simp only [cast_eq] at hp
            have hab' : G.Adj x u := hab
            refine ⟨SimpleGraph.Walk.cons hab' p, ?_⟩
            change SimpleGraph.Walk.cons hab (p.map emb) = SimpleGraph.Walk.cons hab rest
            rw [hp]
      rcases projectWalk c v0 v0 rfl rfl hno_leaf with ⟨p, hp⟩
      simp only [cast_eq] at hp
      have hp_cyc : p.IsCycle := by
        rw [← hp] at hc
        exact (SimpleGraph.Walk.isCycle_map_iff_of_injective Sum.inl_injective).mp hc
      exact hTree.2 p hp_cyc

private def embGraftOld {V : Type*} (θ : V → ℕ) :
    Sym2 V ↪ Sym2 (V ⊕ (Σ v : V, Fin (θ v))) :=
  ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩

private def embGraftNew {V : Type*} (θ : V → ℕ) :
    (Σ v : V, Fin (θ v)) ↪ Sym2 (V ⊕ (Σ v : V, Fin (θ v))) :=
  ⟨fun w => s(Sum.inl w.1, Sum.inr w), by
    intro a b hab
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨_, h⟩ | ⟨h, _⟩
    · exact Sum.inr.inj h
    · cases h⟩

private lemma embGraftOld_apply {V : Type*} (θ : V → ℕ) (e : Sym2 V) :
    embGraftOld θ e = Sym2.map Sum.inl e := rfl

private lemma embGraftNew_apply {V : Type*} (θ : V → ℕ) (w : Σ v : V, Fin (θ v)) :
    embGraftNew θ w = s(Sum.inl w.1, Sum.inr w) := rfl

private lemma graftGraph_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (θ : V → ℕ) :
    (graftGraph G θ).edgeFinset =
      G.edgeFinset.map (embGraftOld θ) ∪ Finset.univ.map (embGraftNew θ) ∧
    Disjoint (G.edgeFinset.map (embGraftOld θ)) (Finset.univ.map (embGraftNew θ)) := by
  constructor
  · ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
        Finset.mem_map, Finset.mem_univ, true_and, embGraftOld_apply, embGraftNew_apply]
      cases a with
      | inl u =>
        cases b with
        | inl v =>
          constructor
          · intro huv; left; exact ⟨s(u, v), huv, rfl⟩
          · rintro (⟨e', he', heq⟩ | ⟨w, heq⟩)
            · induction e' using Sym2.ind with
              | _ x y =>
                simp only [Sym2.map_mk, Sym2.eq_iff, Sum.inl.injEq] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact he'
                · exact he'.symm
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
        | inr w =>
          constructor
          · intro huw
            right
            refine ⟨w, ?_⟩
            have : u = w.1 := huw
            rw [this]
          · rintro (⟨e', _, heq⟩ | ⟨w', heq⟩)
            · induction e' using Sym2.ind with
              | _ x y =>
                simp only [Sym2.map_mk, Sym2.eq_iff] at heq
                rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
              · cases Sum.inl.inj h1; cases Sum.inr.inj h2; rfl
              · simp at h1
      | inr w =>
        cases b with
        | inl v =>
          constructor
          · intro hwv
            right
            refine ⟨w, ?_⟩
            have : w.1 = v := hwv
            rw [this, Sym2.eq_swap]
          · rintro (⟨e', _, heq⟩ | ⟨w', heq⟩)
            · induction e' using Sym2.ind with
              | _ x y =>
                simp only [Sym2.map_mk, Sym2.eq_iff] at heq
                rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
              · simp at h1
              · cases Sum.inl.inj h1; cases Sum.inr.inj h2; rfl
        | inr w2 =>
          constructor
          · intro h; exact False.elim h
          · rintro (⟨e', _, heq⟩ | ⟨w', heq⟩)
            · induction e' using Sym2.ind with
              | _ x y =>
                simp only [Sym2.map_mk, Sym2.eq_iff] at heq
                rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
  · rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_map, Finset.mem_univ, true_and, embGraftOld_apply, embGraftNew_apply] at he1 he2
    rcases he1 with ⟨e', _, rfl⟩
    rcases he2 with ⟨w, hw⟩
    induction e' using Sym2.ind with
    | _ x y =>
      simp only [Sym2.map_mk] at hw
      rw [Sym2.eq_iff] at hw
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2

private noncomputable def transportDiagNetwork {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) (hTree : G.IsTree) (q : V → MvPolynomial (Fin k) ℝ) :
    DiagTensorNetwork k :=
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hTree.1.nonempty
  let e : Fin (Fintype.card V - 1 + 1) ≃ V :=
    (finCongr (Nat.sub_add_cancel hpos)).trans (Fintype.equivFin V).symm
  { numVertsMinusOne := Fintype.card V - 1
    graph := G.comap e
    isTree := (SimpleGraph.Iso.isTree_iff
      { toEquiv := e
        map_rel_iff' := Iff.rfl }).mpr hTree
    label := fun i => q (e i) }

private lemma valTree_transportDiagNetwork {V : Type} [Fintype V] [DecidableEq V] {k n : ℕ}
    (G : SimpleGraph V) (hTree : G.IsTree) (q : V → MvPolynomial (Fin k) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin k → Fin n → ℝ) :
    valTree (transportDiagNetwork G hTree q).graph (transportDiagNetwork G hTree q).label W x =
    valTree G q W x := by
  dsimp only [transportDiagNetwork, valTree]
  congr 1
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hTree.1.nonempty
  let e : Fin (Fintype.card V - 1 + 1) ≃ V :=
    (finCongr (Nat.sub_add_cancel hpos)).trans (Fintype.equivFin V).symm
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Fin n))) _ _ fun idx => ?_
  congr 1
  · refine Fintype.prod_equiv e _ _ fun i => ?_
    simp [e, Equiv.arrowCongr]
  · refine Finset.prod_bij (fun edge _ => Sym2.map e edge) ?_ ?_ ?_ ?_
    · intro edge hedge
      induction edge using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.map_mk] at hedge ⊢
        exact hedge
    · intro e1 _ e2 _ heq
      exact Sym2.map.injective e.injective heq
    · intro edge hedge
      induction edge using Sym2.ind with
      | _ a b =>
        refine ⟨s(e.symm a, e.symm b), ?_, by simp⟩
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hedge ⊢
        simpa [e, SimpleGraph.comap_adj] using hedge
    · intro edge _
      induction edge using Sym2.ind with
      | _ a b =>
        simp [symEdgeEval, Equiv.arrowCongr]

private noncomputable def symElimZ {k s : ℕ}
    (b : Fin (s + 1) → ℝ)
    (T : DiagTensorNetwork ((s + 1) + (s + 1) + k)) :
    List (DiagTensorNetwork ((s + 1) + s + k)) :=
  let σ := Fin ((s + 1) + s + k)
  let substVar : Fin ((s + 1) + (s + 1) + k) → MvPolynomial (Option σ) ℝ := fun idx =>
    if h1 : idx.val < s + 1 then
      MvPolynomial.X (some ⟨idx.val, by omega⟩)
    else if h2 : idx.val < (s + 1) + s then
      MvPolynomial.X (some ⟨idx.val, by omega⟩)
    else if h3 : idx.val = (s + 1) + s then
      MvPolynomial.X none - ∑ r : Fin (s + 1), MvPolynomial.C (b r) * MvPolynomial.X (some ⟨r.val, by omega⟩)
    else
      MvPolynomial.X (some ⟨idx.val - 1, by omega⟩)
  let expanded : Fin (T.numVertsMinusOne + 1) → Polynomial (MvPolynomial σ ℝ) := fun v =>
    MvPolynomial.optionEquivLeft ℝ σ (MvPolynomial.bind₁ substVar (T.label v))
  let degBound : Fin (T.numVertsMinusOne + 1) → ℕ := fun v => (expanded v).natDegree + 1
  let allTheta : Finset (∀ v : Fin (T.numVertsMinusOne + 1), Fin (degBound v)) := Finset.univ
  allTheta.toList.map fun θ =>
    let θNat : Fin (T.numVertsMinusOne + 1) → ℕ := fun v => (θ v).val
    let newG := graftGraph T.graph θNat
    let newTree := graftGraph_isTree T.isTree θNat
    let newLabel : (Fin (T.numVertsMinusOne + 1) ⊕ (Σ v, Fin (θNat v))) → MvPolynomial σ ℝ :=
      Sum.elim (fun v => (expanded v).coeff (θ v).val)
        (fun _ => MvPolynomial.X ⟨s, by omega⟩)
    transportDiagNetwork newG newTree newLabel

private def packSymVars {k a b n : ℕ}
    (u : Fin a → Fin n → ℝ) (z : Fin b → Fin n → ℝ) (f : Fin k → Fin n → ℝ) :
    Fin (a + b + k) → Fin n → ℝ := fun idx =>
  if h1 : idx.val < a then u ⟨idx.val, h1⟩
  else if h2 : idx.val < a + b then z ⟨idx.val - a, by omega⟩
  else f ⟨idx.val - (a + b), by omega⟩

private lemma symElimZ_val {k s n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsSymm)
    (b : Fin (s + 1) → ℝ)
    (u : Fin (s + 1) → Fin n → ℝ)
    (z_prev : Fin s → Fin n → ℝ)
    (f : Fin k → Fin n → ℝ)
    (T : DiagTensorNetwork ((s + 1) + (s + 1) + k)) :
    let z_last : Fin n → ℝ := fun i => (∑ j : Fin n, W i j * u (Fin.last s) j) - ∑ r : Fin (s + 1), b r * u r i
    let z_all : Fin (s + 1) → Fin n → ℝ := Fin.snoc z_prev z_last
    valTree T.graph T.label W (packSymVars u z_all f) =
    ((symElimZ b T).map (fun T' => valTree T'.graph T'.label W (packSymVars u z_prev f))).sum := by
  intro z_last z_all
  dsimp only [symElimZ]
  rw [List.map_map, list_map_toList_sum]
  let σ := Fin ((s + 1) + s + k)
  let substVar : Fin ((s + 1) + (s + 1) + k) → MvPolynomial (Option σ) ℝ := fun idx =>
    if h1 : idx.val < s + 1 then
      MvPolynomial.X (some ⟨idx.val, by omega⟩)
    else if h2 : idx.val < (s + 1) + s then
      MvPolynomial.X (some ⟨idx.val, by omega⟩)
    else if h3 : idx.val = (s + 1) + s then
      MvPolynomial.X none - ∑ r : Fin (s + 1), MvPolynomial.C (b r) * MvPolynomial.X (some ⟨r.val, by omega⟩)
    else
      MvPolynomial.X (some ⟨idx.val - 1, by omega⟩)
  let expanded : Fin (T.numVertsMinusOne + 1) → Polynomial (MvPolynomial σ ℝ) := fun v =>
    MvPolynomial.optionEquivLeft ℝ σ (MvPolynomial.bind₁ substVar (T.label v))
  let degBound : Fin (T.numVertsMinusOne + 1) → ℕ := fun v => (expanded v).natDegree + 1
  have heval_subst : ∀ (v : Fin (T.numVertsMinusOne + 1)) (i : Fin n),
      MvPolynomial.eval (fun r => packSymVars u z_all f r i) (T.label v) =
      ∑ d : Fin (degBound v),
        MvPolynomial.eval (fun r => packSymVars u z_prev f r i) ((expanded v).coeff d.val) *
        (∑ j : Fin n, W i j * u (Fin.last s) j) ^ d.val := by
    intro v i
    have hcomp : MvPolynomial.eval (fun r => packSymVars u z_all f r i) (T.label v) =
        MvPolynomial.eval (Option.elim' (∑ j : Fin n, W i j * u (Fin.last s) j)
          (fun r => packSymVars u z_prev f r i)) (MvPolynomial.bind₁ substVar (T.label v)) := by
      rw [eval_bind₁']
      apply congrArg (fun φ => MvPolynomial.eval φ (T.label v))
      funext idx
      dsimp only [substVar, packSymVars]
      by_cases h1 : idx.val < s + 1
      · simp only [h1, ↓reduceDIte, MvPolynomial.eval_X, Option.elim'_some]
      · by_cases h2 : idx.val < (s + 1) + s
        · have h2' : idx.val < (s + 1) + (s + 1) := by omega
          have hlt : idx.val - (s + 1) < s := by omega
          have hsnoc : z_all ⟨idx.val - (s + 1), by omega⟩ i = z_prev ⟨idx.val - (s + 1), hlt⟩ i := by
            dsimp only [z_all]
            have : (⟨idx.val - (s + 1), by omega⟩ : Fin (s + 1)) = (⟨idx.val - (s + 1), hlt⟩ : Fin s).castSucc := rfl
            rw [this, Fin.snoc_castSucc]
          simp only [h1, h2, h2', ↓reduceDIte, MvPolynomial.eval_X, Option.elim'_some, hsnoc]
        · by_cases h3 : idx.val = (s + 1) + s
          · have h2' : idx.val < (s + 1) + (s + 1) := by omega
            have hlast : (⟨idx.val - (s + 1), by omega⟩ : Fin (s + 1)) = Fin.last s := by
              ext; dsimp [Fin.last]; omega
            have hsnoc : z_all ⟨idx.val - (s + 1), by omega⟩ i = z_last i := by
              dsimp only [z_all]; rw [hlast, Fin.snoc_last]
            simp only [h1, h2, h2', ↓reduceDIte]
            rw [hsnoc]
            simp only [h3, ↓reduceDIte, map_sub, MvPolynomial.eval_X,
              Option.elim'_none, map_sum, map_mul, MvPolynomial.eval_C, Option.elim'_some]
            dsimp only [z_last]
            congr 1
            refine Finset.sum_congr rfl fun r _ => ?_
            have hr : r.val < s + 1 := r.isLt
            simp only [hr, ↓reduceDIte]
          · have h2' : ¬ (idx.val < (s + 1) + (s + 1)) := by omega
            have hne1 : ¬ (idx.val - 1 < s + 1) := by omega
            have hne2 : ¬ (idx.val - 1 < (s + 1) + s) := by omega
            have heq_f : idx.val - ((s + 1) + (s + 1)) = (idx.val - 1) - ((s + 1) + s) := by omega
            simp only [h1, h2, h2', h3, ↓reduceDIte, MvPolynomial.eval_X, Option.elim'_some,
              hne1, hne2, heq_f]
    rw [hcomp, mvPoly_option_expand]
    rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [Function.comp_apply, valTree_transportDiagNetwork]
  have hterm : ∀ θ : (∀ v : Fin (T.numVertsMinusOne + 1), Fin (degBound v)),
      valTree (graftGraph T.graph (fun v => (θ v).val))
        (Sum.elim (fun v => (expanded v).coeff (θ v).val)
          (fun _ => MvPolynomial.X ⟨s, by omega⟩))
        W (packSymVars u z_prev f) =
      ((n : ℝ)⁻¹) * ∑ idx : Fin (T.numVertsMinusOne + 1) → Fin n,
        (∏ v : Fin (T.numVertsMinusOne + 1),
          MvPolynomial.eval (fun r => packSymVars u z_prev f r (idx v)) ((expanded v).coeff (θ v).val) *
          (∑ j : Fin n, W (idx v) j * u (Fin.last s) j) ^ (θ v).val) *
        (∏ e ∈ T.graph.edgeFinset, symEdgeEval W idx e) := by
    intro θ
    dsimp only [valTree]
    congr 1
    let θNat := fun v => (θ v).val
    let eIdx : ((Fin (T.numVertsMinusOne + 1) ⊕ (Σ v, Fin (θNat v))) → Fin n) ≃
        ((Fin (T.numVertsMinusOne + 1) → Fin n) × ((Σ v, Fin (θNat v)) → Fin n)) :=
      Equiv.sumArrowEquivProdArrow _ _ _
    rw [Fintype.sum_equiv eIdx _
      (fun p =>
        ((∏ v, MvPolynomial.eval (fun r => packSymVars u z_prev f r (p.1 v)) ((expanded v).coeff (θ v).val)) *
          ∏ e ∈ T.graph.edgeFinset, symEdgeEval W p.1 e) *
        (∏ w : (Σ v, Fin (θNat v)), W (p.1 w.1) (p.2 w) * u (Fin.last s) (p.2 w)))]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun idx _ => ?_
      dsimp only
      rw [← Finset.mul_sum,
        ← Fintype.prod_sum (fun (w : Σ v : Fin (T.numVertsMinusOne + 1), Fin (θNat v)) (j : Fin n) =>
          W (idx w.1) j * u (Fin.last s) j)]
      have hsigma : ∏ w : (Σ v : Fin (T.numVertsMinusOne + 1), Fin (θNat v)),
          ∑ j : Fin n, W (idx w.1) j * u (Fin.last s) j =
          ∏ v : Fin (T.numVertsMinusOne + 1),
            (∑ j : Fin n, W (idx v) j * u (Fin.last s) j) ^ (θ v).val := by
        rw [Fintype.prod_sigma]
        refine Finset.prod_congr rfl fun v _ => ?_
        simp [Finset.prod_const, θNat]
      rw [hsigma, Finset.prod_mul_distrib]
      ring
    · intro idxAll
      rcases graftGraph_edgeFinset T.graph θNat with ⟨hedge, hdisj⟩
      rw [Fintype.prod_sum_type, hedge, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
      simp only [embGraftOld_apply, embGraftNew_apply, Sum.elim_inl, Sum.elim_inr]
      have hleaf_q : ∏ w : (Σ v, Fin (θNat v)),
          MvPolynomial.eval (fun r => packSymVars u z_prev f r (idxAll (Sum.inr w)))
            (MvPolynomial.X ⟨s, by omega⟩) =
          ∏ w : (Σ v, Fin (θNat v)), u (Fin.last s) (idxAll (Sum.inr w)) := by
        refine Finset.prod_congr rfl fun w _ => ?_
        simp only [MvPolynomial.eval_X, packSymVars]
        have hs : s < s + 1 := Nat.lt_succ_self s
        simp [hs, Fin.last]
      have hleaf_e : ∏ w : (Σ v, Fin (θNat v)),
          symEdgeEval W idxAll s(Sum.inl w.1, Sum.inr w) =
          ∏ w : (Σ v, Fin (θNat v)), W (idxAll (Sum.inl w.1)) (idxAll (Sum.inr w)) := by
        refine Finset.prod_congr rfl fun w _ => ?_
        dsimp only [symEdgeEval, Sym2.lift_mk]
        have hsym := congrFun (congrFun hW (idxAll (Sum.inr w))) (idxAll (Sum.inl w.1))
        simp only [Matrix.transpose_apply] at hsym
        rw [hsym]; ring
      have hold_e : ∏ e ∈ T.graph.edgeFinset,
          symEdgeEval W idxAll (Sym2.map Sum.inl e) =
          ∏ e ∈ T.graph.edgeFinset, symEdgeEval W (fun v => idxAll (Sum.inl v)) e := by
        refine Finset.prod_congr rfl fun e _ => ?_
        induction e using Sym2.ind with
        | _ a b => rfl
      rw [hleaf_q, hleaf_e, hold_e]
      simp only [eIdx, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, Function.comp_def]
      rw [Finset.prod_mul_distrib]
      ring
  refine Eq.trans ?_ (Finset.sum_congr rfl fun θ _ => (hterm θ).symm)
  rw [← Finset.mul_sum, Finset.sum_comm]
  dsimp only [valTree]
  congr 1
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [heval_subst]
  exact Fintype.prod_sum (fun v (d : Fin (degBound v)) =>
    MvPolynomial.eval (fun r => packSymVars u z_prev f r (idx v)) ((expanded v).coeff d.val) *
    (∑ j : Fin n, W (idx v) j * u (Fin.last s) j) ^ d.val)

private noncomputable def symElimU {k s : ℕ}
    (uPoly : MvPolynomial (Fin (s + 1) ⊕ Fin k) ℝ)
    (T : DiagTensorNetwork ((s + 2) + (s + 1) + k)) :
    DiagTensorNetwork ((s + 1) + (s + 1) + k) :=
  let σ := Fin ((s + 1) + (s + 1) + k)
  let uPoly' : MvPolynomial σ ℝ :=
    MvPolynomial.rename (Sum.elim (fun r : Fin (s + 1) => ⟨(s + 1) + r.val, by omega⟩)
      (fun r : Fin k => ⟨(s + 1) + (s + 1) + r.val, by omega⟩)) uPoly
  let substVar : Fin ((s + 2) + (s + 1) + k) → MvPolynomial σ ℝ := fun idx =>
    if h1 : idx.val < s + 1 then MvPolynomial.X ⟨idx.val, by omega⟩
    else if h2 : idx.val = s + 1 then uPoly'
    else MvPolynomial.X ⟨idx.val - 1, by omega⟩
  { numVertsMinusOne := T.numVertsMinusOne
    graph := T.graph
    isTree := T.isTree
    label := fun v => MvPolynomial.bind₁ substVar (T.label v) }

private lemma symElimU_val {k s n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ)
    (uPoly : MvPolynomial (Fin (s + 1) ⊕ Fin k) ℝ)
    (u_prev : Fin (s + 1) → Fin n → ℝ)
    (z_prev : Fin (s + 1) → Fin n → ℝ)
    (f : Fin k → Fin n → ℝ)
    (T : DiagTensorNetwork ((s + 2) + (s + 1) + k)) :
    let u_next : Fin n → ℝ := fun i =>
      MvPolynomial.eval (Sum.elim (fun r => z_prev r i) (fun r => f r i)) uPoly
    let u_all : Fin (s + 2) → Fin n → ℝ := Fin.snoc u_prev u_next
    valTree T.graph T.label W (packSymVars u_all z_prev f) =
    valTree (symElimU uPoly T).graph (symElimU uPoly T).label W (packSymVars u_prev z_prev f) := by
  intro u_next u_all
  dsimp only [symElimU, valTree]
  congr 1
  refine Finset.sum_congr rfl fun idx _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [eval_bind₁']
  apply congrArg (fun φ => MvPolynomial.eval φ (T.label v))
  funext r
  dsimp only [packSymVars]
  by_cases h1 : r.val < s + 1
  · have hlt : r.val < s + 2 := by omega
    have hsnoc : u_all ⟨r.val, hlt⟩ (idx v) = u_prev ⟨r.val, h1⟩ (idx v) := by
      dsimp only [u_all]
      have : (⟨r.val, hlt⟩ : Fin (s + 2)) = (⟨r.val, h1⟩ : Fin (s + 1)).castSucc := rfl
      rw [this, Fin.snoc_castSucc]
    simp only [hlt, h1, ↓reduceDIte, MvPolynomial.eval_X, hsnoc]
  · by_cases h2 : r.val = s + 1
    · have hlt : r.val < s + 2 := by omega
      have hlast : (⟨r.val, hlt⟩ : Fin (s + 2)) = Fin.last (s + 1) := by
        ext; dsimp [Fin.last]; omega
      have hsnoc : u_all ⟨r.val, hlt⟩ (idx v) = u_next (idx v) := by
        dsimp only [u_all]; rw [hlast, Fin.snoc_last]
      simp only [hlt, h1, ↓reduceDIte]
      rw [hsnoc]
      simp only [h2, ↓reduceDIte, MvPolynomial.eval_rename]
      dsimp only [u_next]
      apply congrArg (fun φ => MvPolynomial.eval φ uPoly)
      funext x
      cases x with
      | inl j =>
        simp only [Function.comp_apply, Sum.elim_inl]
        have h1' : ¬ ((s + 1) + j.val < s + 1) := by omega
        have h2' : (s + 1) + j.val < (s + 1) + (s + 1) := by omega
        have heq : (s + 1) + j.val - (s + 1) = j.val := by omega
        simp only [h1', h2', ↓reduceDIte, heq]
      | inr j =>
        simp only [Function.comp_apply, Sum.elim_inr]
        have h1' : ¬ ((s + 1) + (s + 1) + j.val < s + 1) := by omega
        have h2' : ¬ ((s + 1) + (s + 1) + j.val < (s + 1) + (s + 1)) := by omega
        have heq : (s + 1) + (s + 1) + j.val - ((s + 1) + (s + 1)) = j.val := by omega
        simp only [h1', h2', ↓reduceDIte, heq]
    · have hge : ¬ (r.val < s + 2) := by omega
      have hge1 : ¬ (r.val - 1 < s + 1) := by omega
      by_cases hz : r.val < (s + 2) + (s + 1)
      · have hz1 : r.val - 1 < (s + 1) + (s + 1) := by omega
        have heq : r.val - (s + 2) = (r.val - 1) - (s + 1) := by omega
        simp only [h1, h2, hge, hz, hge1, hz1, ↓reduceDIte, MvPolynomial.eval_X, heq]
      · have hz1 : ¬ (r.val - 1 < (s + 1) + (s + 1)) := by omega
        have heq : r.val - ((s + 2) + (s + 1)) = (r.val - 1) - ((s + 1) + (s + 1)) := by omega
        simp only [h1, h2, hge, hz, hge1, hz1, ↓reduceDIte, MvPolynomial.eval_X, heq]

private lemma symReduceList {k : ℕ}
    (b : (s : ℕ) → Fin (s + 1) → ℝ)
    (uPoly : (s : ℕ) → MvPolynomial (Fin (s + 1) ⊕ Fin k) ℝ) :
    ∀ (s : ℕ) (T : DiagTensorNetwork ((s + 1) + (s + 1) + k)),
      ∃ L : List (DiagTensorNetwork (k + 1)),
        ∀ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ), W.IsSymm →
          ∀ (u₁ : Fin n → ℝ) (f : Fin k → Fin n → ℝ),
            let st := symAmpState W u₁ f b uPoly s
            valTree T.graph T.label W (packSymVars st.1 st.2 f) =
            (L.map (fun T' => valTree T'.graph T'.label W (Fin.cons u₁ f))).sum := by
  intro s
  induction s with
  | zero =>
    intro T
    let L0 := symElimZ (b 0) T
    let ren : Fin (1 + 0 + k) → Fin (k + 1) := fun r =>
      if h : r.val = 0 then 0 else ⟨r.val, by omega⟩
    let L : List (DiagTensorNetwork (k + 1)) := L0.map fun T' =>
      { numVertsMinusOne := T'.numVertsMinusOne
        graph := T'.graph
        isTree := T'.isTree
        label := fun v => MvPolynomial.rename ren (T'.label v) }
    refine ⟨L, fun n W hW u₁ f => ?_⟩
    have h0 := symElimZ_val W hW (b 0) (fun _ : Fin 1 => u₁) (Fin.elim0) f T
    have hst_eq : (symAmpState W u₁ f b uPoly 0).2 =
        Fin.snoc (Fin.elim0 : Fin 0 → Fin n → ℝ)
          (fun i => (∑ j : Fin n, W i j * u₁ j) - ∑ r : Fin 1, b 0 r * u₁ i) := by
      ext r i
      have hr : r = Fin.last 0 := Fin.ext (by simp [Fin.last])
      rw [hr, Fin.snoc_last]
      simp [symAmpState]
    have hst1 : (symAmpState W u₁ f b uPoly 0).1 = fun _ : Fin 1 => u₁ := rfl
    dsimp only
    rw [hst1, hst_eq]
    rw [h0]
    dsimp only [L, L0]
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun T' _ => ?_
    dsimp only [Function.comp_apply, valTree]
    congr 1
    refine Finset.sum_congr rfl fun idx _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [MvPolynomial.eval_rename]
    apply congrArg (fun φ => MvPolynomial.eval φ (T'.label v))
    funext r
    dsimp only [Function.comp_apply, packSymVars, ren]
    by_cases hr : r.val = 0
    · simp [hr]
    · have h1 : ¬ (r.val < 1) := by omega
      simp only [h1, hr, ↓reduceDIte]
      have hpos : 0 < r.val := by omega
      have heq : (⟨r.val, by omega⟩ : Fin (k + 1)) = (⟨r.val - 1, by omega⟩ : Fin k).succ := by
        ext; simp; omega
      rw [heq, Fin.cons_succ]
  | succ s ih =>
    intro T
    let L1 := symElimZ (b (s + 1)) T
    let L2 := L1.map (symElimU (uPoly s))
    have hlist : ∀ L' : List (DiagTensorNetwork ((s + 1) + (s + 1) + k)),
        ∃ Lout : List (DiagTensorNetwork (k + 1)),
          ∀ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ), W.IsSymm →
            ∀ (u₁ : Fin n → ℝ) (f : Fin k → Fin n → ℝ),
              let st := symAmpState W u₁ f b uPoly s
              (L'.map (fun T' => valTree T'.graph T'.label W (packSymVars st.1 st.2 f))).sum =
              (Lout.map (fun T' => valTree T'.graph T'.label W (Fin.cons u₁ f))).sum := by
      intro L'
      induction L' with
      | nil => exact ⟨[], fun _ _ _ _ _ => rfl⟩
      | cons hd tl ihtl =>
        rcases ih hd with ⟨Lhd, hhd⟩
        rcases ihtl with ⟨Ltl, htl⟩
        refine ⟨Lhd ++ Ltl, fun n W hW u₁ f => ?_⟩
        simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
        rw [hhd n W hW u₁ f, htl n W hW u₁ f]
    rcases hlist L2 with ⟨Lout, hLout⟩
    refine ⟨Lout, fun n W hW u₁ f => ?_⟩
    let prev := symAmpState W u₁ f b uPoly s
    let u_next : Fin n → ℝ := fun i =>
      MvPolynomial.eval (Sum.elim (fun r => prev.2 r i) (fun r => f r i)) (uPoly s)
    let u_all : Fin (s + 2) → Fin n → ℝ := Fin.snoc prev.1 u_next
    have h1 := symElimZ_val W hW (b (s + 1)) u_all prev.2 f T
    have hst_eq : symAmpState W u₁ f b uPoly (s + 1) =
        (u_all, Fin.snoc prev.2 (fun i => (∑ j : Fin n, W i j * u_all (Fin.last (s + 1)) j) -
          ∑ r : Fin (s + 2), b (s + 1) r * u_all r i)) := by
      simp [symAmpState, prev, u_next, u_all, Fin.snoc_last]
    rw [hst_eq]
    dsimp only
    rw [h1]
    have h2 : (L1.map (fun T' => valTree T'.graph T'.label W (packSymVars u_all prev.2 f))).sum =
        (L2.map (fun T' => valTree T'.graph T'.label W (packSymVars prev.1 prev.2 f))).sum := by
      dsimp only [L2]
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun T' _ => symElimU_val W (uPoly s) prev.1 prev.2 f T'
    rw [h2, hLout n W hW u₁ f]

private lemma mergeDiagNetworks {k : ℕ} (L : List (DiagTensorNetwork k)) :
    ∃ F : Finset (DiagTensorNetwork k),
      ∀ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin k → Fin n → ℝ),
        (L.map (fun T => valTree T.graph T.label W x)).sum =
        ∑ T ∈ F, valTree T.graph T.label W x := by
  let keyOf (T : DiagTensorNetwork k) :
      Σ m : ℕ, SimpleGraph (Fin (m + 1)) × ({v : Fin (m + 1) // v ≠ 0} → MvPolynomial (Fin k) ℝ) :=
    ⟨T.numVertsMinusOne, T.graph, fun v => T.label v.1⟩
  let keys : Finset _ := (L.map keyOf).toFinset
  have htree_of_mem : ∀ K ∈ keys, K.2.1.IsTree := by
    intro K hK
    rw [List.mem_toFinset, List.mem_map] at hK
    rcases hK with ⟨T, _, rfl⟩
    exact T.isTree
  let mkMerged (K : Σ m : ℕ, SimpleGraph (Fin (m + 1)) × ({v : Fin (m + 1) // v ≠ 0} → MvPolynomial (Fin k) ℝ))
      (hT : K.2.1.IsTree) : DiagTensorNetwork k :=
    { numVertsMinusOne := K.1
      graph := K.2.1
      isTree := hT
      label := fun v =>
        if hv : v = 0 then
          (L.filter (fun T => decide (keyOf T = K)) |>.map (fun T => T.label 0)).sum
        else K.2.2 ⟨v, hv⟩ }
  have hkey_mk : ∀ K (hT : K.2.1.IsTree), keyOf (mkMerged K hT) = K := by
    intro K hT
    cases K with
    | mk m p =>
      cases p with
      | mk G lbl =>
        dsimp only [keyOf, mkMerged]
        congr 1
        refine Prod.ext rfl ?_
        ext v
        simp [v.2]
  let F : Finset (DiagTensorNetwork k) :=
    keys.attach.image fun K => mkMerged K.1 (htree_of_mem K.1 K.2)
  refine ⟨F, fun n W x => ?_⟩
  have hlin : ∀ (K : _) (hT : K.2.1.IsTree),
      valTree (mkMerged K hT).graph (mkMerged K hT).label W x =
      ((L.filter (fun T => decide (keyOf T = K))).map (fun T => valTree T.graph T.label W x)).sum := by
    intro K hT
    cases K with
    | mk m p =>
      cases p with
      | mk G lbl =>
        let Lsub := L.filter (fun T => decide (keyOf T = ⟨m, G, lbl⟩))
        have hsum_Lsub : ∀ (Ls : List (DiagTensorNetwork k)),
            (∀ T ∈ Ls, keyOf T = ⟨m, G, lbl⟩) →
            ((Ls.map (fun T => valTree T.graph T.label W x)).sum) =
            ((n : ℝ)⁻¹) * ∑ idx : Fin (m + 1) → Fin n,
              (MvPolynomial.eval (fun r => x r (idx 0)) ((Ls.map (fun T => T.label 0)).sum)) *
              ((∏ v ∈ Finset.univ.erase (0 : Fin (m + 1)),
                MvPolynomial.eval (fun r => x r (idx v))
                  (if hv : v = 0 then 0 else lbl ⟨v, hv⟩)) *
              ∏ e ∈ G.edgeFinset, symEdgeEval W idx e) := by
          intro Ls hLs
          induction Ls with
          | nil => simp
          | cons hd tl ihtl =>
            have hhd := hLs hd (List.mem_cons_self)
            have htl := ihtl fun T hT => hLs T (List.mem_cons_of_mem hd hT)
            simp only [List.map_cons, List.sum_cons, map_add]
            rw [htl]
            cases hd with
            | mk m' G' hT' l' =>
              dsimp only [keyOf] at hhd
              rcases Sigma.mk.inj_iff.mp hhd with ⟨rfl, hheq⟩
              rcases Prod.mk.inj (eq_of_heq hheq) with ⟨rfl, hlbl⟩
              dsimp only [valTree]
              rw [← mul_add, ← Finset.sum_add_distrib]
              congr 1
              refine Finset.sum_congr rfl fun idx _ => ?_
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m' + 1)))]
              have hprod : ∏ v ∈ Finset.univ.erase (0 : Fin (m' + 1)),
                  MvPolynomial.eval (fun r => x r (idx v)) (l' v) =
                  ∏ v ∈ Finset.univ.erase (0 : Fin (m' + 1)),
                    MvPolynomial.eval (fun r => x r (idx v)) (if hv : v = 0 then 0 else lbl ⟨v, hv⟩) := by
                refine Finset.prod_congr rfl fun v hv => ?_
                have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
                have h1 := congrFun hlbl ⟨v, hv0⟩
                simp [hv0, h1]
              rw [hprod]
              ring
        rw [hsum_Lsub Lsub (fun T hT => (decide_eq_true_eq.mp (List.mem_filter.mp hT).2))]
        dsimp only [mkMerged, valTree]
        congr 1
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1)))]
        simp only [↓reduceDIte, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun v hv => ?_
        have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
        simp [hv0]
  have hsumF : ∑ T ∈ F, valTree T.graph T.label W x =
      ∑ K ∈ keys.attach, valTree (mkMerged K.1 (htree_of_mem K.1 K.2)).graph
        (mkMerged K.1 (htree_of_mem K.1 K.2)).label W x := by
    dsimp only [F]
    rw [Finset.sum_image]
    intro a _ b _ hab
    have h1 := congrArg keyOf hab
    rw [hkey_mk a.1 _, hkey_mk b.1 _] at h1
    exact Subtype.ext h1
  rw [hsumF]
  have hsum_part : ∀ (Ls : List (DiagTensorNetwork k)),
      (∀ T ∈ Ls, keyOf T ∈ keys) →
      (Ls.map (fun T => valTree T.graph T.label W x)).sum =
      ∑ K ∈ keys.attach,
        ((Ls.filter (fun T => decide (keyOf T = K.1))).map (fun T => valTree T.graph T.label W x)).sum := by
    intro Ls hLs
    induction Ls with
    | nil => simp
    | cons hd tl ihtl =>
      have hhd : keyOf hd ∈ keys := hLs hd List.mem_cons_self
      have htl := ihtl fun T hT => hLs T (List.mem_cons_of_mem hd hT)
      simp only [List.map_cons, List.sum_cons]
      rw [htl]
      have hstep : ∀ K ∈ keys.attach,
          (((hd :: tl).filter (fun T => decide (keyOf T = K.1))).map (fun T => valTree T.graph T.label W x)).sum =
          (if keyOf hd = K.1 then valTree hd.graph hd.label W x else 0) +
          ((tl.filter (fun T => decide (keyOf T = K.1))).map (fun T => valTree T.graph T.label W x)).sum := by
        intro K _
        by_cases h : keyOf hd = K.1 <;> simp [h]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single ⟨keyOf hd, hhd⟩]
      · simp
      · intro K _ hne
        have : keyOf hd ≠ K.1 := fun h => hne (Subtype.ext h.symm)
        simp [this]
      · intro hnot; exact absurd (Finset.mem_attach keys ⟨keyOf hd, hhd⟩) hnot
  rw [hsum_part L (fun T hT => List.mem_toFinset.mpr (List.mem_map_of_mem hT))]
  refine Finset.sum_congr rfl fun K _ => (hlin K.1 (htree_of_mem K.1 K.2)).symm

theorem prove_claim_3 : claim_3 := by
  intro t k ht b uPoly p
  have hteq : t - 1 + 1 = t := Nat.sub_add_cancel ht
  let varMap : Fin t ⊕ Fin t ⊕ Fin k → Fin ((t - 1 + 1) + (t - 1 + 1) + k) :=
    Sum.elim (fun r => ⟨r.val, by omega⟩)
      (Sum.elim (fun r => ⟨t + r.val, by omega⟩)
        (fun r => ⟨t + t + r.val, by omega⟩))
  let T0 : DiagTensorNetwork ((t - 1 + 1) + (t - 1 + 1) + k) :=
    { numVertsMinusOne := 0
      graph := ⊥
      isTree := by
        have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
        exact SimpleGraph.IsTree.of_subsingleton
      label := fun _ => MvPolynomial.rename varMap p }
  rcases symReduceList b uPoly (t - 1) T0 with ⟨L, hL⟩
  rcases mergeDiagNetworks L with ⟨F, hF⟩
  refine ⟨F, fun n W hW u₁ f => ?_⟩
  dsimp only
  rw [← hF n W (Fin.cons u₁ f), ← hL n W hW u₁ f]
  dsimp only [valTree]
  congr 1
  let e0 : (Fin (T0.numVertsMinusOne + 1) → Fin n) ≃ Fin n :=
    { toFun := fun idx => idx 0
      invFun := fun i _ => i
      left_inv := fun idx => by
        funext v
        exact congrArg idx (Fin.ext (by have hv : v.val < 0 + 1 := v.isLt; dsimp; omega))
      right_inv := fun _ => rfl }
  refine (Fintype.sum_equiv e0 _ _ fun idx => ?_).symm
  rw [prod_edgeFinset_eq_one_of_empty T0.graph (fun _ _ h => h), mul_one]
  dsimp only [T0, e0, Equiv.coe_fn_mk]
  rw [Fin.prod_univ_one]
  simp only [MvPolynomial.eval_rename]
  apply congrArg (fun φ => MvPolynomial.eval φ p)
  funext x
  cases x with
  | inl r =>
    simp only [Function.comp_apply, varMap, Sum.elim_inl, packSymVars]
    have h1 : r.val < t - 1 + 1 := by omega
    simp [h1, Fin.cast]
  | inr y =>
    cases y with
    | inl r =>
      simp only [Function.comp_apply, varMap, Sum.elim_inr, Sum.elim_inl, packSymVars]
      have h1 : ¬ (t + r.val < t - 1 + 1) := by omega
      have h2 : t + r.val < (t - 1 + 1) + (t - 1 + 1) := by omega
      have hsub : t + r.val - (t - 1 + 1) = r.val := by omega
      simp [h1, h2, hsub, Fin.cast]
    | inr r =>
      simp only [Function.comp_apply, varMap, Sum.elim_inr, packSymVars]
      have h1 : ¬ (t + t + r.val < t - 1 + 1) := by omega
      have h2 : ¬ (t + t + r.val < (t - 1 + 1) + (t - 1 + 1)) := by omega
      have hsub : t + t + r.val - ((t - 1 + 1) + (t - 1 + 1)) = r.val := by omega
      simp [h1, h2, hsub]

-- ============================================================
-- Proof of claim_4 (Lemma A.1)
-- ============================================================

private lemma mvPolynomial_memLp {m : ℕ} {μ : Measure (Fin m → ℝ)} [IsProbabilityMeasure μ]
    (hmom : HasFiniteMoments μ) (p : MvPolynomial (Fin m) ℝ) :
    MemLp (fun x : Fin m → ℝ => MvPolynomial.eval x p) 2 μ := by
  rcases mvPolynomial_polyBound p with ⟨d, C, hC, hbd⟩
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (mvPolynomial_continuous p).aestronglyMeasurable]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
  have hsq_le : ∀ x : Fin m → ℝ,
      |MvPolynomial.eval x p| ^ 2 ≤ 2 * C ^ 2 * (1 + (Real.sqrt m) ^ (2 * d) * ‖x‖ ^ (2 * d)) := by
    intro x
    have h1 := hbd x
    have h2 : l2Norm x ≤ Real.sqrt m * ‖x‖ := l2Norm_le_sqrt_mul_norm x
    have h3 : (l2Norm x) ^ d ≤ (Real.sqrt m * ‖x‖) ^ d := pow_le_pow_left₀ (l2Norm_nonneg x) h2 d
    have h4 : (1 + (l2Norm x) ^ d) ^ 2 ≤ 2 * (1 + ((l2Norm x) ^ d) ^ 2) := by
      nlinarith [sq_nonneg (1 - (l2Norm x) ^ d)]
    have h5 : ((l2Norm x) ^ d) ^ 2 ≤ (Real.sqrt m) ^ (2 * d) * ‖x‖ ^ (2 * d) := by
      have hle := pow_le_pow_left₀ (pow_nonneg (l2Norm_nonneg x) d) h3 2
      calc ((l2Norm x) ^ d) ^ 2 ≤ ((Real.sqrt m * ‖x‖) ^ d) ^ 2 := hle
        _ = (Real.sqrt m) ^ (2 * d) * ‖x‖ ^ (2 * d) := by rw [← pow_mul, mul_pow, mul_comm d 2]
    have hsq1 : |MvPolynomial.eval x p| ^ 2 ≤ C ^ 2 * (1 + (l2Norm x) ^ d) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2
      simpa [mul_pow] using this
    nlinarith [sq_nonneg C]
  have hint : Integrable (fun x : Fin m → ℝ => 2 * C ^ 2 * (1 + (Real.sqrt m) ^ (2 * d) * ‖x‖ ^ (2 * d))) μ :=
    ((integrable_const (1 : ℝ)).add ((hmom (2 * d)).const_mul _)).const_mul _
  have hlt : ∫⁻ x, ‖2 * C ^ 2 * (1 + (Real.sqrt m) ^ (2 * d) * ‖x‖ ^ (2 * d))‖ₑ ∂μ < ⊤ :=
    hint.2
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hlt
  have hnn : 0 ≤ 2 * C ^ 2 * (1 + (Real.sqrt m) ^ (2 * d) * ‖x‖ ^ (2 * d)) := by positivity
  rw [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal hnn]
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two]
  exact ENNReal.ofReal_le_ofReal (hsq_le x)

private lemma memLp_prod_mul {m n : ℕ} {μX : Measure (Fin m → ℝ)} {μY : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    {f : (Fin m → ℝ) → ℝ} {g : (Fin n → ℝ) → ℝ}
    (hf : MemLp f 2 μX) (hg : MemLp g 2 μY) :
    MemLp (fun z : (Fin m → ℝ) × (Fin n → ℝ) => f z.1 * g z.2) 2 (μX.prod μY) := by
  have hmeas : AEStronglyMeasurable (fun z : (Fin m → ℝ) × (Fin n → ℝ) => f z.1 * g z.2) (μX.prod μY) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
  rw [ENNReal.toReal_ofNat]
  have hprod : ∫⁻ z, ‖f z.1 * g z.2‖ₑ ^ (2 : ℝ) ∂(μX.prod μY) =
      (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μX) * (∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μY) := by
    have hae : (fun z : (Fin m → ℝ) × (Fin n → ℝ) => ‖f z.1 * g z.2‖ₑ ^ (2 : ℝ)) =
        (fun z => ‖f z.1‖ₑ ^ (2 : ℝ) * ‖g z.2‖ₑ ^ (2 : ℝ)) := by
      ext z; rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    rw [hae, lintegral_prod_mul (hf.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))
      (hg.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))]
  rw [hprod]
  have hf_lt : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μX < ⊤ := by
    have h := hf.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
      ENNReal.toReal_ofNat] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp h
  have hg_lt : ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μY < ⊤ := by
    have h := hg.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable,
      ENNReal.toReal_ofNat] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp h
  exact ENNReal.mul_lt_top hf_lt hg_lt

private lemma norm_toLp_prod_mul {m n : ℕ} {μX : Measure (Fin m → ℝ)} {μY : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    {f : (Fin m → ℝ) → ℝ} {g : (Fin n → ℝ) → ℝ}
    (hf : MemLp f 2 μX) (hg : MemLp g 2 μY) :
    ‖(memLp_prod_mul hf hg).toLp (fun z : (Fin m → ℝ) × (Fin n → ℝ) => f z.1 * g z.2)‖ =
    ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have hmeas : AEStronglyMeasurable (fun z : (Fin m → ℝ) × (Fin n → ℝ) => f z.1 * g z.2) (μX.prod μY) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  rw [Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  have hprod : ∫⁻ z, ‖f z.1 * g z.2‖ₑ ^ (2 : ℝ) ∂(μX.prod μY) =
      (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μX) * (∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μY) := by
    have hae : (fun z : (Fin m → ℝ) × (Fin n → ℝ) => ‖f z.1 * g z.2‖ₑ ^ (2 : ℝ)) =
        (fun z => ‖f z.1‖ₑ ^ (2 : ℝ) * ‖g z.2‖ₑ ^ (2 : ℝ)) := by
      ext z; rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    rw [hae, lintegral_prod_mul (hf.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))
      (hg.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))]
  rw [ENNReal.toReal_ofNat, hprod, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.toReal_mul]

theorem prove_claim_4 : claim_4 := by
  intro m n μX μY _ _ hmomX hmomY hdenseX hdenseY
  let P : Set (Lp ℝ 2 (μX.prod μY)) :=
    { f | ∃ p : MvPolynomial (Fin m ⊕ Fin n) ℝ,
        ∀ᵐ z ∂(μX.prod μY), f z = MvPolynomial.eval (Sum.elim z.1 z.2) p }
  have hP_zero : (0 : Lp ℝ 2 (μX.prod μY)) ∈ P := by
    refine ⟨0, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 (μX.prod μY)] with z hz
    rw [hz]; simp
  have hP_add : ∀ {f g}, f ∈ P → g ∈ P → f + g ∈ P := by
    rintro f g ⟨pf, hpf⟩ ⟨pg, hpg⟩
    refine ⟨pf + pg, ?_⟩
    filter_upwards [Lp.coeFn_add f g, hpf, hpg] with z hadd hf hg
    rw [hadd, Pi.add_apply, hf, hg, map_add]
  have hP_smul : ∀ (c : ℝ) {f}, f ∈ P → c • f ∈ P := by
    rintro c f ⟨pf, hpf⟩
    refine ⟨MvPolynomial.C c * pf, ?_⟩
    filter_upwards [Lp.coeFn_smul c f, hpf] with z hsmul hf
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hf, map_mul, MvPolynomial.eval_C]
  have hcl_zero : (0 : Lp ℝ 2 (μX.prod μY)) ∈ closure P := subset_closure hP_zero
  have hcl_add : ∀ {f g}, f ∈ closure P → g ∈ closure P → f + g ∈ closure P := by
    intro f g hf hg
    have h := image_closure_subset_closure_image continuous_add (s := P ×ˢ P)
    have hmem : (f, g) ∈ closure (P ×ˢ P) := by rw [closure_prod_eq]; exact ⟨hf, hg⟩
    have hsub : (fun p : Lp ℝ 2 (μX.prod μY) × Lp ℝ 2 (μX.prod μY) => p.1 + p.2) '' (P ×ˢ P) ⊆ P := by
      rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact hP_add ha hb
    exact closure_mono hsub (h ⟨(f, g), hmem, rfl⟩)
  have hcl_smul : ∀ (c : ℝ) {f}, f ∈ closure P → c • f ∈ closure P := by
    intro c f hf
    have h := image_closure_subset_closure_image (continuous_const_smul c) (s := P)
    have hsub : (fun a : Lp ℝ 2 (μX.prod μY) => c • a) '' P ⊆ P := by
      rintro _ ⟨a, ha, rfl⟩; exact hP_smul c ha
    exact closure_mono hsub (h ⟨f, hf, rfl⟩)
  have hcl_sub : ∀ {f g}, f ∈ closure P → g ∈ closure P → f - g ∈ closure P := by
    intro f g hf hg
    rw [sub_eq_add_neg, ← neg_one_smul ℝ g]
    exact hcl_add hf (hcl_smul (-1) hg)
  have hrect : ∀ (A : Set (Fin m → ℝ)) (B : Set (Fin n → ℝ))
      (hA : MeasurableSet A) (hB : MeasurableSet B),
      indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℝ) ∈ closure P := by
    intro A B hA hB
    rw [Metric.mem_closure_iff]
    intro ε hε
    let chiA := indicatorConstLp 2 hA (measure_ne_top μX A) (1 : ℝ)
    let chiB := indicatorConstLp 2 hB (measure_ne_top μY B) (1 : ℝ)
    rcases Metric.mem_closure_iff.mp (hdenseX chiA) (ε / 2) (by linarith) with
      ⟨fA, ⟨pA, hpA_ae⟩, hfA_dist⟩
    have hpA_mem : MemLp (fun x => MvPolynomial.eval x pA) 2 μX := mvPolynomial_memLp hmomX pA
    have hfA_eq : fA = hpA_mem.toLp (fun x => MvPolynomial.eval x pA) := by
      apply Lp.ext
      filter_upwards [hpA_ae, hpA_mem.coeFn_toLp] with x h1 h2
      rw [h1, h2]
    let M_A : ℝ := ‖hpA_mem.toLp (fun x => MvPolynomial.eval x pA)‖ + 1
    have hMA_pos : 0 < M_A := by positivity
    rcases Metric.mem_closure_iff.mp (hdenseY chiB) (ε / (2 * M_A)) (by positivity) with
      ⟨fB, ⟨pB, hpB_ae⟩, hfB_dist⟩
    have hpB_mem : MemLp (fun y => MvPolynomial.eval y pB) 2 μY := mvPolynomial_memLp hmomY pB
    have hfB_eq : fB = hpB_mem.toLp (fun y => MvPolynomial.eval y pB) := by
      apply Lp.ext
      filter_upwards [hpB_ae, hpB_mem.coeFn_toLp] with y h1 h2
      rw [h1, h2]
    let pAB : MvPolynomial (Fin m ⊕ Fin n) ℝ :=
      MvPolynomial.rename Sum.inl pA * MvPolynomial.rename Sum.inr pB
    have hpAB_mem : MemLp (fun z : (Fin m → ℝ) × (Fin n → ℝ) =>
        MvPolynomial.eval z.1 pA * MvPolynomial.eval z.2 pB) 2 (μX.prod μY) :=
      memLp_prod_mul hpA_mem hpB_mem
    let fAB : Lp ℝ 2 (μX.prod μY) := hpAB_mem.toLp _
    refine ⟨fAB, ⟨pAB, ?_⟩, ?_⟩
    · filter_upwards [hpAB_mem.coeFn_toLp] with z hz
      dsimp only [fAB]
      rw [hz]
      simp [pAB, MvPolynomial.eval_rename]
    · have hchiA_mem : MemLp (A.indicator fun _ => (1 : ℝ)) 2 μX :=
        memLp_indicator_const 2 hA.nullMeasurableSet 1 (Or.inr (measure_ne_top μX A))
      have hchiB_mem : MemLp (B.indicator fun _ => (1 : ℝ)) 2 μY :=
        memLp_indicator_const 2 hB.nullMeasurableSet 1 (Or.inr (measure_ne_top μY B))
      have hdiff1_mem : MemLp (fun x => A.indicator (fun _ => (1 : ℝ)) x - MvPolynomial.eval x pA) 2 μX :=
        hchiA_mem.sub hpA_mem
      have hdiff2_mem : MemLp (fun y => B.indicator (fun _ => (1 : ℝ)) y - MvPolynomial.eval y pB) 2 μY :=
        hchiB_mem.sub hpB_mem
      have hterm1_mem := memLp_prod_mul hdiff1_mem hchiB_mem
      have hterm2_mem := memLp_prod_mul hpA_mem hdiff2_mem
      have hdecomp : indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℝ) - fAB =
          hterm1_mem.toLp _ + hterm2_mem.toLp _ := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub (indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℝ)) fAB,
          indicatorConstLp_coeFn (p := 2) (hs := hA.prod hB) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
          hpAB_mem.coeFn_toLp,
          Lp.coeFn_add (hterm1_mem.toLp _) (hterm2_mem.toLp _),
          hterm1_mem.coeFn_toLp, hterm2_mem.coeFn_toLp] with z hsub hind hfab hadd ht1 ht2
        rw [hsub, Pi.sub_apply, hind, hadd, Pi.add_apply, ht1, ht2]
        have hfab' : fAB z = MvPolynomial.eval z.1 pA * MvPolynomial.eval z.2 pB := hfab
        rw [hfab']
        have hind_prod : (A ×ˢ B).indicator (fun _ => (1 : ℝ)) z =
            A.indicator (fun _ => (1 : ℝ)) z.1 * B.indicator (fun _ => (1 : ℝ)) z.2 := by
          by_cases hzA : z.1 ∈ A <;> by_cases hzB : z.2 ∈ B <;> simp [hzA, hzB]
        rw [hind_prod]
        ring
      rw [dist_eq_norm, hdecomp]
      have htri := norm_add_le (hterm1_mem.toLp _) (hterm2_mem.toLp _)
      rw [norm_toLp_prod_mul hdiff1_mem hchiB_mem, norm_toLp_prod_mul hpA_mem hdiff2_mem] at htri
      have hn1 : ‖hdiff1_mem.toLp (fun x => A.indicator (fun _ => (1 : ℝ)) x - MvPolynomial.eval x pA)‖ = dist chiA fA := by
        rw [dist_eq_norm, hfA_eq]
        have heq : hdiff1_mem.toLp (fun x => A.indicator (fun _ => (1 : ℝ)) x - MvPolynomial.eval x pA) =
            chiA - hpA_mem.toLp (fun x => MvPolynomial.eval x pA) := by
          apply Lp.ext
          filter_upwards [hdiff1_mem.coeFn_toLp, Lp.coeFn_sub chiA (hpA_mem.toLp _),
            indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := measure_ne_top μX A) (c := (1 : ℝ)),
            hpA_mem.coeFn_toLp] with x h1 h2 h3 h4
          rw [h1, h2, Pi.sub_apply, h3, h4]
        rw [heq]
      have hn2 : ‖hdiff2_mem.toLp (fun y => B.indicator (fun _ => (1 : ℝ)) y - MvPolynomial.eval y pB)‖ = dist chiB fB := by
        rw [dist_eq_norm, hfB_eq]
        have heq : hdiff2_mem.toLp (fun y => B.indicator (fun _ => (1 : ℝ)) y - MvPolynomial.eval y pB) =
            chiB - hpB_mem.toLp (fun y => MvPolynomial.eval y pB) := by
          apply Lp.ext
          filter_upwards [hdiff2_mem.coeFn_toLp, Lp.coeFn_sub chiB (hpB_mem.toLp _),
            indicatorConstLp_coeFn (p := 2) (hs := hB) (hμs := measure_ne_top μY B) (c := (1 : ℝ)),
            hpB_mem.coeFn_toLp] with y h1 h2 h3 h4
          rw [h1, h2, Pi.sub_apply, h3, h4]
        rw [heq]
      have hchiB_norm : ‖hchiB_mem.toLp _‖ ≤ 1 := by
        have heq : hchiB_mem.toLp _ = chiB := by
          apply Lp.ext
          filter_upwards [hchiB_mem.coeFn_toLp,
            indicatorConstLp_coeFn (p := 2) (hs := hB) (hμs := measure_ne_top μY B) (c := (1 : ℝ))] with y h1 h2
          rw [h1, h2]
        rw [heq, norm_indicatorConstLp (by norm_num) (by norm_num)]
        simp only [norm_one, one_mul, ENNReal.toReal_ofNat]
        have hle1 : μY.real B ≤ 1 := by
          simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μY) (s := B))
        exact Real.rpow_le_one ENNReal.toReal_nonneg hle1 (by norm_num)
      rw [hn1, hn2] at htri
      have h1_lt : dist chiA fA * ‖hchiB_mem.toLp _‖ < ε / 2 := by
        calc dist chiA fA * ‖hchiB_mem.toLp _‖
            ≤ dist chiA fA * 1 := mul_le_mul_of_nonneg_left hchiB_norm dist_nonneg
          _ = dist chiA fA := mul_one _
          _ < ε / 2 := hfA_dist
      have h2_lt : ‖hpA_mem.toLp _‖ * dist chiB fB < ε / 2 := by
        have hle : ‖hpA_mem.toLp _‖ * dist chiB fB ≤ M_A * dist chiB fB :=
          mul_le_mul_of_nonneg_right (by linarith : ‖hpA_mem.toLp _‖ ≤ M_A) dist_nonneg
        have hlt : M_A * dist chiB fB < M_A * (ε / (2 * M_A)) :=
          mul_lt_mul_of_pos_left hfB_dist hMA_pos
        have heq : M_A * (ε / (2 * M_A)) = ε / 2 := by field_simp [hMA_pos.ne']
        linarith
      linarith
  have hall_ind : ∀ (E : Set ((Fin m → ℝ) × (Fin n → ℝ))) (hE : MeasurableSet E),
      indicatorConstLp 2 hE (measure_ne_top _ _) (1 : ℝ) ∈ closure P := by
    let s := Set.image2 (· ×ˢ ·) {A : Set (Fin m → ℝ) | MeasurableSet A}
      {B : Set (Fin n → ℝ) | MeasurableSet B}
    have hpi : IsPiSystem s := IsPiSystem.prod
      (fun _ h1 _ h2 _ => Set.mem_ofPred.mpr (h1.inter h2))
      (fun _ h1 _ h2 _ => Set.mem_ofPred.mpr (h1.inter h2))
    refine MeasurableSpace.induction_on_inter generateFrom_prod.symm hpi ?_ ?_ ?_ ?_
    · have hz : indicatorConstLp (μ := μX.prod μY) 2 MeasurableSet.empty (measure_ne_top _ _) (1 : ℝ) = 0 :=
        indicatorConstLp_empty
      rw [hz]; exact hcl_zero
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      exact hrect A B hA hB
    · intro E hE hEin
      have huniv : indicatorConstLp (μ := μX.prod μY) 2 MeasurableSet.univ (measure_ne_top _ _) (1 : ℝ) ∈ closure P := by
        have heq : (Set.univ : Set ((Fin m → ℝ) × (Fin n → ℝ))) = Set.univ ×ˢ Set.univ := by simp
        convert hrect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ using 2
      have hcompl : indicatorConstLp (μ := μX.prod μY) 2 hE.compl (measure_ne_top _ _) (1 : ℝ) =
          indicatorConstLp 2 MeasurableSet.univ (measure_ne_top _ _) (1 : ℝ) -
          indicatorConstLp 2 hE (measure_ne_top _ _) (1 : ℝ) := by
        apply Lp.ext
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hE.compl) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
          Lp.coeFn_sub (indicatorConstLp (μ := μX.prod μY) 2 MeasurableSet.univ (measure_ne_top _ _) (1 : ℝ))
            (indicatorConstLp 2 hE (measure_ne_top _ _) (1 : ℝ)),
          indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with z h1 h2 h3 h4
        rw [h1, h2, Pi.sub_apply, h3, h4]
        by_cases hz : z ∈ E <;> simp [hz]
      rw [hcompl]
      exact hcl_sub huniv hEin
    · intro f hdisj hfm hf_in
      let S_N : ℕ → Set ((Fin m → ℝ) × (Fin n → ℝ)) := fun N => ⋃ k ∈ Finset.range N, f k
      let U : Set ((Fin m → ℝ) × (Fin n → ℝ)) := ⋃ k, f k
      have hSN_meas : ∀ N, MeasurableSet (S_N N) := fun N =>
        Finset.measurableSet_biUnion _ fun k _ => hfm k
      have hSN_in : ∀ N, indicatorConstLp (μ := μX.prod μY) 2 (hSN_meas N) (measure_ne_top _ _) (1 : ℝ) ∈ closure P := by
        intro N
        have hsum : indicatorConstLp (μ := μX.prod μY) 2 (hSN_meas N) (measure_ne_top _ _) (1 : ℝ) =
            ∑ k ∈ Finset.range N, indicatorConstLp 2 (hfm k) (measure_ne_top _ _) (1 : ℝ) := by
          induction N with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty]
            apply Lp.ext
            filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hSN_meas 0) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
              Lp.coeFn_zero ℝ 2 (μX.prod μY)] with z h1 h2
            rw [h1, h2]; simp [S_N]
          | succ N ihN =>
            rw [Finset.sum_range_succ, ← ihN]
            apply Lp.ext
            filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hSN_meas (N + 1)) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
              Lp.coeFn_add (indicatorConstLp (μ := μX.prod μY) 2 (hSN_meas N) (measure_ne_top _ _) (1 : ℝ))
                (indicatorConstLp 2 (hfm N) (measure_ne_top _ _) (1 : ℝ)),
              indicatorConstLp_coeFn (p := 2) (hs := hSN_meas N) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
              indicatorConstLp_coeFn (p := 2) (hs := hfm N) (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with z h1 h2 h3 h4
            rw [h1, h2, Pi.add_apply, h3, h4]
            have hstep : S_N (N + 1) = S_N N ∪ f N := by
              ext w; simp [S_N, Finset.mem_range, le_iff_lt_or_eq, or_comm]
            have hdj : Disjoint (S_N N) (f N) := by
              rw [Set.disjoint_left]
              intro w hw1 hw2
              simp only [S_N, Set.mem_iUnion, Finset.mem_range] at hw1
              rcases hw1 with ⟨k, hk, hwk⟩
              exact Set.disjoint_left.mp (hdisj (Nat.ne_of_lt hk)) hwk hw2
            rw [hstep, Set.indicator_union_of_disjoint hdj]
        rw [hsum]
        have hfin_cl : ∀ s' : Finset ℕ, (∑ k ∈ s', indicatorConstLp (μ := μX.prod μY) 2 (hfm k) (measure_ne_top _ _) (1 : ℝ)) ∈ closure P := by
          intro s'
          induction s' using Finset.cons_induction with
          | empty => simpa using hcl_zero
          | cons a s' ha ihs =>
            rw [Finset.sum_cons]
            exact hcl_add (hf_in a) ihs
        exact hfin_cl (Finset.range N)
      have htend : Tendsto (fun N => indicatorConstLp (μ := μX.prod μY) 2 (hSN_meas N) (measure_ne_top _ _) (1 : ℝ))
          atTop (nhds (indicatorConstLp 2 (MeasurableSet.iUnion hfm) (measure_ne_top _ _) (1 : ℝ))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hnorm_eq : ∀ N,
            ‖indicatorConstLp (μ := μX.prod μY) 2 (hSN_meas N) (measure_ne_top _ _) (1 : ℝ) -
             indicatorConstLp 2 (MeasurableSet.iUnion hfm) (measure_ne_top _ _) (1 : ℝ)‖ =
            ((μX.prod μY).real (U \ S_N N)) ^ ((1 : ℝ) / 2) := by
          intro N
          have hsub_eq : indicatorConstLp (μ := μX.prod μY) 2 (hSN_meas N) (measure_ne_top _ _) (1 : ℝ) -
              indicatorConstLp 2 (MeasurableSet.iUnion hfm) (measure_ne_top _ _) (1 : ℝ) =
              -(indicatorConstLp 2 ((MeasurableSet.iUnion hfm).diff (hSN_meas N)) (measure_ne_top _ _) (1 : ℝ)) := by
            apply Lp.ext
            filter_upwards [Lp.coeFn_sub (indicatorConstLp (μ := μX.prod μY) 2 (hSN_meas N) (measure_ne_top _ _) (1 : ℝ))
                (indicatorConstLp 2 (MeasurableSet.iUnion hfm) (measure_ne_top _ _) (1 : ℝ)),
              indicatorConstLp_coeFn (p := 2) (hs := hSN_meas N) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
              indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.iUnion hfm) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
              Lp.coeFn_neg (indicatorConstLp (μ := μX.prod μY) 2 ((MeasurableSet.iUnion hfm).diff (hSN_meas N)) (measure_ne_top _ _) (1 : ℝ)),
              indicatorConstLp_coeFn (p := 2) (hs := (MeasurableSet.iUnion hfm).diff (hSN_meas N)) (hμs := measure_ne_top _ _) (c := (1 : ℝ))]
              with z h1 h2 h3 h4 h5
            rw [h1, Pi.sub_apply, h2, h3, h4, Pi.neg_apply, h5]
            have hsubU : S_N N ⊆ U := by
              intro w hw
              simp only [S_N, Set.mem_iUnion, Finset.mem_range] at hw
              rcases hw with ⟨k, _, hwk⟩
              exact Set.mem_iUnion.mpr ⟨k, hwk⟩
            by_cases h1' : z ∈ S_N N
            · have h2' : z ∈ U := hsubU h1'
              simp [U, h1', h2']
            · by_cases h2' : z ∈ U
              · simp [U, h1', h2']
              · simp [U, h1', h2']
          rw [hsub_eq, norm_neg, norm_indicatorConstLp (by norm_num) (by norm_num)]
          simp [U, ENNReal.toReal_ofNat]
        simp_rw [hnorm_eq]
        have htail_zero : Tendsto (fun N => (μX.prod μY) (U \ S_N N)) atTop (nhds 0) := by
          have hanti : Antitone (fun N => U \ S_N N) := by
            intro a b hab w hw
            refine ⟨hw.1, fun hb => hw.2 ?_⟩
            simp only [S_N, Set.mem_iUnion, Finset.mem_range] at hb ⊢
            rcases hb with ⟨k, hk, hwk⟩
            exact ⟨k, lt_of_lt_of_le hk hab, hwk⟩
          have hinter : (⋂ N, U \ S_N N) = ∅ := by
            ext w; simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
            intro hw
            rcases Set.mem_iUnion.mp (hw 0).1 with ⟨k, hwk⟩
            exact (hw (k + 1)).2 (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self k), hwk⟩⟩)
          have hlim := tendsto_measure_iInter_atTop (μ := μX.prod μY)
            (fun N => ((MeasurableSet.iUnion hfm).diff (hSN_meas N)).nullMeasurableSet)
            hanti ⟨0, measure_ne_top _ _⟩
          simpa [Function.comp_def, U, hinter] using hlim
        have hreal_zero : Tendsto (fun N => (μX.prod μY).real (U \ S_N N)) atTop (nhds 0) := by
          simpa [Function.comp_def, Measure.real, ENNReal.toReal_zero] using
            (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htail_zero
        have hrpow := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp hreal_zero
        simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0)] using hrpow
      exact isClosed_closure.mem_of_tendsto htend (Eventually.of_forall hSN_in)
  have hsimple_sub : (Lp.simpleFunc ℝ 2 (μX.prod μY) : Set (Lp ℝ 2 (μX.prod μY))) ⊆ closure P := by
    intro f hf
    let fs : Lp.simpleFunc ℝ 2 (μX.prod μY) := ⟨f, hf⟩
    change (fs : Lp ℝ 2 (μX.prod μY)) ∈ closure P
    induction fs using Lp.simpleFunc.induction (p := 2) (by norm_num) (by norm_num) with
    | @indicatorConst c s hs hμs =>
      have heq : ((Lp.simpleFunc.indicatorConst 2 hs hμs.ne c : Lp.simpleFunc ℝ 2 (μX.prod μY)) :
          Lp ℝ 2 (μX.prod μY)) = c • indicatorConstLp 2 hs hμs.ne (1 : ℝ) := by
        rw [Lp.simpleFunc.coe_indicatorConst]
        apply Lp.ext
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c),
          Lp.coeFn_smul c (indicatorConstLp 2 hs hμs.ne (1 : ℝ)),
          indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := (1 : ℝ))] with z h1 h2 h3
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        by_cases hz : z ∈ s <;> simp [hz]
      rw [heq]
      exact hcl_smul c (hall_ind s hs)
    | add _ _ _ ihf ihg =>
      exact hcl_add ihf ihg
  have hcl_univ : closure P = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro f
    have hsf := Lp.simpleFunc.dense (E := ℝ) (p := 2) (μ := μX.prod μY) (by norm_num) f
    exact closure_minimal hsimple_sub isClosed_closure hsf
  intro f
  rw [hcl_univ]
  exact Set.mem_univ f

end Audit.A3039
