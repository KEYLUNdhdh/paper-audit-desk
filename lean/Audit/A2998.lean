import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

set_option autoImplicit false

namespace Audit.A2998

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {S A : Type} [MeasurableSpace S] [MeasurableSpace A]

structure ProcessLaw (S A : Type) [MeasurableSpace S] [MeasurableSpace A] where
  initial : Measure S
  init_prob : IsProbabilityMeasure initial
  move : ℕ → Kernel (S × A) S
  markov : ∀ t, IsMarkovKernel (move t)

structure Decision (S A : Type) [MeasurableSpace S] [MeasurableSpace A] where
  act : ℕ → Kernel S A
  markov : ∀ t, IsMarkovKernel (act t)

noncomputable def states (M : ProcessLaw S A) (p : Decision S A) : ℕ → Measure S
  | 0 => M.initial
  | t+1 => M.move t ∘ₘ (states M p t ⊗ₘ p.act t)

theorem states_prob (M : ProcessLaw S A) (p : Decision S A) (t : ℕ) :
    IsProbabilityMeasure (states M p t) := by
  induction t with
  | zero => exact M.init_prob
  | succ t ih =>
    let : IsMarkovKernel (M.move t) := M.markov t
    let : IsMarkovKernel (p.act t) := p.markov t
    rw [states]
    infer_instance

def Boxed (f : S → ℝ) (B : ℝ) : Prop :=
  StronglyMeasurable f ∧ ∀ s, 0 ≤ f s ∧ f s ≤ B

theorem Boxed.int {f : S → ℝ} {B : ℝ} (b : Boxed f B) (μ : Measure S)
    [IsFiniteMeasure μ] : Integrable f μ := by
  apply Integrable.of_bound b.1.aestronglyMeasurable B
  exact Filter.Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs, abs_of_nonneg (b.2 s).1]
    exact (b.2 s).2

theorem Boxed.mean {f : S → ℝ} {B : ℝ} (b : Boxed f B) (μ : Measure S)
    [IsProbabilityMeasure μ] : 0 ≤ ∫ s, f s ∂μ ∧ (∫ s, f s ∂μ) ≤ B := by
  refine ⟨integral_nonneg (fun s => (b.2 s).1), ?_⟩
  calc
    _ ≤ ∫ _s, B ∂μ := integral_mono (b.int μ) (integrable_const _) (fun s => (b.2 s).2)
    _ = B := by simp

noncomputable def observe (p : Decision S A) (t : ℕ) (g : S × A → ℝ) (s : S) : ℝ :=
  ∫ a, g (s,a) ∂p.act t s

noncomputable def future (M : ProcessLaw S A) (t : ℕ) (f : S → ℝ) (z : S × A) : ℝ :=
  ∫ s, f s ∂M.move t z

theorem Boxed.slice {g : S × A → ℝ} {B : ℝ} (b : Boxed g B) (s : S) :
    Boxed (fun a => g (s,a)) B :=
  ⟨b.1.comp_measurable (measurable_const.prodMk measurable_id), fun a => b.2 (s,a)⟩

theorem Boxed.obs {g : S × A → ℝ} {B : ℝ} (b : Boxed g B) (p : Decision S A) (t : ℕ) :
    Boxed (observe p t g) B := by
  let : IsMarkovKernel (p.act t) := p.markov t
  exact ⟨b.1.integral_kernel_prod_right', fun s => (b.slice s).mean _⟩

theorem Boxed.next {f : S → ℝ} {B : ℝ} (b : Boxed f B) (M : ProcessLaw S A) (t : ℕ) :
    Boxed (future M t f) B := by
  let : IsMarkovKernel (M.move t) := M.markov t
  exact ⟨b.1.integral_kernel, fun z => b.mean _⟩

theorem stepMean (M : ProcessLaw S A) (p : Decision S A) (t : ℕ)
    {f : S → ℝ} {B : ℝ} (b : Boxed f B) :
    (∫ s, f s ∂states M p (t+1)) =
    ∫ s, observe p t (future M t f) s ∂states M p t := by
  let : IsMarkovKernel (p.act t) := p.markov t
  let : IsMarkovKernel (M.move t) := M.markov t
  let : IsProbabilityMeasure (states M p t) := states_prob M p t
  let μ := states M p t ⊗ₘ p.act t
  have h : Integrable f (M.move t ∘ₘ μ) := b.int _
  rw [Measure.comp_eq_comp_const_apply] at h
  have e := Kernel.integral_comp h
  rw [← Measure.comp_eq_comp_const_apply, Kernel.const_apply] at e
  exact e.trans (Measure.integral_compProd ((b.next M t).int μ))

noncomputable def average (T : ℕ) (x : ℕ → ℝ) : ℝ :=
  (∑ t ∈ Finset.range T, x t) / T

noncomputable def risk (M : ProcessLaw S A) (T : ℕ) (p : Decision S A)
    (loss : ℕ → S → ℝ) : ℝ :=
  average T fun t => ∫ s, loss t s ∂states M p t

noncomputable def bill (M : ProcessLaw S A) (C : S × A → ℝ) (T : ℕ)
    (p : Decision S A) : ℝ :=
  ∑ t ∈ Finset.range T, ∫ s, observe p t C s ∂states M p t

noncomputable def value (M : ProcessLaw S A) (C : S × A → ℝ) (p : Decision S A) :
    ℕ → ℕ → S → ℝ
  | 0, _ => fun _ => 0
  | n+1, t => observe p t (C + future M t (value M C p n (t+1)))

noncomputable def actionValue (M : ProcessLaw S A) (C : S × A → ℝ)
    (p : Decision S A) (T t : ℕ) : S × A → ℝ :=
  C + future M t (value M C p (T - (t+1)) (t+1))

theorem Boxed.plus {f g : S → ℝ} {L B : ℝ} (hf : Boxed f L) (hg : Boxed g B) :
    Boxed (f+g) (L+B) :=
  ⟨hf.1.add hg.1, fun s => ⟨add_nonneg (hf.2 s).1 (hg.2 s).1,
    add_le_add (hf.2 s).2 (hg.2 s).2⟩⟩

theorem valueBounds (M : ProcessLaw S A) {C : S × A → ℝ} (hc : Boxed C 1)
    (p : Decision S A) (n t : ℕ) : Boxed (value M C p n t) n := by
  induction n generalizing t with
  | zero => exact ⟨stronglyMeasurable_const, fun _ => by simp [value]⟩
  | succ n ih =>
    rw [value, Nat.cast_succ, add_comm (n : ℝ)]
    exact (hc.plus ((ih (t+1)).next M t)).obs p t

theorem actionBounds (M : ProcessLaw S A) {C : S × A → ℝ} (hc : Boxed C 1)
    (p : Decision S A) {T t : ℕ} (ht : t < T) :
    Boxed (actionValue M C p T t) T := by
  have b := hc.plus ((valueBounds M hc p (T-(t+1)) (t+1)).next M t)
  refine ⟨b.1, fun z => ⟨(b.2 z).1, (b.2 z).2.trans ?_⟩⟩
  exact_mod_cast (show 1 + (T - (t+1)) ≤ T by omega)

theorem average_mul {T : ℕ} (hT : 0 < T) (x : ℕ → ℝ) :
    (T : ℝ) * average T x = ∑ t ∈ Finset.range T, x t := by
  unfold average
  exact mul_div_cancel₀ _ (by positivity : (T : ℝ) ≠ 0)

theorem splitStep (M : ProcessLaw S A) (p : Decision S A) (t : ℕ)
    {C : S × A → ℝ} (hc : Boxed C 1) {f : S → ℝ} {B : ℝ} (b : Boxed f B) :
    (∫ s, observe p t (C + future M t f) s ∂states M p t) =
    (∫ s, observe p t C s ∂states M p t) + ∫ s, f s ∂states M p (t+1) := by
  let : IsMarkovKernel (p.act t) := p.markov t
  let : IsProbabilityMeasure (states M p t) := states_prob M p t
  have d := b.next M t
  rw [stepMean M p t b, ← integral_add ((hc.obs p t).int _) ((d.obs p t).int _)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s =>
    integral_add ((hc.slice s).int _) ((d.slice s).int _)

noncomputable def advantage (M : ProcessLaw S A) (C : S × A → ℝ) (T : ℕ)
    (p q : Decision S A) (t : ℕ) (s : S) : ℝ :=
  observe p t (actionValue M C q T t) s - observe q t (actionValue M C q T t) s

theorem telescoping (M : ProcessLaw S A) {C : S × A → ℝ} (hc : Boxed C 1) (T : ℕ)
    (p q : Decision S A) :
    (∑ t ∈ Finset.range T, ∫ s, advantage M C T p q t s ∂states M p t) =
    bill M C T p - ∫ s, value M C q T 0 s ∂M.initial := by
  let F := fun t => ∫ s, value M C q (T-t) t s ∂states M p t
  have hF : F T = 0 := by simp [F, value]
  have h0 : F 0 = ∫ s, value M C q T 0 s ∂M.initial := by simp [F, states]
  calc
    _ = ∑ t ∈ Finset.range T, ((∫ s, observe p t C s ∂states M p t) +
        (F (t+1) - F t)) := by
      apply Finset.sum_congr rfl
      intro t ht
      have lt := Finset.mem_range.mp ht
      let : IsProbabilityMeasure (states M p t) := states_prob M p t
      have b := actionBounds M hc q lt
      have eq : observe q t (actionValue M C q T t) = value M C q (T-t) t := by
        rw [show T-t = T-(t+1)+1 by omega, value]
        rfl
      unfold advantage
      rw [integral_sub ((b.obs p t).int _) ((b.obs q t).int _), eq]
      unfold actionValue
      rw [splitStep M p t hc (valueBounds M hc q _ _), add_sub_assoc]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_range_sub, hF, h0, zero_sub, ← sub_eq_add_neg]; rfl

theorem compareBill (M : ProcessLaw S A) {C : S × A → ℝ} (hc : Boxed C 1)
    {T : ℕ} (hT : 0 < T) (p q : Decision S A) (σ u : ℝ) (loss : ℕ → S → ℝ)
    (hi : ∀ t < T, Integrable (loss t) (states M p t))
    (h : ∀ t < T, ∀ᵐ s ∂states M p t, σ * advantage M C T p q t s ≤ u * loss t s) :
    σ * (bill M C T p - bill M C T q) ≤ u * T * risk M T p loss := by
  have hq := telescoping M hc T q q
  simp only [advantage, sub_self, integral_zero, Finset.sum_const_zero] at hq
  rw [sub_eq_zero.mp hq.symm, ← telescoping M hc T p q, mul_assoc, risk, average_mul hT,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro t ht
  have lt := Finset.mem_range.mp ht
  let : IsProbabilityMeasure (states M p t) := states_prob M p t
  have b := actionBounds M hc q lt
  have bi : Integrable (advantage M C T p q t) (states M p t) :=
    ((b.obs p t).int _).sub ((b.obs q t).int _)
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_mono_ae (bi.const_mul _) ((hi t lt).const_mul _) (h t lt)

open scoped Classical

noncomputable def mistake (z : A × A) : ℝ := if z.2 = z.1 then 0 else 1

theorem mistakeBounds [MeasurableEq A] : Boxed (mistake (A := A)) 1 := by
  refine ⟨(Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst)
    measurable_const measurable_const).stronglyMeasurable, ?_⟩
  intro z
  unfold mistake
  split <;> simp

noncomputable def errorProb (p : Decision S A) (t : ℕ) (s : S) (label : A) : ℝ :=
  ∫ a, mistake (label,a) ∂p.act t s

noncomputable def disagree (p e : Decision S A) (t : ℕ) (s : S) : ℝ :=
  ∫ b, errorProb p t s b ∂e.act t s

theorem labelGap [MeasurableEq A] (p : Decision S A) (t : ℕ) (s : S) (b : A)
    {g : S × A → ℝ} {B : ℝ} (bg : Boxed g B)
    (u : ℝ) (h : ∀ a, g (s,a) - g (s,b) ≤ u) :
    observe p t g s - g (s,b) ≤ u * errorProb p t s b := by
  let : IsMarkovKernel (p.act t) := p.markov t
  have i := (bg.slice s).int (p.act t s)
  have j := (mistakeBounds.slice b).int (p.act t s)
  have h' : (∫ a, g (s,a) - g (s,b) ∂p.act t s) ≤
      ∫ a, u * mistake (b,a) ∂p.act t s := by
    refine integral_mono (i.sub (integrable_const _)) (j.const_mul _) ?_
    intro a
    change g (s,a) - g (s,b) ≤ u * (if a = b then 0 else 1)
    split
    · subst a; simp
    · simpa using h a
  rw [integral_sub i (integrable_const _), integral_const_mul] at h'
  simpa [observe, errorProb] using h'

/-- Theorem 2.1. Independent draws from the two policies at a given state. -/
def claim_1 : Prop :=
  ∀ (S A : Type) [MeasurableSpace S] [MeasurableSpace A] [MeasurableEq A]
    (M : ProcessLaw S A) (p e : Decision S A) (C : S × A → ℝ)
    (T : ℕ) (loss : ℕ → S → ℝ) (ε : ℝ),
    0 < T → Boxed C 1 →
    (∀ t < T, ∀ s, disagree p e t s ≤ loss t s) →
    (∀ t < T, Integrable (loss t) (states M e t)) →
    risk M T e loss = ε → bill M C T p ≤ bill M C T e + (T : ℝ)^2 * ε

theorem prove_claim_1 : claim_1 := by
  intro S A _ _ _ M p e C T loss ε hT hc h hi he
  have bound : ∀ t < T, ∀ᵐ s ∂states M e t,
      (-1 : ℝ) * advantage M C T e p t s ≤ T * loss t s := by
    intro t ht
    apply Filter.Eventually.of_forall
    intro s
    let : IsMarkovKernel (p.act t) := p.markov t
    let : IsMarkovKernel (e.act t) := e.markov t
    let g := actionValue M C p T t
    have bg : Boxed g T := actionBounds M hc p ht
    have b : Boxed (errorProb p t s) 1 := by
      refine ⟨(mistakeBounds (A := A)).1.integral_prod_right', fun a => (mistakeBounds.slice a).mean _⟩
    have i := (bg.slice s).int (e.act t s)
    have k : (∫ a, observe p t g s - g (s,a) ∂e.act t s) ≤
        ∫ a, (T : ℝ) * errorProb p t s a ∂e.act t s := by
      apply integral_mono ((integrable_const _).sub i) ((b.int _).const_mul _)
      intro a
      exact labelGap p t s a bg T fun x =>
        (sub_le_self _ (bg.2 (s,a)).1).trans (bg.2 (s,x)).2
    rw [integral_sub (integrable_const _) i, integral_const_mul] at k
    simp only [integral_const, probReal_univ, one_smul] at k
    rw [neg_one_mul, advantage, neg_sub]
    exact k.trans (mul_le_mul_of_nonneg_left (h t ht s) (by positivity))
  have H := compareBill M hc hT e p (-1) T loss hi bound
  rw [he, ← pow_two] at H
  linarith

/-- Theorem 2.2. Both policies are arbitrary action kernels. -/
def claim_2 : Prop :=
  ∀ (S A : Type) [MeasurableSpace S] [MeasurableSpace A] [MeasurableEq A]
    (M : ProcessLaw S A) (p e : Decision S A) (C : S × A → ℝ)
    (T : ℕ) (loss : ℕ → S → ℝ) (ε u : ℝ),
    0 < T → Boxed C 1 →
    (∀ t < T, ∀ s, disagree p e t s ≤ loss t s) →
    (∀ t < T, Integrable (loss t) (states M p t)) →
    risk M T p loss = ε →
    (∀ t < T, ∀ᵐ s ∂states M p t, ∀ a,
      actionValue M C e T t (s,a) - observe e t (actionValue M C e T t) s ≤ u) →
    bill M C T p ≤ bill M C T e + u * T * ε

noncomputable def fairAction : Measure Bool :=
  ENNReal.ofReal (1/2) • Measure.dirac true + ENNReal.ofReal (1/2) • Measure.dirac false

theorem fairProb : IsProbabilityMeasure fairAction := by
  constructor
  simp only [fairAction, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem fairMean (g : Bool → ℝ) :
    (∫ a, g a ∂fairAction) = (1/2) * g true + (1/2) * g false := by
  have h (a : Bool) := (integrable_dirac (f := g) (a := a) (by finiteness)).smul_measure
    (ENNReal.ofReal_ne_top (r := 1/2))
  rw [fairAction, integral_add_measure (h true) (h false), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num)]
  rfl

noncomputable def oneState : ProcessLaw Unit Bool where
  initial := Measure.dirac ()
  init_prob := by infer_instance
  move _ := Kernel.const _ (Measure.dirac ())
  markov _ := by infer_instance

noncomputable def alwaysTrue : Decision Unit Bool where
  act _ := Kernel.const _ (Measure.dirac true)
  markov _ := by infer_instance

noncomputable def coinExpert : Decision Unit Bool where
  act _ := Kernel.const _ fairAction
  markov _ := by
    let : IsProbabilityMeasure fairAction := fairProb
    infer_instance

noncomputable def trueCost (z : Unit × Bool) : ℝ := if z.2 then 1 else 0

theorem refute_claim_2 : ¬ claim_2 := by
  intro H
  have hc : Boxed trueCost 1 := by
    refine ⟨(measurable_of_countable _).stronglyMeasurable, fun z => ?_⟩
    unfold trueCost
    split <;> simp
  have hx : ∀ t < 1, ∀ s, disagree alwaysTrue coinExpert t s ≤ (1:ℝ)/2 := by
    intro t _ s
    simp [disagree, coinExpert, fairMean, errorProb, alwaysTrue, mistake]
  have hq : actionValue oneState trueCost coinExpert 1 0 = trueCost := by
    funext z
    simp [actionValue, future, value]
  have hu : ∀ t < 1, ∀ᵐ s ∂states oneState alwaysTrue t, ∀ a,
      actionValue oneState trueCost coinExpert 1 t (s,a) -
        observe coinExpert t (actionValue oneState trueCost coinExpert 1 t) s ≤ (1:ℝ)/2 := by
    intro t ht
    have ht0 : t = 0 := by omega
    subst t
    rw [hq]
    apply Filter.Eventually.of_forall
    intro s a
    cases a <;> norm_num [observe, coinExpert, fairMean, trueCost]
  have r := H Unit Bool oneState alwaysTrue coinExpert trueCost 1 (fun _ _ => 1/2)
    (1/2) (1/2) (by decide) hc hx (by
      intro t _
      let : IsProbabilityMeasure (states oneState alwaysTrue t) := states_prob _ _ _
      exact integrable_const _) (by simp [risk, average, states, oneState]) hu
  norm_num [bill, states, oneState, observe, alwaysTrue, coinExpert, fairMean, trueCost] at r

def Mixed (m e p : Decision S A) (β : ℝ) : Prop :=
  0 ≤ β ∧ β ≤ 1 ∧ ∀ t s, m.act t s =
    ENNReal.ofReal β • e.act t s + ENNReal.ofReal (1-β) • p.act t s

theorem mixedStep (M : ProcessLaw S A) {m e p : Decision S A} {β : ℝ}
    (hm : Mixed m e p β) (t : ℕ) {f : S → ℝ} {B : ℝ} (b : Boxed f B) :
    (∫ s, f s ∂states M m (t+1)) =
    β * (∫ s, observe e t (future M t f) s ∂states M m t) +
    (1-β) * (∫ s, observe p t (future M t f) s ∂states M m t) := by
  let : IsProbabilityMeasure (states M m t) := states_prob M m t
  let : IsMarkovKernel (e.act t) := e.markov t
  let : IsMarkovKernel (p.act t) := p.markov t
  have d := b.next M t
  rw [stepMean M m t b, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (((d.obs e t).int _).const_mul _) (((d.obs p t).int _).const_mul _)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  unfold observe
  have h1 := (d.slice s).int (e.act t s)
  have h2 := (d.slice s).int (p.act t s)
  rw [hm.2.2 t s, integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
    (h2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hm.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hm.2.1)]
  rfl

theorem meanDiff {x y B : ℝ} (h : 0 ≤ x ∧ x ≤ B) (k : 0 ≤ y ∧ y ≤ B) :
    |x - y| ≤ B := abs_le.mpr ⟨by linarith [h.1,k.2], by linarith [h.2,k.1]⟩

theorem visitDiff (M : ProcessLaw S A) {m e p : Decision S A} {β : ℝ}
    (hm : Mixed m e p β) (t : ℕ) {f : S → ℝ} {B : ℝ} (b : Boxed f B) :
    |(∫ s, f s ∂states M m t) - (∫ s, f s ∂states M p t)| ≤
       (1 - (1-β)^t) * B := by
  induction t generalizing f with
  | zero => simp [states]
  | succ t ih =>
    let : IsProbabilityMeasure (states M m t) := states_prob M m t
    let : IsProbabilityMeasure (states M p t) := states_prob M p t
    have d := b.next M t
    let x := ∫ s, observe e t (future M t f) s ∂states M m t
    let y := ∫ s, observe p t (future M t f) s ∂states M m t
    let z := ∫ s, observe p t (future M t f) s ∂states M p t
    have a : |x-z| ≤ B := meanDiff ((d.obs e t).mean _) ((d.obs p t).mean _)
    have c : |y-z| ≤ (1 - (1-β)^t) * B := ih (d.obs p t)
    have hn := sub_nonneg.mpr hm.2.1
    rw [mixedStep M hm t b, stepMean M p t b]
    calc
      |β * x + (1-β) * y - z| = |β * (x-z) + (1-β) * (y-z)| := by congr 1; ring
      _ ≤ |β * (x-z)| + |(1-β) * (y-z)| := abs_add_le _ _
      _ ≤ β * B + (1-β) * ((1 - (1-β)^t) * B) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hm.1, abs_of_nonneg hn]
        exact add_le_add (mul_le_mul_of_nonneg_left a hm.1) (mul_le_mul_of_nonneg_left c hn)
      _ = _ := by rw [pow_succ]; ring

theorem visitBound (M : ProcessLaw S A) {m e p : Decision S A} {β : ℝ}
    (hm : Mixed m e p β) {t T : ℕ} (ht : t < T)
    {f : S → ℝ} {B : ℝ} (hB : 0 ≤ B) (b : Boxed f B) :
    |(∫ s, f s ∂states M m t) - (∫ s, f s ∂states M p t)| ≤
      min 1 (T * β) * B := by
  refine (visitDiff M hm t b).trans (mul_le_mul_of_nonneg_right (le_min ?_ ?_) hB)
  · exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr hm.2.1) _)
  · have bern := one_add_mul_le_pow (show -2 ≤ -β by linarith [hm.2.1]) t
    rw [← sub_eq_add_neg] at bern
    have h : (t : ℝ) ≤ T := by exact_mod_cast ht.le
    linarith [mul_le_mul_of_nonneg_right h hm.1]

theorem average_le {N : ℕ} (hN : 0 < N) {x y : ℕ → ℝ} {a : ℝ}
    (h : ∀ i < N, x i ≤ y i + a) : average N x ≤ average N y + a := by
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < N)
  rw [mul_add, average_mul hN, average_mul hN]
  have H := Finset.sum_le_sum (s := Finset.range N) fun i hi => h i (Finset.mem_range.mp hi)
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using H

noncomputable def stateL1 (M : ProcessLaw S A) (T : ℕ) (m p : Decision S A) : ℝ :=
  2 * sSup {r : ℝ | ∃ f : S → ℝ, Boxed f 1 ∧
    r = |risk M T m (fun _ => f) - risk M T p (fun _ => f)|}

/-- Lemma 4.1. Twice the supremum over measurable tests with values in [0,1]. -/
def claim_3 : Prop :=
  ∀ (S A : Type) [MeasurableSpace S] [MeasurableSpace A]
    (M : ProcessLaw S A) (T : ℕ) (m e p : Decision S A) (β : ℝ),
    0 < T → Mixed m e p β → stateL1 M T m p ≤ 2 * T * β

theorem prove_claim_3 : claim_3 := by
  intro S A _ _ M T m e p β hT hm
  unfold stateL1
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply csSup_le
  · exact ⟨_, fun _ => 0, ⟨stronglyMeasurable_const, fun _ => by simp⟩, rfl⟩
  rintro _ ⟨f, b, rfl⟩
  have h (t : ℕ) (ht : t < T) := abs_le.mp
    ((visitBound M hm ht zero_le_one b).trans (by simp :
      min 1 (T * β) * (1:ℝ) ≤ T * β))
  apply abs_le.mpr
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact average_le hT fun t ht => by linarith [(h t ht).1]
  · rw [sub_le_iff_le_add']
    exact average_le hT fun t ht => by linarith [(h t ht).2]

def Schedule (T N n : ℕ) (β : ℕ → ℝ) : Prop :=
  n ≤ N ∧ (∀ i j, i ≤ j → j < N → β j ≤ β i) ∧
    ∀ i < N, (i < n ↔ 1 < T * β i)

noncomputable def penalty (T N n : ℕ) (β : ℕ → ℝ) (L : ℝ) : ℝ :=
  2 * L / N * ((n : ℝ) + T * ∑ i ∈ Finset.Ico n N, β i)

def Rollouts (M : ProcessLaw S A) (T N : ℕ) (P : Set (Decision S A))
    (e : Decision S A) (p m : ℕ → Decision S A) (β : ℕ → ℝ)
    (loss : Decision S A → ℕ → S → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ (∀ q ∈ P, ∀ t < T, StronglyMeasurable (loss q t) ∧ ∀ s, 0 ≤ loss q t s) ∧
    ∀ i < N, p i ∈ P ∧ Mixed (m i) e (p i) (β i) ∧
      ∀ t < T, ∀ᵐ s ∂states M (p i) t, loss (p i) t s ≤ L

noncomputable def clipped (loss : ℕ → S → ℝ) (L : ℝ) (t : ℕ) (s : S) : ℝ :=
  min (loss t s) L

theorem clippedBox {loss : ℕ → S → ℝ} {L : ℝ} {t : ℕ} (hL : 0 ≤ L)
    (h : StronglyMeasurable (loss t) ∧ ∀ s, 0 ≤ loss t s) : Boxed (clipped loss L t) L :=
  ⟨(h.1.measurable.min measurable_const).stronglyMeasurable, fun s => ⟨le_min (h.2 s) hL, min_le_right _ _⟩⟩

theorem shiftRisk (M : ProcessLaw S A) {T : ℕ} (hT : 0 < T)
    {m e p : Decision S A} {β L : ℝ} (h : Mixed m e p β) (hL : 0 ≤ L)
    (loss : ℕ → S → ℝ) (b : ∀ t < T, StronglyMeasurable (loss t) ∧ ∀ s, 0 ≤ loss t s)
    (ho : ∀ t < T, ∀ᵐ s ∂states M p t, loss t s ≤ L) :
    risk M T p loss ≤ risk M T m (clipped loss L) + 2 * L * min 1 (T * β) := by
  apply average_le hT
  intro t ht
  have eq : (∫ s, loss t s ∂states M p t) = ∫ s, clipped loss L t s ∂states M p t := by
    exact integral_congr_ae ((ho t ht).mono fun s hs => (min_eq_left hs).symm)
  have d := visitBound M h ht hL (clippedBox hL (b t ht))
  rw [eq]
  linarith [abs_le.mp d |>.1, abs_nonneg ((∫ s, clipped loss L t s ∂states M m t) -
    (∫ s, clipped loss L t s ∂states M p t))]

theorem sumPrice {T N n : ℕ} {β : ℕ → ℝ} (hs : Schedule T N n β) (L : ℝ) :
    (∑ i ∈ Finset.range N, 2 * L * min 1 (T * β i)) / N = penalty T N n β L := by
  have eq : (∑ i ∈ Finset.range N, min 1 (T * β i)) =
      (n : ℝ) + T * ∑ i ∈ Finset.Ico n N, β i := by
    rw [← Finset.sum_range_add_sum_Ico _ hs.1, Finset.mul_sum]
    congr 1
    · calc
        _ = ∑ _i ∈ Finset.range n, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have h := Finset.mem_range.mp hi
          exact min_eq_left ((hs.2.2 i (h.trans_le hs.1)).mp h).le
        _ = _ := by simp
    · refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨il,iu⟩ := Finset.mem_Ico.mp hi
      exact min_eq_right (not_lt.mp fun hl => (not_lt.mpr il) ((hs.2.2 i iu).mpr hl))
  rw [← Finset.mul_sum, eq, penalty]
  ring

theorem selectPolicy {N : ℕ} (hN : 0 < N) (x y a : ℕ → ℝ)
    (h : ∀ i < N, x i ≤ y i + a i) :
    ∃ i < N, x i ≤ average N y + average N a := by
  by_contra! hn
  have hl := Finset.sum_lt_sum_of_nonempty (show (Finset.range N).Nonempty from ⟨0, Finset.mem_range.mpr hN⟩)
    fun i hi => (hn i (Finset.mem_range.mp hi)).trans_le (h i (Finset.mem_range.mp hi))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add, average_mul hN,
    average_mul hN, Finset.sum_add_distrib] at hl
  exact (lt_irrefl _ hl)

noncomputable def training (M : ProcessLaw S A) (T N : ℕ) (m : ℕ → Decision S A)
    (loss : Decision S A → ℕ → S → ℝ) (q : Decision S A) : ℝ :=
  average N fun i => risk M T (m i) (loss q)

/-- Theorem 4.1. Population losses and regret on the mixed state laws. -/
def claim_4 : Prop :=
  ∀ (S A : Type) [MeasurableSpace S] [MeasurableSpace A] (M : ProcessLaw S A)
    (T N n : ℕ) (P : Set (Decision S A)) (e : Decision S A)
    (p m : ℕ → Decision S A) (β : ℕ → ℝ) (loss : Decision S A → ℕ → S → ℝ)
    (L ε γ : ℝ),
    0 < T → 0 < N → Schedule T N n β → Rollouts M T N P e p m β loss L →
    (∀ i < N, ∀ q ∈ P, ∀ t < T, Integrable (loss q t) (states M (m i) t)) →
    IsLeast (training M T N m loss '' P) ε →
    average N (fun i => risk M T (m i) (loss (p i))) - ε ≤ γ →
    ∃ i < N, risk M T (p i) (loss (p i)) ≤ ε + γ + penalty T N n β L

theorem prove_claim_4 : claim_4 := by
  intro S A _ _ M T N n P e p m β loss L ε γ hT hN hs hr hi _ hreg
  obtain ⟨i, h, hb⟩ := selectPolicy hN
    (fun i => risk M T (p i) (loss (p i))) (fun i => risk M T (m i) (loss (p i)))
    (fun i => 2 * L * min 1 (T * β i)) (by
      intro i h
      obtain ⟨hp,hm,ho⟩ := hr.2.2 i h
      have hl := hr.2.1 _ hp
      apply (shiftRisk M hT hm hr.1 _ hl ho).trans
      apply add_le_add_left
      have le : risk M T (m i) (clipped (loss (p i)) L) ≤ risk M T (m i) (loss (p i)) + 0 := by
        apply average_le hT
        intro t ht
        let : IsProbabilityMeasure (states M (m i) t) := states_prob _ _ _
        rw [add_zero]
        exact integral_mono ((clippedBox hr.1 (hl t ht)).int _) (hi i h _ hp t ht)
          (fun s => min_le_left _ _)
      exact le.trans_eq (add_zero _))
  refine ⟨i, h, hb.trans ?_⟩
  change _ + ((∑ j ∈ Finset.range N, 2 * L * min 1 (T * β j)) / N) ≤ _
  rw [sumPrice hs]
  linarith

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

noncomputable def walkSum (Y : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, Y j ω

theorem chordExp {x L : ℝ} (hL : 0 < L) (hx : |x| ≤ L) (u : ℝ) :
    Real.exp (u*x) ≤ Real.exp ((u*L)^2/2) +
      ((Real.exp (u*L) - Real.exp (-(u*L))) / (2*L)) * x := by
  have ha : 0 ≤ (L+x)/(2*L) := div_nonneg (by linarith [(abs_le.mp hx).1]) (by positivity)
  have hb : 0 ≤ (L-x)/(2*L) := div_nonneg (by linarith [(abs_le.mp hx).2]) (by positivity)
  have h := convexOn_exp.2 (Set.mem_univ (u*L)) (Set.mem_univ (-(u*L))) ha hb
    (by field_simp; ring)
  simp only [smul_eq_mul] at h
  rw [show (L+x)/(2*L)*(u*L) + (L-x)/(2*L)*(-(u*L)) = u*x by field_simp; ring] at h
  apply h.trans
  apply le_trans _ (add_le_add_left (Real.cosh_le_exp_half_sq (u*L))
    (((Real.exp (u*L) - Real.exp (-(u*L))) / (2*L)) * x))
  rw [Real.cosh_eq]
  apply le_of_eq
  field_simp
  ring

def CenteredSteps (μ : Measure Ω) (F : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → ℝ) (K : ℕ) (L : ℝ) : Prop :=
  Monotone F ∧ (∀ k, F k ≤ mΩ) ∧
  ∀ k < K, Measurable[F (k+1)] (Y k) ∧ (∀ ω, |Y k ω| ≤ L) ∧
    ∀ H : Ω → ℝ, Measurable[F k] H → (∃ B, ∀ ω, 0 ≤ H ω ∧ H ω ≤ B) →
      (∫ ω, H ω * Y k ω ∂μ) = 0

noncomputable def weightExp (Y : ℕ → Ω → ℝ) (k : ℕ) (u : ℝ) (ω : Ω) :=
  Real.exp (u * walkSum Y k ω)

theorem weightBound {μ : Measure Ω} {F : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → ℝ} {K : ℕ} {L : ℝ} (h : CenteredSteps μ F Y K L)
    {k : ℕ} (hk : k ≤ K) {u : ℝ} (hu : 0 ≤ u) :
    Measurable[F k] (weightExp Y k u) ∧ Boxed (weightExp Y k u) (Real.exp (u*(k*L))) := by
  have a : Measurable[F k] (walkSum Y k) := by
    refine Finset.measurable_fun_sum _ fun j hj => ?_
    have lt := Finset.mem_range.mp hj
    exact (h.2.2 j (lt.trans_le hk)).1.mono (h.1 (show j+1 ≤ k from lt)) le_rfl
  have b : Measurable[F k] (weightExp Y k u) := (measurable_const.mul a).exp
  refine ⟨b, (b.mono (h.2.1 k) le_rfl).stronglyMeasurable, fun ω => ⟨(Real.exp_pos _).le, ?_⟩⟩
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hu
  have d := Finset.sum_le_sum (s := Finset.range k) fun j hj =>
    (le_abs_self _).trans ((h.2.2 j ((Finset.mem_range.mp hj).trans_le hk)).2.1 ω)
  simpa [walkSum] using d

theorem expMoment {μ : Measure Ω} [IsProbabilityMeasure μ] {F : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → ℝ} {K : ℕ} {L : ℝ} (hL : 0 < L) (h : CenteredSteps μ F Y K L)
    {k : ℕ} (hk : k ≤ K) {u : ℝ} (hu : 0 ≤ u) :
    (∫ ω, weightExp Y k u ω ∂μ) ≤ Real.exp (k * ((u*L)^2/2)) := by
  induction k with
  | zero => simp [weightExp, walkSum]
  | succ k ih =>
    let H := weightExp Y k u
    let R := Real.exp (u * (k * L))
    let c := Real.exp ((u*L)^2/2)
    let d := (Real.exp (u*L) - Real.exp (-(u*L))) / (2*L)
    have lt : k < K := hk
    obtain ⟨hm,hb⟩ := weightBound h lt.le hu
    obtain ⟨hy,habs,hz⟩ := h.2.2 k lt
    have h0 := hz H hm ⟨R, hb.2⟩
    have hi : Integrable (fun ω => H ω * Y k ω) μ := by
      apply Integrable.of_bound (hb.1.measurable.mul
        (hy.mono (h.2.1 _) le_rfl)).aestronglyMeasurable (R*L)
      apply Filter.Eventually.of_forall
      intro ω
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg (hb.2 ω).1]
      exact mul_le_mul (hb.2 ω).2 (habs ω) (abs_nonneg _) (Real.exp_pos _).le
    calc
      _ ≤ ∫ ω, c * H ω + d * (H ω * Y k ω) ∂μ := by
        apply integral_mono ((weightBound h hk hu).2.int _)
          (((hb.int _).const_mul _).add (hi.const_mul _))
        intro ω
        change Real.exp (u * (∑ j ∈ Finset.range (k+1), Y j ω)) ≤ _
        rw [Finset.sum_range_succ, mul_add, Real.exp_add]
        have z : H ω * Real.exp (u * Y k ω) ≤ H ω * (c + d * Y k ω) :=
          mul_le_mul_of_nonneg_left (chordExp hL (habs ω) u) (hb.2 ω).1
        apply z.trans_eq
        change _ = c * H ω + d * (H ω * Y k ω)
        ring
      _ = c * (∫ ω, H ω ∂μ) := by
        rw [integral_add ((hb.int _).const_mul _) (hi.const_mul _),
          integral_const_mul, integral_const_mul, h0, mul_zero, add_zero]
      _ ≤ c * Real.exp (k * ((u*L)^2/2)) :=
        mul_le_mul_of_nonneg_left (ih lt.le) (Real.exp_pos _).le
      _ = _ := by unfold c; rw [← Real.exp_add, Nat.cast_succ]; congr 1; ring

noncomputable def radius (L δ : ℝ) (K : ℕ) : ℝ :=
  L * Real.sqrt (2 * Real.log (1/δ) / K)

theorem tailEvent {μ : Measure Ω} [IsProbabilityMeasure μ] {F : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → ℝ} {K : ℕ} {L δ : ℝ} (hK : 0 < K) (hL : 0 ≤ L)
    (hδ : 0 < δ) (hd : δ < 1) (h : CenteredSteps μ F Y K L) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - δ ≤ μ.real G ∧ ∀ ω ∈ G, average K (fun k => Y k ω) ≤ radius L δ K := by
  rcases hL.eq_or_lt with hl|hl
  · subst L
    refine ⟨Set.univ, MeasurableSet.univ, by simp [hδ.le], fun ω _ => ?_⟩
    have H : (∑ j ∈ Finset.range K, Y j ω) = 0 := by
      exact Finset.sum_eq_zero fun j hj => abs_nonpos_iff.mp ((h.2.2 j (Finset.mem_range.mp hj)).2.1 ω)
    simp [average, H, radius]
  have k0 : (0:ℝ) < K := by positivity
  have lg := Real.log_pos ((one_lt_div hδ).mpr hd)
  let r := Real.sqrt (2 * Real.log (1/δ) / K)
  have rp : 0 < r := by unfold r; positivity
  have sq : (K:ℝ) * r^2 = 2 * Real.log (1/δ) := by
    unfold r
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ k0.ne']
  let u := r/L
  have hu : 0 < u := div_pos rp hl
  let b := u * ((K:ℝ) * (L*r))
  have be : b = (K:ℝ) * r^2 := by unfold b u; field_simp
  have eq : Real.exp (K * ((u*L)^2/2)) = Real.exp b * δ := by
    rw [show u*L = r by unfold u; field_simp, be]
    conv_rhs => rw [← Real.exp_log hδ, ← Real.exp_add]
    congr 1
    rw [one_div, Real.log_inv] at sq
    linarith
  let E := {ω | Real.exp b ≤ weightExp Y K u ω}
  have wb := (weightBound h le_rfl hu.le).2
  have pr : μ.real E ≤ δ := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos b)
    exact (mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω => (wb.2 ω).1) (wb.int μ) _).trans
        ((expMoment hl h le_rfl hu.le).trans_eq eq)
  have hm : MeasurableSet E := measurableSet_le measurable_const wb.1.measurable
  refine ⟨Eᶜ, hm.compl, ?_, fun ω hω => ?_⟩
  · rw [measureReal_compl hm, probReal_univ]
    linarith
  · have hx : weightExp Y K u ω < Real.exp b := lt_of_not_ge hω
    have hy := lt_of_mul_lt_mul_left (Real.exp_lt_exp.mp hx) hu.le
    change walkSum Y K ω / K ≤ L * r
    rw [div_le_iff₀ k0, mul_comm]
    exact hy.le

noncomputable def trajectory (T : ℕ) (path : ℕ → S) (f : ℕ → S → ℝ) : ℝ :=
  average T fun t => f t (path t)

noncomputable def batch (T r : ℕ) (D : ℕ → ℕ → S) (i : ℕ) (f : ℕ → S → ℝ) : ℝ :=
  average r fun j => trajectory T (D (i*r+j)) f

noncomputable def fit (T N r : ℕ) (D : ℕ → ℕ → S)
    (loss : Decision S A → ℕ → S → ℝ) (q : Decision S A) : ℝ :=
  average N fun i => batch T r D i (loss q)

def PastTest (F : MeasurableSpace Ω) (T : ℕ) (g : Ω → ℕ → S → ℝ) : Prop :=
  ∀ t < T, Measurable[F.prod (inferInstance : MeasurableSpace S)]
    (fun z : Ω × S => g z.1 t z.2)

def SampleLaw (μ : Measure Ω) (F : ℕ → MeasurableSpace Ω) (M : ProcessLaw S A)
    (T N r : ℕ) (D : Ω → ℕ → ℕ → S) (m : Ω → ℕ → Decision S A) : Prop :=
  Monotone F ∧ (∀ k, F k ≤ mΩ) ∧
  ∀ k < N*r, ∀ g : Ω → ℕ → S → ℝ, PastTest (F k) T g →
    (∃ B, ∀ ω, ∀ t < T, Boxed (g ω t) B) →
    Measurable[F k] (fun ω => risk M T (m ω (k/r)) (g ω)) ∧
    Measurable[F (k+1)] (fun ω => trajectory T (D ω k) (g ω)) ∧
    ∀ H : Ω → ℝ, Measurable[F k] H → (∃ B, ∀ ω, 0 ≤ H ω ∧ H ω ≤ B) →
      (∫ ω, H ω * (risk M T (m ω (k/r)) (g ω) - trajectory T (D ω k) (g ω)) ∂μ) = 0

theorem avgBox {T : ℕ} (hT : 0 < T) {f : ℕ → ℝ} {L : ℝ}
    (b : ∀ t < T, 0 ≤ f t ∧ f t ≤ L) : 0 ≤ average T f ∧ average T f ≤ L := by
  have z : average T (fun _ => 0) = 0 := by simp [average]
  constructor
  · apply div_nonneg (Finset.sum_nonneg fun t ht => (b t (Finset.mem_range.mp ht)).1)
      (by positivity)
  · simpa only [z, zero_add] using
      (average_le hT (x := f) (y := fun _ => 0) (a := L)
        fun t ht => by simpa using (b t ht).2)

theorem trajNoise {T : ℕ} (hT : 0 < T) (M : ProcessLaw S A) (m : Decision S A)
    (path : ℕ → S) {f : ℕ → S → ℝ} {L : ℝ} (b : ∀ t < T, Boxed (f t) L) :
    |risk M T m f - trajectory T path f| ≤ L := by
  apply meanDiff
  · refine avgBox hT fun t ht => ?_
    let : IsProbabilityMeasure (states M m t) := states_prob M m t
    exact (b t ht).mean _
  · exact avgBox hT fun t ht => (b t ht).2 (path t)

noncomputable def noise (M : ProcessLaw S A) (T r : ℕ) (D : Ω → ℕ → ℕ → S)
    (p m : Ω → ℕ → Decision S A) (loss : Decision S A → ℕ → S → ℝ)
    (L : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  risk M T (m ω (k/r)) (clipped (loss (p ω (k/r))) L) -
    trajectory T (D ω k) (clipped (loss (p ω (k/r))) L)

theorem centeredNoise {μ : Measure Ω} {F : ℕ → MeasurableSpace Ω}
    {M : ProcessLaw S A} {T N r : ℕ} {D : Ω → ℕ → ℕ → S}
    {p m : Ω → ℕ → Decision S A} {loss : Decision S A → ℕ → S → ℝ}
    {L : ℝ} {P : Set (Decision S A)} {e : Decision S A} {β : ℕ → ℝ}
    (hT : 0 < T) (hr : 0 < r)
    (h : ∀ ω, Rollouts M T N P e (p ω) (m ω) β loss L)
    (hD : SampleLaw μ F M T N r D m)
    (hp : ∀ k < N*r, PastTest (F k) T (fun ω => loss (p ω (k/r)))) :
    CenteredSteps μ F (noise M T r D p m loss L) (N*r) L := by
  refine ⟨hD.1, hD.2.1, fun k hk => ?_⟩
  let g := fun ω => clipped (loss (p ω (k/r))) L
  have bg : ∀ ω, ∀ t < T, Boxed (g ω t) L := by
    intro ω t ht
    have hi := (Nat.div_lt_iff_lt_mul hr).mpr hk
    exact clippedBox (h ω).1 ((h ω).2.1 _ ((h ω).2.2 (k/r) hi).1 t ht)
  have mg : PastTest (F k) T g := fun t ht => (hp k hk t ht).min measurable_const
  obtain ⟨a,b,c⟩ := hD.2.2 k hk g mg ⟨L,bg⟩
  exact ⟨(a.mono (hD.1 (Nat.le_succ k)) le_rfl).sub b,
    fun ω => trajNoise hT M _ _ (bg ω), c⟩

theorem avgBlocks (N r : ℕ) (x : ℕ → ℝ) :
    average (N*r) x = average N (fun i => average r (fun j => x (i*r+j))) := by
  have eq : (∑ k ∈ Finset.range (N*r), x k) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range r, x (i*r+j) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  unfold average
  rw [eq, ← Finset.sum_div, Nat.cast_mul]
  ring

theorem avgSub (N : ℕ) (x y : ℕ → ℝ) :
    average N (fun i => x i - y i) = average N x - average N y := by
  simp only [average, Finset.sum_sub_distrib, sub_div]

theorem blockBound {Ω : Type} (M : ProcessLaw S A) (T N r : ℕ) (hr : 0 < r) (D : Ω → ℕ → ℕ → S)
    (p m : Ω → ℕ → Decision S A) (loss : Decision S A → ℕ → S → ℝ)
    (L : ℝ) (ω : Ω) :
    average N (fun i => risk M T (m ω i) (clipped (loss (p ω i)) L)) -
    average N (fun i => batch T r (D ω) i (loss (p ω i))) ≤
    average (N*r) (fun k => noise M T r D p m loss L k ω) := by
  rw [avgBlocks, ← avgSub]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun i _ => ?_
  have eq : ∀ c : ℝ, average r (fun _ => c) = c := by
    intro c
    simp [average, mul_div_cancel_left₀, (by positivity : (r:ℝ) ≠ 0)]
  let c := risk M T (m ω i) (clipped (loss (p ω i)) L)
  change c - batch _ _ _ _ _ ≤ _
  rw [← eq c, batch, ← avgSub]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun j hj => ?_
  have q : (i*r+j)/r = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (Finset.mem_range.mp hj), zero_add]
  unfold noise
  rw [q]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun _ _ => min_le_left _ _

/-- Theorem 4.2. The empirical regret is that of the sequence of learned policies. -/
def claim_5 : Prop :=
  ∀ (S A Ω : Type) [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω)
    (M : ProcessLaw S A) (T N r n : ℕ) (P : Set (Decision S A)) (e : Decision S A)
    (p m : Ω → ℕ → Decision S A) (β : ℕ → ℝ) (loss : Decision S A → ℕ → S → ℝ)
    (D : Ω → ℕ → ℕ → S) (L δ : ℝ) (ε γ : Ω → ℝ),
    0 < T → 0 < N → 0 < r → 0 < δ → δ < 1 → Schedule T N n β →
    (∀ ω, Rollouts M T N P e (p ω) (m ω) β loss L) →
    SampleLaw μ F M T N r D m →
    (∀ k < N*r, PastTest (F k) T (fun ω => loss (p ω (k/r)))) →
    (∀ ω, IsLeast (fit T N r (D ω) loss '' P) (ε ω)) →
    (∀ ω, average N (fun i => batch T r (D ω) i (loss (p ω i))) - ε ω ≤ γ ω) →
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - δ ≤ μ.real G ∧
      ∀ ω ∈ G, ∃ i < N, risk M T (p ω i) (loss (p ω i)) ≤
        ε ω + γ ω + penalty T N n β L + radius L δ (N*r)

theorem prove_claim_5 : claim_5 := by
  intro S A Ω _ _ _ μ _ F M T N r n P e p m β loss D L δ ε γ hT hN hr hδ hd hs h hD hp _ hreg
  have hz := centeredNoise hT hr h hD hp
  obtain ⟨ω₀, _⟩ := nonempty_of_measure_ne_zero (show μ Set.univ ≠ 0 by simp)
  obtain ⟨G,mg,pg,hg⟩ := tailEvent (Nat.mul_pos hN hr) (h ω₀).1 hδ hd hz
  refine ⟨G,mg,pg,fun ω hw => ?_⟩
  obtain ⟨i, hi, hb⟩ := selectPolicy hN
    (fun i => risk M T (p ω i) (loss (p ω i)))
    (fun i => risk M T (m ω i) (clipped (loss (p ω i)) L))
    (fun i => 2 * L * min 1 (T * β i)) (by
      intro i h'
      obtain ⟨hi,hm,ho⟩ := (h ω).2.2 i h'
      exact shiftRisk M hT hm (h ω).1 _ ((h ω).2.1 _ hi) ho)
  refine ⟨i,hi,hb.trans ?_⟩
  change _ + ((∑ j ∈ Finset.range N, 2 * L * min 1 (T * β j)) / N) ≤ _
  rw [sumPrice hs]
  have hnoise := (blockBound M T N r hr D p m loss L ω).trans (hg ω hw)
  linarith only [hreg ω, hnoise]

end Audit.A2998
