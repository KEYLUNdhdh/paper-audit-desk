import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Option
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Erase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic.NormNum
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3766

open scoped BigOperators

def plNeighbor {D : Type*} {n : ℕ} (z z' : Fin n → D) : Prop :=
  ∃ i : Fin n, z i ≠ z' i ∧ ∀ j ≠ i, z j = z' j

lemma plNeighborSymm {D : Type*} {n : ℕ} {z z' : Fin n → D} :
    plNeighbor z z' → plNeighbor z' z := by
  rintro ⟨i,hi,hh⟩
  exact ⟨i,Ne.symm hi,fun j h => (hh j h).symm⟩

def plFinitePrivate {D H : Type*} {n : ℕ}
    (eps : ℝ) (p : (Fin n → D) → H → ℝ) : Prop :=
  ∀ (z z' : Fin n → D), plNeighbor z z' → ∀ S : Finset H,
    (∑ h ∈ S, p z h) ≤ Real.exp eps * (∑ h ∈ S, p z' h)

def plLoss {X Y : Type*} [DecidableEq Y] (f : X → Y) (z : X × Y) : ℝ :=
  if f z.1 ≠ z.2 then 1 else 0

def plEmpiricalScore {X Y : Type*} [DecidableEq Y]
    {n : ℕ} (z : Fin n → X × Y) (f : X → Y) : ℝ :=
  -(∑ j, plLoss f (z j))

lemma plEmpiricalScoreNeighbor {X Y : Type*} [DecidableEq Y] {n : ℕ}
    {z z' : Fin n → X × Y} (adj : plNeighbor z z') (f : X → Y) :
    plEmpiricalScore z f ≤ plEmpiricalScore z' f + 1 := by
  obtain ⟨i,_,other⟩ := adj
  have er : (∑ j ∈ Finset.univ.erase i, plLoss f (z j)) =
      ∑ j ∈ Finset.univ.erase i, plLoss f (z' j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [other j (Finset.ne_of_mem_erase hj)]
  have h₁ := Finset.sum_erase_add (s := Finset.univ) (a := i)
    (fun j => plLoss f (z j)) (Finset.mem_univ i)
  have h₂ := Finset.sum_erase_add (s := Finset.univ) (a := i)
    (fun j => plLoss f (z' j)) (Finset.mem_univ i)
  have point : plLoss f (z' i) - plLoss f (z i) ≤ 1 := by
    unfold plLoss
    split_ifs <;> linarith
  unfold plEmpiricalScore
  linarith

noncomputable def plExpWeight {X Y H : Type*} [DecidableEq Y] {n : ℕ}
    (predict : H → X → Y) (eps : ℝ) (z : Fin n → X × Y) (h : H) : ℝ :=
  Real.exp (eps * plEmpiricalScore z (predict h) / 2)

noncomputable def plExpProbability {X Y H : Type*} [DecidableEq Y] [Fintype H]
    {n : ℕ} (predict : H → X → Y) (eps : ℝ) (z : Fin n → X × Y) (h : H) : ℝ :=
  plExpWeight predict eps z h / (∑ j, plExpWeight predict eps z j)

lemma plExpZPositive {X Y H : Type*} [DecidableEq Y] [Fintype H] [Nonempty H] {n : ℕ}
    (predict : H → X → Y) (eps : ℝ) (z : Fin n → X × Y) :
    0 < ∑ j, plExpWeight predict eps z j := by
  classical
  obtain ⟨h⟩ := ‹Nonempty H›
  exact (Real.exp_pos _).trans_le (Finset.single_le_sum
    (fun j _ => Real.exp_nonneg _) (Finset.mem_univ h))

lemma plExpWeightNeighbor {X Y H : Type*} [DecidableEq Y] {n : ℕ}
    (predict : H → X → Y) (eps : ℝ) (he : 0 ≤ eps) {z z' : Fin n → X × Y}
    (adj : plNeighbor z z') (h : H) :
    plExpWeight predict eps z h ≤ Real.exp (eps/2) * plExpWeight predict eps z' h := by
  unfold plExpWeight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have t := mul_le_mul_of_nonneg_left (plEmpiricalScoreNeighbor adj (predict h)) he
  linarith

def claim_3 : Prop :=
  ∀ (X Y H : Type) [DecidableEq Y] [Fintype H] [Nonempty H],
    ∀ (n : ℕ) (predict : H → X → Y) (eps : ℝ), 0 < eps →
      plFinitePrivate (n := n) eps (plExpProbability predict eps)

theorem prove_claim_3 : claim_3 := by
  intro X Y H _ _ _ n predict eps he z z' adj S
  classical
  let E := Real.exp (eps/2)
  let W : (Fin n → X × Y) → H → ℝ := plExpWeight predict eps
  let Z (data : Fin n → X × Y) := ∑ h, W data h
  have pz : 0 < Z z := plExpZPositive predict eps z
  have pz' : 0 < Z z' := plExpZPositive predict eps z'
  have point (h : H) : W z h ≤ E * W z' h := plExpWeightNeighbor predict eps he.le adj h
  have den : Z z' ≤ E * Z z := by
    unfold Z
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun h _ => plExpWeightNeighbor predict eps he.le (plNeighborSymm adj) h)
  have inv : 1 / Z z ≤ E / Z z' := by
    apply (div_le_div_iff₀ pz pz').mpr
    simpa only [one_mul] using den
  have pe : Real.exp eps = E * E := by
    unfold E
    rw [← Real.exp_add]
    congr 1
    ring
  change (∑ h ∈ S, W z h / Z z) ≤ Real.exp eps * (∑ h ∈ S, W z' h / Z z')
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h _
  calc
    W z h / Z z = W z h * (1 / Z z) := by ring
    _ ≤ (E * W z' h) * (E / Z z') :=
      mul_le_mul (point h) inv (by positivity) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = Real.exp eps * (W z' h / Z z') := by rw [pe]; ring

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

def claim_23 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (X : Fin n → Ω → ℝ) (mean a b delta : ℝ),
    0 < n → 0 < delta → (∀ i, Measurable (X i)) → iIndepFun X P →
    (∀ i j, IdentDistrib (X i) (X j) P P) →
    (∀ i, (∫ ω, X i ω ∂P) = mean) → (∀ i, ∀ᵐ ω ∂P, X i ω ∈ Icc a b) →
    P.real {ω | delta ≤ |(∑ i, X i ω)/(n:ℝ) - mean|} ≤
      2 * Real.exp (-2 * delta^2 * (n:ℝ) / (b-a)^2)

theorem prove_claim_23 : claim_23 := by
  intro Ω _ P _ n X mean a b delta hn hd hm hi _ he hc
  classical
  let Y (i : Fin n) (ω : Ω) := X i ω - mean
  let c : ℝ≥0 := (‖b-a‖₊/2)^2
  let S (ω : Ω) := ∑ i, Y i ω
  let T : ℝ := delta*n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have subY (i : Fin n) : HasSubgaussianMGF (Y i) c P := by
    simpa [Y,c,he i] using hasSubgaussianMGF_of_mem_Icc (hm i).aemeasurable (hc i)
  have hY : iIndepFun Y P := by
    let funs : Fin n → ℝ → ℝ := fun _ v => v-mean
    have hms (i : Fin n) : Measurable (funs i) := measurable_id.sub_const _
    exact hi.comp funs hms
  have subS : HasSubgaussianMGF S (∑ _i : Fin n, c) P :=
    HasSubgaussianMGF.sum_of_iIndepFun hY (s := Finset.univ) (fun i _ => subY i)
  have Tnonneg : 0 ≤ T := by dsimp [T]; positivity
  have right := subS.measure_ge_le Tnonneg
  have left := subS.neg.measure_ge_le Tnonneg
  have strength (ω : Ω) : (∑ i, X i ω)/(n:ℝ) - mean = S ω/(n:ℝ) := by
    simp only [S,Y,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    <;> ring
  have join : {ω | delta ≤ |(∑ i, X i ω)/(n:ℝ) - mean|} =
      {ω | T ≤ S ω} ∪ {ω | T ≤ (-S) ω} := by
    ext ω
    simp only [mem_setOf_eq,mem_union,Pi.neg_apply,strength,le_abs]
    rw [← neg_div,le_div_iff₀ hn',le_div_iff₀ hn']
  have coeff : ((c:ℝ≥0):ℝ) = (b-a)^2/4 := by
    norm_num [c, NNReal.coe_div, Real.norm_eq_abs, div_pow]
  have sumcoeff : ((∑ _i : Fin n,c : ℝ≥0):ℝ) = (n:ℝ)*((b-a)^2/4) := by
    rw [NNReal.coe_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,coeff]
  have e : -(T^2) / (2 * ∑ i : Fin n, c) = -2 * delta^2 * (n:ℝ) / (b-a)^2 := by
    rw [sumcoeff]
    unfold T
    by_cases eq : b-a = 0
    · simp [eq]
    · field_simp [eq,hn'.ne']
      <;> ring
  rw [join]
  calc
    _ ≤ P.real {ω | T ≤ S ω} + P.real {ω | T ≤ (-S) ω} := measureReal_union_le _ _
    _ ≤ _ := by rw [← e, two_mul]; exact add_le_add right left
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

noncomputable def plAgnosticRisk {X Y H : Type*} [DecidableEq Y] [MeasurableSpace (X × Y)]
    (predict : H → X → Y) (D : Measure (X × Y)) (h : H) : ℝ :=
  ∫ z, plLoss (predict h) z ∂D

noncomputable def plTrainingError {X Y H : Type*} [DecidableEq Y] {n : ℕ}
    (predict : H → X → Y) (z : Fin n → X × Y) (h : H) : ℝ :=
  (∑ j, plLoss (predict h) (z j)) / n

noncomputable def plAgnosticFailMass {X Y H : Type*} [DecidableEq Y] [Fintype H] {n : ℕ}
    (predict : H → X → Y) (risk : H → ℝ) (opt eps α : ℝ) (z : Fin n → X × Y) : ℝ := by
  classical
  exact ∑ h, if opt+α < risk h then plExpProbability predict eps z h else 0

lemma plExpProbSum {X Y H : Type*} [DecidableEq Y] [Fintype H] [Nonempty H] {n : ℕ}
    (predict : H → X → Y) (eps : ℝ) (z : Fin n → X × Y) :
    (∑ h, plExpProbability predict eps z h) = 1 := by
  unfold plExpProbability
  rw [← Finset.sum_div,div_self (plExpZPositive predict eps z).ne']

lemma plExpProbNonneg {X Y H : Type*} [DecidableEq Y] [Fintype H] [Nonempty H] {n : ℕ}
    (predict : H → X → Y) (eps : ℝ) (z : Fin n → X × Y) (h : H) :
    0 ≤ plExpProbability predict eps z h :=
  div_nonneg (Real.exp_nonneg _) (plExpZPositive predict eps z).le

lemma plAgnosticFailUnit {X Y H : Type*} [DecidableEq Y] [Fintype H] [Nonempty H] {n : ℕ}
    (predict : H → X → Y) (risk : H → ℝ) (opt eps α : ℝ) (z : Fin n → X × Y) :
    plAgnosticFailMass predict risk opt eps α z ∈ Set.Icc 0 1 := by
  classical
  constructor
  · unfold plAgnosticFailMass
    apply Finset.sum_nonneg
    intro h _
    split_ifs
    · exact plExpProbNonneg predict eps z h
    · rfl
  · unfold plAgnosticFailMass
    rw [← plExpProbSum predict eps z]
    apply Finset.sum_le_sum
    intro h _
    split_ifs
    · exact le_rfl
    · exact plExpProbNonneg _ _ _ _

lemma plExpEmpiricalGap {X Y H : Type*} [DecidableEq Y] [Fintype H] [Nonempty H] {n : ℕ}
    (predict : H → X → Y) (eps rho : ℝ) (z : Fin n → X × Y) (h h₀ : H)
    (hn : 0 < n) (he : 0 ≤ eps)
    (gap : rho ≤ plTrainingError predict z h - plTrainingError predict z h₀) :
    plExpProbability predict eps z h ≤ Real.exp (-eps * (n:ℝ) * rho/2) := by
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have weightGap : plExpWeight predict eps z h ≤
      Real.exp (-eps * (n:ℝ) * rho/2) * plExpWeight predict eps z h₀ := by
    unfold plExpWeight
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold plTrainingError at gap
    rw [← sub_div] at gap
    have dif := (le_div_iff₀ hn₀).mp gap
    have m := mul_le_mul_of_nonneg_left dif he
    unfold plEmpiricalScore
    linarith
  unfold plExpProbability
  apply (div_le_iff₀ (plExpZPositive predict eps z)).mpr
  refine weightGap.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
  exact Finset.single_le_sum (fun j _ => Real.exp_nonneg _) (Finset.mem_univ h₀)

lemma plAgnosticFailIfGood {X Y H : Type*} [DecidableEq Y] [Fintype H] [Nonempty H] {n : ℕ}
    (predict : H → X → Y) (risk : H → ℝ) (eps α : ℝ) (z : Fin n → X × Y) (h₀ : H)
    (hn : 0 < n) (he : 0 ≤ eps)
    (ok : ∀ h, |plTrainingError predict z h-risk h| < α/3) :
    plAgnosticFailMass predict risk (risk h₀) eps α z ≤
      Fintype.card H * Real.exp (-eps*(n:ℝ)*α/6) := by
  classical
  unfold plAgnosticFailMass
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro h _
  split_ifs with bad
  · have qp : α/3 ≤ plTrainingError predict z h - plTrainingError predict z h₀ := by
      have hbound := abs_lt.mp (ok h)
      have hbound₀ := abs_lt.mp (ok h₀)
      linarith [hbound.1,hbound₀.2]
    have ht := plExpEmpiricalGap predict eps (α/3) z h h₀ hn he qp
    convert ht using 2 <;> ring
  · exact Real.exp_nonneg _

lemma plAgnosticNumerical {H : Type*} [Fintype H] [Nonempty H] {n : ℕ}
    (eps α beta : ℝ) (he : 0<eps) (ha : 0<α) (hb : 0<beta) (hb' : beta<1/2)
    (size : 18*(Real.log (Fintype.card H) + Real.log (1/beta))*max (1/(eps*α)) (1/α^2) ≤ (n:ℝ)) :
    (Fintype.card H:ℝ) * (2 * Real.exp (-(2/9)*(n:ℝ)*α^2) + Real.exp (-eps*(n:ℝ)*α/6)) ≤ beta := by
  let h : ℝ := Fintype.card H
  let L : ℝ := Real.log h + Real.log (1/beta)
  have hp : 0<h := by
    dsimp [h]
    exact_mod_cast (Fintype.card_pos (α := H))
  have hp' : 1≤h := by
    dsimp [h]
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := H)))
  have lpos : 0≤L := by
    unfold L
    exact add_nonneg (Real.log_nonneg hp') (Real.log_nonneg (by rw [le_div_iff₀ hb]; linarith))
  have hnA : 18*L ≤ (n:ℝ)*α^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos ha)).mp
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left (le_max_right (1/(eps*α)) (1/α^2)) (by positivity)).trans size
  have hnE : 18*L ≤ (n:ℝ)*(eps*α) := by
    apply (div_le_iff₀ (mul_pos he ha)).mp
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left (le_max_left (1/(eps*α)) (1/α^2)) (by positivity)).trans size
  have ba : Real.exp (-(2/9)*(n:ℝ)*α^2) ≤ Real.exp (-3*L) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have be : Real.exp (-eps*(n:ℝ)*α/6) ≤ Real.exp (-3*L) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have eL : Real.exp (-3*L) = beta^3/h^3 := by
    rw [show -3*L = -((3:ℕ)*L) by ring, Real.exp_neg,Real.exp_nat_mul]
    unfold L
    rw [Real.exp_add,Real.exp_log hp,Real.exp_log (by positivity)]
    field_simp
  have result : h * (3 * (beta^3/h^3)) ≤ beta := by
    have hb2 : 3*beta^2 ≤ h^2 := by
      nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hb'.le),mul_nonneg (sub_nonneg.mpr hp') hp.le]
    have hb3 := mul_le_mul_of_nonneg_right hb2 hb.le
    calc
      _ = (h*(3*beta^3))/h^3 := by ring
      _ ≤ beta := (div_le_iff₀ (show 0 < h^3 by positivity)).mpr
        (by nlinarith [mul_le_mul_of_nonneg_left hb3 hp.le])
  change h * _ ≤ beta
  calc
    _ ≤ h * (3 * Real.exp (-3*L)) := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      linarith
    _ ≤ beta := eL ▸ result
def plAgnosticGuarantee {X Y H : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype H]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (predict : H → X → Y) (C rate : ℝ) : Prop :=
  ∀ (D : Measure (X × Y)) [IsProbabilityMeasure D] (n : ℕ)
    (S : Measure (Fin n → X × Y)) [IsProbabilityMeasure S] (eps α beta : ℝ),
    0 < n → 0 < eps → 0 < α → α < 1/2 → 0 < beta → beta < 1/2 →
    iIndepFun (fun (i : Fin n) (z : Fin n → X × Y) => z i) S →
    (∀ i : Fin n, Measure.map (fun (z : Fin n → X × Y) => z i) S = D) →
    C*(rate+Real.log (1/beta))*max (1/(eps*α)) (1/α^2) ≤ (n:ℝ) →
    ∃ h₀ : H, (∀ h, plAgnosticRisk predict D h₀ ≤ plAgnosticRisk predict D h) ∧
      (∫ z, plAgnosticFailMass predict (plAgnosticRisk predict D)
        (plAgnosticRisk predict D h₀) eps α z ∂S) ≤ beta

def claim_4 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X Y H : Type) [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype H] [Nonempty H]
      [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
      (predict : H → X → Y),
      (∀ n eps, 0 < eps → plFinitePrivate (n := n) eps (plExpProbability predict eps)) ∧
      plAgnosticGuarantee predict C (Real.log (Fintype.card H))

theorem prove_claim_4 : claim_4 := by
  refine ⟨18,by norm_num,?_⟩
  intro X Y H _ _ _ _ _ _ _ _ _ predict
  refine ⟨fun n eps he => prove_claim_3 X Y H n predict eps he,?_⟩
  intro D _ n S _ eps α beta hn he ha ha' hb hb' hInd hMarg lb
  classical
  let risk := plAgnosticRisk predict D
  obtain ⟨h₀,_,hOpt⟩ := Finset.exists_min_image (Finset.univ : Finset H) risk Finset.univ_nonempty
  refine ⟨h₀,fun h => hOpt h (Finset.mem_univ h),?_⟩
  let ρ : ℝ := α/3
  let E (h : H) : Set (Fin n → X × Y) := {z | ρ ≤ |plTrainingError predict z h - risk h|}
  let A : Set (Fin n → X × Y) := ⋃ h, E h
  let V : ℝ := (Fintype.card H:ℝ) * Real.exp (-eps*(n:ℝ)*α/6)
  let U (z : Fin n → X × Y) := plAgnosticFailMass predict risk (risk h₀) eps α z
  have few (h : H) : S.real (E h) ≤ 2 * Real.exp (-(2/9)*(n:ℝ)*α^2) := by
    let loss (a : X × Y) := plLoss (predict h) a
    let losses (i : Fin n) (z : Fin n → X × Y) := loss (z i)
    have mloss : Measurable loss := measurable_of_countable loss
    have M (i : Fin n) : Measurable (losses i) := mloss.comp (measurable_pi_apply i)
    have I : iIndepFun losses S := hInd.comp (fun _ => loss) (fun _ => mloss)
    have dep (i : Fin n) : IdentDistrib (losses i) loss S D := by
      have same : IdentDistrib (fun z : Fin n → X × Y => z i) (id : X × Y → X × Y) S D :=
        ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable, by simpa using hMarg i⟩
      exact same.comp mloss
    have means (i : Fin n) : ∫ z, losses i z ∂S = risk h := (dep i).integral_eq
    have bounds (i : Fin n) : ∀ᵐ z ∂S, losses i z ∈ Icc 0 1 := by
      apply Filter.Eventually.of_forall
      intro z
      simp only [losses,loss,plLoss]
      split_ifs <;> simp
    have t := prove_claim_23 _ S n losses (risk h) 0 1 ρ hn (by dsimp [ρ]; positivity) M I
      (fun i j => (dep i).trans (dep j).symm) means bounds
    convert t using 2 <;> simp [E,losses,loss,plTrainingError,ρ] <;> ring
  have err : S.real A ≤ Fintype.card H * (2 * Real.exp (-(2/9)*(n:ℝ)*α^2)) := by
    calc
      _ ≤ ∑ h, S.real (E h) := measureReal_iUnion_fintype_le E
      _ ≤ ∑ _h : H, 2 * Real.exp (-(2/9)*(n:ℝ)*α^2) := Finset.sum_le_sum (fun h _ => few h)
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  have mA : MeasurableSet A := (Set.to_countable _).measurableSet
  have iU : Integrable U S :=
    Integrable.of_mem_Icc 0 1 (measurable_of_countable U).aemeasurable
      (Filter.Eventually.of_forall (fun z => plAgnosticFailUnit predict risk (risk h₀) eps α z))
  have iB : Integrable (fun z => A.indicator (fun _ => (1:ℝ)) z + V) S :=
    ((integrable_const _).indicator mA).add (integrable_const _)
  have bound (z : Fin n → X × Y) : U z ≤ A.indicator (fun _ => (1:ℝ)) z + V := by
    by_cases inA : z ∈ A
    · rw [Set.indicator_of_mem inA]
      have p : 0 ≤ V := by unfold V; positivity
      exact ((plAgnosticFailUnit predict risk (risk h₀) eps α z).2).trans (by linarith)
    · rw [Set.indicator_of_notMem inA,zero_add]
      have good (h : H) : |plTrainingError predict z h-risk h| < ρ := by
        exact lt_of_not_ge (fun t => inA (Set.mem_iUnion.mpr ⟨h,t⟩))
      exact plAgnosticFailIfGood predict risk eps α z h₀ hn he.le good
  change (∫ z, U z ∂S) ≤ beta
  calc
    _ ≤ ∫ z, (A.indicator (fun _ => (1:ℝ)) z + V) ∂S := integral_mono iU iB bound
    _ = S.real A + V := by
      have hI : ∫ z, A.indicator (fun _ => (1:ℝ)) z ∂S = S.real A := by
        exact integral_indicator_one (μ := S) mA
      rw [integral_add ((integrable_const _).indicator mA) (integrable_const _),hI,integral_const]
      simp
    _ ≤ (Fintype.card H:ℝ) * (2 * Real.exp (-(2/9)*(n:ℝ)*α^2) + Real.exp (-eps*(n:ℝ)*α/6)) := by
      rw [mul_add]
      exact add_le_add err (le_rfl : V ≤ V)
    _ ≤ beta := plAgnosticNumerical (H := H) eps α beta he ha hb hb' lb

open scoped BigOperators

lemma plGeometricNatural (N v : ℕ) (hN : 2 ≤ N) :
    (∑ j ∈ Finset.range (v+1), N^j) ≤ 2*N^v := by
  induction v with
  | zero => simp
  | succ v ih =>
      rw [Finset.sum_range_succ]
      have t : 2 * N ^ v ≤ N ^ (v + 1) := by
        rw [pow_succ, mul_comm]
        exact Nat.mul_le_mul_left _ hN
      omega

lemma plVcFamilyCard {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (C : Finset (Finset X)) :
    C.card ≤ 2*(Fintype.card X)^C.vcDim := by
  classical
  let N := Fintype.card X
  have pos : 0 < N := Fintype.card_pos
  by_cases one : N = 1
  · calc
      C.card ≤ Fintype.card (Finset X) := Finset.card_le_univ _
      _ = _ := by rw [Fintype.card_finset]; change 2^N = 2*N^C.vcDim; simp [one]
  · have hn : 2≤N := by omega
    calc
      C.card ≤ C.shatterer.card := Finset.card_le_card_shatterer _
      _ ≤ ∑ k ∈ Finset.Iic C.vcDim, N.choose k := Finset.card_shatterer_le_sum_vcDim
      _ ≤ ∑ k ∈ Finset.Iic C.vcDim, N^k := Finset.sum_le_sum fun k _ => Nat.choose_le_pow N k
      _ ≤ _ := by
        have I : Finset.Iic C.vcDim = Finset.range (C.vcDim+1) := by
          ext k
          simp [Nat.lt_succ_iff]
        rw [I]
        exact plGeometricNatural N C.vcDim hn

lemma plVcLogCard {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (C : Finset (Finset X)) (hC : C.Nonempty) :
    Real.log C.card ≤ Real.log 2 + (C.vcDim:ℝ)*Real.log (Fintype.card X) := by
  have hpos : 0 < (C.card:ℝ) := by exact_mod_cast hC.card_pos
  have fpos : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos (α := X)
  have bound : (C.card:ℝ) ≤ 2 * (Fintype.card X:ℝ)^C.vcDim := by exact_mod_cast plVcFamilyCard C
  apply (Real.log_le_log hpos bound).trans_eq
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ fpos.ne'),Real.log_pow]
def plVcPredict {X : Type*} [DecidableEq X] (C : Finset (Finset X)) (h : C) (x : X) : Bool :=
  decide (x ∈ h.1)

def claim_5 : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
      [MeasurableSpace X] [MeasurableSingletonClass X] (C : Finset (Finset X)),
      C.Nonempty →
      (∀ n eps, 0 < eps → plFinitePrivate (n := n) eps (plExpProbability (plVcPredict C) eps)) ∧
      plAgnosticGuarantee (plVcPredict C) K ((C.vcDim:ℝ) * Real.log (Fintype.card X))

theorem prove_claim_5 : claim_5 := by
  obtain ⟨K,hK,base⟩ := prove_claim_4
  refine ⟨2*K,by positivity,?_⟩
  intro X _ _ _ _ _ C hC
  letI : Nonempty C := ⟨⟨hC.choose,hC.choose_spec⟩⟩
  obtain ⟨p,u⟩ := base X Bool (C : Type) (plVcPredict C)
  refine ⟨p,?_⟩
  intro D _ n S _ eps α beta hn he ha ha' hb hb' ind marg bound
  refine u D n S eps α beta hn he ha ha' hb hb' ind marg ?_
  have q : 2 ≤ (1:ℝ)/beta := by
    rw [le_div_iff₀ hb]
    linarith
  have l := (Real.log_le_log (by norm_num : (0:ℝ)<2) q)
  have cardLog := plVcLogCard C hC
  have M : 0 ≤ max (1/(eps*α)) (1/α^2) :=
    (by positivity : 0 ≤ 1/(eps*α)).trans (le_max_left _ _)
  rw [Fintype.card_coe]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ M) bound
  have nX : 1 ≤ (Fintype.card X:ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := X)))
  have nR : 0 ≤ (C.vcDim:ℝ) * Real.log (Fintype.card X) :=
    mul_nonneg (by positivity) (Real.log_nonneg nX)
  nlinarith [mul_nonneg hK.le nR,mul_le_mul_of_nonneg_left cardLog hK.le,
    mul_le_mul_of_nonneg_left l hK.le]

lemma plPrivateAgnosticRateSplit (eps α : ℝ) (he : 0<eps) (ha : 0<α) :
    max (1/(eps*α)) (1/α^2) = (1/α^2) * max (α/eps) 1 := by
  have h : 1 / (eps*α) = (1/α^2)*(α/eps) := by
    field_simp [he.ne',ha.ne'] <;> ring
  rw [h]
  simpa using (mul_max_of_nonneg (α/eps) (1:ℝ) (show 0≤1/α^2 by positivity)).symm

def plProofFactorSix : Prop :=
  ∀ (H n : ℕ) (eps α beta : ℝ), 0 < H → 0 < eps → 0 < α → α < 1/2 → 0 < beta → beta < 1/2 →
    6 * (Real.log H + Real.log (1/beta)) * max (1/(eps*α)) (1/α^2) ≤ n →
    (H:ℝ)*(2*Real.exp (-(2/9)*(n:ℝ)*α^2)+Real.exp (-eps*(n:ℝ)*α/6)) ≤ beta

theorem plFactorSixPrintedProofBoundCounterexample : ¬ plProofFactorSix := by
  intro h
  have betaPos : 0 < Real.exp (-1) := Real.exp_pos _
  have betaLt : Real.exp (-1) < 1/2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos _)]
    have h2 : (2:ℝ) < Real.exp 1 := by
      have h0 := Real.add_one_lt_exp (by norm_num : (1:ℝ)≠0)
      norm_num at h0 ⊢
      exact h0
    linarith
  have logOne : Real.log (1/Real.exp (-1)) = 1 := by rw [one_div,← Real.exp_neg,neg_neg,Real.log_exp]
  have m := h 1 192 (1/8) (1/4) (Real.exp (-1)) (by decide) (by norm_num) (by norm_num)
    (by norm_num) betaPos betaLt (by rw [logOne]; norm_num)
  norm_num at m
  have epos : 0 < Real.exp (-(8/3 : ℝ)) := Real.exp_pos _
  linarith

open scoped ENNReal BigOperators

def plPmfPrivate {D W : Type*} {n : ℕ} (eps : ℝ)
    (p : (Fin n → D) → PMF W) : Prop :=
  ∀ z z', plNeighbor z z' → ∀ S : Set W,
    (p z).toOuterMeasure S ≤ ENNReal.ofReal (Real.exp eps) * (p z').toOuterMeasure S

noncomputable def plIndependentPostprocess {D Y : Type*} {n k : ℕ} {W : Fin k → Type*}
    (runs : ∀ i, (Fin n → D) → PMF (W i)) (g : (∀ i, W i) → PMF Y)
    (z : Fin n → D) (S : Set Y) : ℝ≥0∞ :=
  ∑' answer : (∀ i, W i), (∏ i, runs i z (answer i)) * (g answer).toOuterMeasure S

lemma plBudgetFactor {k : ℕ} (eps : Fin k → ℝ) :
    (∏ i : Fin k, ENNReal.ofReal (Real.exp (eps i))) =
      ENNReal.ofReal (Real.exp (∑ i : Fin k, eps i)) := by
  classical
  have main (s : Finset (Fin k)) :
      (∏ i ∈ s, ENNReal.ofReal (Real.exp (eps i))) =
        ENNReal.ofReal (Real.exp (∑ i ∈ s, eps i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s ih ihs =>
        rw [Finset.prod_insert ih,Finset.sum_insert ih,ihs,Real.exp_add,
            ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact main Finset.univ

def claim_1 : Prop :=
  ∀ (D Y : Type) (n k : ℕ) (W : Fin k → Type)
    (eps : Fin k → ℝ) (runs : ∀ i, (Fin n → D) → PMF (W i))
    (g : (∀ i, W i) → PMF Y),
    (∀ i, plPmfPrivate (eps i) (runs i)) →
    ∀ z z', plNeighbor z z' → ∀ S : Set Y,
      plIndependentPostprocess runs g z S ≤
       ENNReal.ofReal (Real.exp (∑ i, eps i)) * plIndependentPostprocess runs g z' S

theorem prove_claim_1 : claim_1 := by
  intro D Y n k W eps runs g h z z' adj S
  classical
  unfold plIndependentPostprocess
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro outputs
  let M (i : Fin k) (data : Fin n → D) : ℝ≥0∞ := runs i data (outputs i)
  let C : ℝ≥0∞ := ENNReal.ofReal (Real.exp (∑ i, eps i))
  let G : ℝ≥0∞ := (g outputs).toOuterMeasure S
  have pt (i : Fin k) : M i z ≤ ENNReal.ofReal (Real.exp (eps i)) * M i z' := by
    simpa [M, PMF.toOuterMeasure_apply_singleton] using h i z z' adj {outputs i}
  have joint : (∏ i, M i z) ≤ C * (∏ i, M i z') := by
    calc
      (∏ i, M i z) ≤ ∏ i, ENNReal.ofReal (Real.exp (eps i)) * M i z' :=
        Finset.prod_le_prod' (fun i _ => pt i)
      _ = _ := by rw [Finset.prod_mul_distrib,plBudgetFactor]
  change (∏ i, M i z) * G ≤ C * ((∏ i, M i z') * G)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right joint (by simp)


open MeasureTheory Set

noncomputable def laplaceLaw (scale : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (1 / (2 * scale) * Real.exp (-|x| / scale)))

noncomputable def laplaceIndependentSum (scale : ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | 1 => laplaceLaw scale
  | n+2 => Measure.map (fun xy : ℝ × ℝ => xy.1 + xy.2)
      ((laplaceIndependentSum scale (n+1)).prod (laplaceLaw scale))

def claim_24 : Prop :=
  ∀ (n : ℕ) (scale delta : ℝ), 0 < n → 0 < scale → 0 < delta →
    laplaceIndependentSum scale n {s | delta ≤ |s / n|} =
      ENNReal.ofReal (Real.exp (-(delta^2 * (n : ℝ) / (4 * scale^2))))

lemma laplaceLeft : laplaceLaw 1 (Iic (-1)) = ENNReal.ofReal (1/2 * Real.exp (-1)) := by
  rw [laplaceLaw, withDensity_apply _ measurableSet_Iic]
  have ae : (fun x : ℝ => 1 / (2 * (1:ℝ)) * Real.exp (-|x| / 1)) =ᵐ[volume.restrict (Iic (-1))]
      (fun x => 1/2 * Real.exp x) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Iic (a := (-1:ℝ)))] with x hx
    simp only [mem_Iic] at hx
    simp [abs_of_nonpos (show x ≤ 0 by linarith [hx])]
  have congr := lintegral_congr_ae (ae.fun_comp ENNReal.ofReal)
  simp only [Function.comp_apply] at congr
  rw [congr,
      ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_Iic (-1)).const_mul (1/2))]
  · rw [integral_const_mul, integral_exp_Iic]
  · exact Filter.Eventually.of_forall (fun x => by positivity)

lemma laplaceRight : laplaceLaw 1 (Ici 1) = ENNReal.ofReal (1/2 * Real.exp (-1)) := by
  rw [laplaceLaw, withDensity_apply _ measurableSet_Ici]
  have ae : (fun x : ℝ => 1 / (2 * (1:ℝ)) * Real.exp (-|x| / 1)) =ᵐ[volume.restrict (Ici 1)]
      (fun x => 1/2 * Real.exp (-x)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ici (a := (1:ℝ)))] with x hx
    simp only [mem_Ici] at hx
    simp [abs_of_nonneg (show 0 ≤ x by linarith [hx])]
  have int : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ici 1) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_neg_Ioi 1
  have congr := lintegral_congr_ae (ae.fun_comp ENNReal.ofReal)
  simp only [Function.comp_apply] at congr
  rw [congr,
      ← ofReal_integral_eq_lintegral_ofReal (int.const_mul (1/2))]
  · rw [integral_const_mul, integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi]
  · exact Filter.Eventually.of_forall (fun x => by positivity)

lemma laplaceUnitTail : laplaceLaw 1 {s | (1:ℝ) ≤ |s|} = ENNReal.ofReal (Real.exp (-1)) := by
  have event : {s : ℝ | 1 ≤ |s|} = Iic (-1) ∪ Ici 1 := by
    ext s
    simp [le_abs]
    constructor <;> intro h <;> rcases h with h | h
    · exact Or.inr h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl h
  have dis : Disjoint (Iic (-1 : ℝ)) (Ici 1) := by
    refine Set.disjoint_left.mpr ?_
    intro s h₁ h₂
    simp only [mem_Iic] at h₁
    simp only [mem_Ici] at h₂
    linarith
  rw [event, measure_union dis measurableSet_Ici, laplaceLeft, laplaceRight,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem refute_claim_24 : ¬ claim_24 := by
  intro h
  have eq := h 1 1 1 (by decide) (by norm_num) (by norm_num)
  norm_num [laplaceIndependentSum] at eq
  rw [laplaceUnitTail] at eq
  have realEq := congrArg ENNReal.toReal eq
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at realEq
  have exponents := Real.exp_injective realEq
  norm_num at exponents


open MeasureTheory Set

noncomputable def plLaplaceResponse (center scale : ℝ) : Measure ℝ :=
  if scale = 0 then Measure.dirac center
  else (volume : Measure ℝ).withDensity
    (fun x => ENNReal.ofReal (1 / (2 * scale) * Real.exp (-|x - center| / scale)))

def claim_2 : Prop :=
  ∀ (D : Type) (n : ℕ) (f : (Fin n → D) → ℝ) (sensitivity eps : ℝ),
    IsGreatest {r | ∃ z z', plNeighbor z z' ∧ r = |f z - f z'|} sensitivity →
    0 < eps → ∀ z z', plNeighbor z z' → ∀ S : Set ℝ,
      plLaplaceResponse (f z) (sensitivity / eps) S ≤
        ENNReal.ofReal (Real.exp eps) * plLaplaceResponse (f z') (sensitivity / eps) S

theorem prove_claim_2 : claim_2 := by
  intro D n f sensitivity eps gs he z z' adj S
  have bound : |f z - f z'| ≤ sensitivity := gs.2 ⟨z,z',adj,rfl⟩
  have gs0 : 0 ≤ sensitivity := (abs_nonneg _).trans bound
  by_cases gz : sensitivity = 0
  · have eq : f z = f z' := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (gz ▸ bound) (abs_nonneg _)))
    rw [eq]
    have m : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp eps) := by
      have p : (1 : ℝ) ≤ Real.exp eps := by
        simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr he.le : Real.exp 0 ≤ Real.exp eps)
      simpa using ENNReal.ofReal_le_ofReal p
    apply le_trans _ (mul_le_mul_of_nonneg_right m (by simp))
    rw [one_mul]
  · let sc := sensitivity / eps
    have scp : 0 < sc := div_pos (lt_of_le_of_ne gs0 (Ne.symm gz)) he
    have scaleEq : eps * sc = sensitivity := by
      dsimp only [sc]
      field_simp
    have shift (x : ℝ) : -|x - f z| / sc ≤ eps + -|x - f z'| / sc := by
      have tri := abs_sub_le x (f z) (f z')
      have q := (div_le_div_iff_of_pos_right scp).mpr (show |x - f z'| ≤ |x - f z| + sensitivity by linarith)
      have scInv : sensitivity / sc = eps := (div_eq_iff scp.ne').mpr scaleEq.symm
      rw [add_div, scInv] at q
      rw [neg_div, neg_div]
      linarith
    simp only [plLaplaceResponse, show sensitivity / eps ≠ 0 from scp.ne', if_false,
      withDensity_apply']
    rw [← lintegral_const_mul' (ENNReal.ofReal (Real.exp eps)) _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    change ENNReal.ofReal (1/(2*sc)*Real.exp (-|x-f z|/sc)) ≤
      ENNReal.ofReal (Real.exp eps) * ENNReal.ofReal (1/(2*sc)*Real.exp (-|x-f z'|/sc))
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (shift x)) (by positivity)


open scoped BigOperators

abbrev PlParity (d : ℕ) := Fin d → ZMod 2

def plParityValue {d : ℕ} (x h : PlParity d) : ZMod 2 := ∑ j, x j * h j

lemma plParityValueAdd {d : ℕ} (x u v : PlParity d) :
    plParityValue x (u+v) = plParityValue x u + plParityValue x v := by
  simp [plParityValue, mul_add,Finset.sum_add_distrib]

lemma plBitAddSelf : ∀ b : ZMod 2, b+b=0 := by decide

lemma plBitFlip : ∀ q u v : ZMod 2, u = q → v ≠ q → q + (u+v) ≠ q := by decide

lemma plBitFlipBack : ∀ q u v a : ZMod 2, u = q → v ≠ q → a ≠ q → a + (u+v) = q := by decide

noncomputable def plParitySolutions {n d : ℕ} (z : Fin n → PlParity d × ZMod 2)
    (T : Finset (Fin n)) : Finset (PlParity d) := by
  classical
  exact Finset.univ.filter (fun h => ∀ j ∈ T, plParityValue (z j).1 h = (z j).2)

lemma plParitySolutionsMem {n d : ℕ} (z : Fin n → PlParity d × ZMod 2)
    (T : Finset (Fin n)) (h : PlParity d) :
    h ∈ plParitySolutions z T ↔ ∀ j ∈ T, plParityValue (z j).1 h = (z j).2 := by
  classical
  simp [plParitySolutions]

lemma plParitySolutionsInsert {n d : ℕ} (z : Fin n → PlParity d × ZMod 2)
    (T : Finset (Fin n)) (h : PlParity d) (i : Fin n) :
    h ∈ plParitySolutions z (insert i T) ↔
      plParityValue (z i).1 h = (z i).2 ∧ h ∈ plParitySolutions z T := by
  simp [plParitySolutionsMem]

lemma plParityHalf {n d : ℕ} (z : Fin n → PlParity d × ZMod 2)
    (T : Finset (Fin n)) (i : Fin n) (goodWitness : PlParity d)
    (hg : goodWitness ∈ plParitySolutions z (insert i T)) :
    (plParitySolutions z T).card ≤ 2*(plParitySolutions z (insert i T)).card := by
  classical
  let all := plParitySolutions z T
  let good := plParitySolutions z (insert i T)
  let bad := all \ good
  have sub : good ⊆ all := fun x hx => ((plParitySolutionsInsert z T x i).mp hx).2
  have sum : bad.card + good.card = all.card := Finset.card_sdiff_add_card_eq_card sub
  by_cases e : bad = ∅
  · simp [e] at sum
    change all.card ≤ 2*good.card
    omega
  obtain ⟨badWitness,hb⟩ := Finset.nonempty_iff_ne_empty.mpr e
  let move (a : PlParity d) : PlParity d := a + (goodWitness + badWitness)
  have inv (a : PlParity d) : move (move a) = a := by
    funext j
    change a j + (goodWitness j + badWitness j) + (goodWitness j + badWitness j) = a j
    rw [add_assoc, plBitAddSelf, add_zero]
  have hbt : badWitness ∈ all := (Finset.mem_sdiff.mp hb).1
  have hgi : plParityValue (z i).1 goodWitness = (z i).2 := ((plParitySolutionsInsert z T _ i).mp hg).1
  have hbi : plParityValue (z i).1 badWitness ≠ (z i).2 := by
    intro hi
    exact (Finset.mem_sdiff.mp hb).2 ((plParitySolutionsInsert z T _ i).mpr ⟨hi,hbt⟩)
  have gt : goodWitness ∈ all := sub hg
  have old (a : PlParity d) (ha : a ∈ all) : move a ∈ all := by
    apply (plParitySolutionsMem z T _).mpr
    intro j hj
    dsimp [move]
    rw [plParityValueAdd,plParityValueAdd,
      (plParitySolutionsMem z T _).mp ha j hj,
      (plParitySolutionsMem z T _).mp gt j hj,
      (plParitySolutionsMem z T _).mp hbt j hj,
      plBitAddSelf,add_zero]
  have goodBad (a : PlParity d) (ha : a ∈ good) : move a ∈ bad := by
    refine Finset.mem_sdiff.mpr ⟨old a (sub ha),?_⟩
    intro hb'
    have one := ((plParitySolutionsInsert z T _ i).mp ha).1
    have two := ((plParitySolutionsInsert z T _ i).mp hb').1
    rw [show plParityValue (z i).1 (move a) =
      plParityValue (z i).1 a + (plParityValue (z i).1 goodWitness + plParityValue (z i).1 badWitness) by
        simp [move,plParityValueAdd]] at two
    rw [one] at two
    exact plBitFlip _ _ _ hgi hbi two
  have badGood (a : PlParity d) (ha : a ∈ bad) : move a ∈ good := by
    have ⟨ha₀,ha₁⟩ := Finset.mem_sdiff.mp ha
    have hi : plParityValue (z i).1 a ≠ (z i).2 := by
      intro q
      exact ha₁ ((plParitySolutionsInsert z T _ i).mpr ⟨q,ha₀⟩)
    exact (plParitySolutionsInsert z T _ i).mpr
      ⟨by simpa only [move,plParityValueAdd] using plBitFlipBack _ _ _ _ hgi hbi hi,old a ha₀⟩
  have cards : good.card = bad.card := Finset.card_bij (fun a _ => move a) goodBad
    (fun a _ b _ h => (inv a).symm.trans ((congrArg move h).trans (inv b)))
    (fun b hb => ⟨move b,badGood b hb,inv b⟩)
  change all.card ≤ 2*good.card
  omega

noncomputable def plParityUniformOutput {n d : ℕ} (z : Fin n → PlParity d × ZMod 2)
    (T : Finset (Fin n)) (h : PlParity d) : ℝ := by
  classical
  exact if h ∈ plParitySolutions z T then 1 / (plParitySolutions z T).card else 0

lemma plParityUniformBound {n d : ℕ} (z : Fin n → PlParity d × ZMod 2)
    (T : Finset (Fin n)) (i : Fin n) (h : PlParity d) :
    plParityUniformOutput z (insert i T) h ≤ 2 * plParityUniformOutput z T h := by
  classical
  unfold plParityUniformOutput
  by_cases hNew : h ∈ plParitySolutions z (insert i T)
  · have hOld := ((plParitySolutionsInsert z T h i).mp hNew).2
    have pNew : 0 < ((plParitySolutions z (insert i T)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨h,hNew⟩
    have pOld : 0 < ((plParitySolutions z T).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨h,hOld⟩
    simp only [if_pos hNew,if_pos hOld,mul_one_div,mul_one]
    exact (div_le_div_iff₀ pNew pOld).mpr (by
      simpa using (show ((plParitySolutions z T).card : ℝ) ≤ 2*((plParitySolutions z (insert i T)).card : ℝ)
        by exact_mod_cast plParityHalf z T i h hNew))
  · simp only [if_neg hNew]
    split_ifs <;> positivity

noncomputable def plParityConditionalMass {n d : ℕ} (z : Fin n → PlParity d × ZMod 2)
    (eps : ℝ) (i : Fin n) (h : PlParity d) (includeEntry : Bool) : ℝ :=
  let p := eps/4
  let rest := Finset.univ.erase i
  ∑ T ∈ rest.powerset,
    (p^T.card * (1-p)^(rest.card-T.card)) * ((1/2) *
      plParityUniformOutput z (if includeEntry then insert i T else T) h)

def claim_8 : Prop :=
  ∀ (n d : ℕ) (z : Fin n → PlParity d × ZMod 2) (eps : ℝ) (i : Fin n) (h : PlParity d),
    0 < eps → eps < 4 →
    0 < plParityConditionalMass z eps i h false →
    plParityConditionalMass z eps i h true / plParityConditionalMass z eps i h false ≤ 2

lemma plParityMassCross {n d : ℕ} (z : Fin n → PlParity d × ZMod 2)
    (eps : ℝ) (he : 0 < eps) (he' : eps ≤ 4) (i : Fin n) (h : PlParity d) :
    plParityConditionalMass z eps i h true ≤ 2 * plParityConditionalMass z eps i h false := by
  unfold plParityConditionalMass
  simp only [Bool.true_eq,if_true,Bool.false_eq_true,if_false]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T _
  have hb : 0 ≤ 1 - eps/4 := by linarith
  have hh := plParityUniformBound z T i h
  calc
    _ ≤ (eps / 4) ^ T.card * (1 - eps / 4) ^ ((Finset.univ.erase i).card - T.card) *
        ((1 / 2) * (2 * plParityUniformOutput z T h)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by norm_num)) (by positivity)
    _ = _ := by ring

theorem prove_claim_8 : claim_8 := by
  intro n d z eps i h he he' pos
  exact (div_le_iff₀ pos).mpr (plParityMassCross z eps he he'.le i h)

def plDistWeight {X : Type*} [Fintype X] (w : X → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ (∑ x, w x) = 1

noncomputable def plTrueParityError {d : ℕ} (w : PlParity d → ℝ)
    (target h : PlParity d) : ℝ := by
  classical
  exact ∑ x, if plParityValue x target ≠ plParityValue x h then w x else 0

def plRetainedWeight {X : Type*} (w : X → ℝ) (p : ℝ) : Option X → ℝ
  | none => 1-p
  | some x => p*w x

def plRetainedAgree {d : ℕ} (target h : PlParity d) : Option (PlParity d) → Prop
  | none => True
  | some x => plParityValue x target = plParityValue x h

noncomputable def plRetainedSolutions {n d : ℕ} (target : PlParity d)
    (sample : Fin n → Option (PlParity d)) : Finset (PlParity d) := by
  classical
  exact Finset.univ.filter fun h => ∀ i, plRetainedAgree target h (sample i)

noncomputable def plUtilityRunChance {n d : ℕ} (w : PlParity d → ℝ) (p α : ℝ)
    (target : PlParity d) : ℝ := by
  classical
  exact (1/2) * ∑ sample : Fin n → Option (PlParity d),
    (∏ i, plRetainedWeight w p (sample i)) *
      ((plRetainedSolutions target sample).filter (fun h => plTrueParityError w target h ≤ α)).card /
      (plRetainedSolutions target sample).card

lemma plRetainedSum {X : Type*} [Fintype X] (w : X → ℝ) (p : ℝ) (hw : plDistWeight w) :
    (∑ x, plRetainedWeight w p x) = 1 := by
  classical
  rw [Fintype.sum_option]
  change (1-p) + ∑ x, p*w x = 1
  rw [← Finset.mul_sum,hw.2]
  ring

lemma plRetainedNonneg {X : Type*} [Fintype X] (w : X → ℝ) (p : ℝ) (hp : 0≤p) (hp' : p≤1)
    (hw : plDistWeight w) (x : Option X) : 0 ≤ plRetainedWeight w p x := by
  rcases x with _ | x
  · simpa [plRetainedWeight] using sub_nonneg.mpr hp'
  · exact mul_nonneg hp (hw.1 x)

noncomputable def plConsistentRetainedWeight {d : ℕ} (w : PlParity d → ℝ) (p : ℝ)
    (target h : PlParity d) (x : Option (PlParity d)) : ℝ := by
  classical
  exact if plRetainedAgree target h x then plRetainedWeight w p x else 0

lemma plRetainedConsistentSum {d : ℕ} (w : PlParity d → ℝ) (p : ℝ) (hw : plDistWeight w)
    (target h : PlParity d) :
    (∑ x, plConsistentRetainedWeight w p target h x) = 1-p*plTrueParityError w target h := by
  classical
  rw [Fintype.sum_option]
  unfold plTrueParityError
  have noneMass : plConsistentRetainedWeight w p target h none = 1-p := by
    unfold plConsistentRetainedWeight
    rw [if_pos (show plRetainedAgree target h none from trivial)]
    rfl
  have point (x : PlParity d) : plConsistentRetainedWeight w p target h (some x) =
        p*(w x - (if plParityValue x target ≠ plParityValue x h then w x else 0)) := by
    unfold plConsistentRetainedWeight
    by_cases q : plParityValue x target = plParityValue x h
    · rw [if_pos (show plRetainedAgree target h (some x) from q)]
      simp [q,plRetainedWeight]
    · rw [if_neg (show ¬ plRetainedAgree target h (some x) from q)]
      simp [q]
  rw [noneMass]
  simp_rw [point, ← Finset.mul_sum,Finset.sum_sub_distrib,hw.2]
  ring

lemma plRetainedProbabilityFor {d n : ℕ} (w : PlParity d → ℝ) (p : ℝ) (hw : plDistWeight w)
    (target h : PlParity d) :
    (∑ s : Fin n → Option (PlParity d),
      (∏ i, plRetainedWeight w p (s i)) * (if h ∈ plRetainedSolutions target s then 1 else 0)) =
      (1-p*plTrueParityError w target h)^n := by
  classical
  have point (s : Fin n → Option (PlParity d)) :
      (∏ i, plRetainedWeight w p (s i)) * (if h ∈ plRetainedSolutions target s then 1 else 0) =
        ∏ i, plConsistentRetainedWeight w p target h (s i) := by
    by_cases ha : ∀ i, plRetainedAgree target h (s i)
    · simp only [plRetainedSolutions,Finset.mem_filter,Finset.mem_univ,true_and,if_pos ha,mul_one]
      exact Finset.prod_congr rfl (fun i _ => (if_pos (ha i)).symm)
    · push_neg at ha
      obtain ⟨i,hi⟩ := ha
      have hm : h ∉ plRetainedSolutions target s := by
        simp [plRetainedSolutions]
        exact ⟨i,hi⟩
      rw [if_neg hm,mul_zero]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  simp_rw [point, ← Fintype.prod_sum]
  simp [plRetainedConsistentSum w p hw target h]

lemma plUtilitySampleBound {d n : ℕ} (w : PlParity d → ℝ) (α : ℝ)
    (target : PlParity d) (s : Fin n → Option (PlParity d)) :
    (1:ℝ) - (∑ h : PlParity d,
        if α < plTrueParityError w target h ∧ h ∈ plRetainedSolutions target s then 1 else 0) ≤
      (((plRetainedSolutions target s).filter (fun h => plTrueParityError w target h ≤ α)).card : ℝ) /
        (plRetainedSolutions target s).card := by
  classical
  let S := plRetainedSolutions target s
  by_cases e : ∃ h, α < plTrueParityError w target h ∧ h ∈ S
  · obtain ⟨h,hh⟩ := e
    have hh' : (1:ℝ) ≤ ∑ h : PlParity d, if α < plTrueParityError w target h ∧ h ∈ S then 1 else 0 :=
      (show (1:ℝ) = (if α < plTrueParityError w target h ∧ h∈S then 1 else 0) by rw [if_pos hh]).le.trans
        (Finset.single_le_sum (f := fun a => if α < plTrueParityError w target a ∧ a ∈ S then (1:ℝ) else 0)
          (fun a _ => by split_ifs <;> norm_num) (Finset.mem_univ h))
    exact (sub_nonpos.mpr hh').trans (by positivity)
  · have allGood : S.filter (fun h => plTrueParityError w target h ≤ α) = S := by
      apply Finset.filter_true_of_mem
      intro h hm
      exact le_of_not_gt (fun bad => e ⟨h,bad,hm⟩)
    have Spos : 0 < (S.card:ℝ) := by
      apply Nat.cast_pos.mpr
      apply Finset.card_pos.mpr
      refine ⟨target,?_⟩
      simp only [S,plRetainedSolutions,Finset.mem_filter,Finset.mem_univ,true_and]
      intro i
      cases s i <;> simp [plRetainedAgree]
    change _ ≤ ((S.filter (fun h => plTrueParityError w target h ≤ α)).card : ℝ) / S.card
    rw [allGood,div_self Spos.ne']
    have E (h : PlParity d) : ¬ (α < plTrueParityError w target h ∧ h ∈ S) := fun h₀ => e ⟨h,h₀⟩
    simp [S] at E
    simp [E]

def claim_6 : Prop :=
  ∀ (d n : ℕ) (w : PlParity d → ℝ) (target : PlParity d) (eps α : ℝ),
    plDistWeight w → 0 < eps → eps ≤ 4 → 0 < α → α < 1/2 →
    (8 / (eps*α)) * ((d:ℝ)*Real.log 2 + Real.log 4) ≤ (n:ℝ) →
    1/4 ≤ plUtilityRunChance (n := n) w (eps/4) α target

theorem prove_claim_6 : claim_6 := by
  intro d n w target eps α hw he he' ha ha' lb
  classical
  let p := eps/4
  let P (s : Fin n → Option (PlParity d)) : ℝ := ∏ i, plRetainedWeight w p (s i)
  let W (s : Fin n → Option (PlParity d)) (h : PlParity d) : ℝ :=
    if α < plTrueParityError w target h ∧ h ∈ plRetainedSolutions target s then 1 else 0
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp' : p ≤ 1 := by dsimp [p]; linarith
  have pnonneg (s) : 0 ≤ P s := Finset.prod_nonneg (fun i _ => plRetainedNonneg _ _ hp hp' hw _)
  have ptotal : (∑ s, P s) = 1 := by
    simp only [P,← Fintype.prod_sum,plRetainedSum w p hw,Finset.prod_const_one]
  have ev (h : PlParity d) : (∑ s, P s * W s h) ≤ Real.exp (-(n:ℝ)*p*α) := by
    by_cases bad : α < plTrueParityError w target h
    · simp only [W,bad,true_and,P,plRetainedProbabilityFor w p hw target h]
      have np : 0 ≤ 1-p*plTrueParityError w target h := by
        rw [← plRetainedConsistentSum w p hw target h]
        apply Finset.sum_nonneg
        intro x _
        unfold plConsistentRetainedWeight
        split_ifs
        · exact plRetainedNonneg _ _ hp hp' hw _
        · exact le_rfl
      have step : 1-p*plTrueParityError w target h ≤ Real.exp (-p*α) := by
        apply le_trans _ (Real.add_one_le_exp (-p*α))
        have h := mul_le_mul_of_nonneg_left bad.le hp
        linarith
      calc
        _ ≤ Real.exp (-p*α)^n := pow_le_pow_left₀ np step n
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    · simp only [W,bad,false_and,if_false,mul_zero,Finset.sum_const_zero]
      exact Real.exp_nonneg _
  have sumBound : (∑ h, ∑ s, P s * W s h) ≤ 1/2 := by
    have bnd : (n:ℝ)*p*α ≥ (d:ℝ)*Real.log 2 + Real.log 2 := by
      have lb' : 8*((d:ℝ)*Real.log 2 + Real.log 4) ≤ (n:ℝ)*(eps*α) := by
        apply (div_le_iff₀ (mul_pos he ha)).mp
        convert lb using 1 <;> ring
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have h4 : Real.log 4 = Real.log 2 + Real.log 2 := by
        rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
      unfold p
      nlinarith [mul_nonneg (Nat.cast_nonneg' d : (0:ℝ) ≤ d) h2]
    calc
      _ ≤ ∑ _h : PlParity d, Real.exp (-(n:ℝ)*p*α) := Finset.sum_le_sum (fun h _ => ev h)
      _ = (2:ℝ)^d * Real.exp (-(n:ℝ)*p*α) := by simp [PlParity,Fintype.card_pi,ZMod.card,nsmul_eq_mul]
      _ = Real.exp ((d:ℝ)*Real.log 2 + (-(n:ℝ)*p*α)) := by
        rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num)]
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num
  have fact : (1/2:ℝ) ≤ ∑ s,
      P s * (((plRetainedSolutions target s).filter (fun h => plTrueParityError w target h ≤ α)).card /
               (plRetainedSolutions target s).card) := by
    calc
      _ ≤ 1 - ∑ h, ∑ s, P s * W s h := by linarith
      _ = ∑ s, P s * (1 - ∑ h, W s h) := by
        simp_rw [mul_sub,mul_one,Finset.mul_sum,Finset.sum_sub_distrib,ptotal]
        rw [Finset.sum_comm]
      _ ≤ _ := Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left
        (plUtilitySampleBound w α target s) (pnonneg s))
  unfold plUtilityRunChance
  simp_rw [mul_div_assoc]
  linarith

open scoped BigOperators

noncomputable def plParityOutputAfterSet {n d : ℕ} (z : Fin n → PlParity d × ZMod 2)
    (T : Finset (Fin n)) : Option (PlParity d) → ℝ := by
  classical
  exact fun o => match o with
    | some h => (1/2) * plParityUniformOutput z T h
    | none => if plParitySolutions z T = ∅ then 1 else 1/2

noncomputable def plParityRunProbability {n d : ℕ} (eps : ℝ)
    (z : Fin n → PlParity d × ZMod 2) (o : Option (PlParity d)) : ℝ :=
  let p := eps/4
  let rows : Finset (Fin n) := Finset.univ
  ∑ T ∈ rows.powerset,
    (p^T.card * (1-p)^(rows.card-T.card)) * plParityOutputAfterSet z T o

def claim_7 : Prop :=
  ∀ (n d : ℕ) (eps : ℝ), 0 < eps → eps ≤ 4 →
    plFinitePrivate (n := n) eps (plParityRunProbability (d := d) eps)

lemma plParityAtFullRate {d : ℕ} (z : Fin 1 → PlParity d × ZMod 2) (o : Option (PlParity d)) :
    plParityRunProbability 4 z o = plParityOutputAfterSet z {0} o := by
  classical
  have univ : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  have subsets : ({0} : Finset (Fin 1)).powerset = {∅,{0}} := by decide
  simp [plParityRunProbability,univ,subsets]

theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  let z : Fin 1 → PlParity 1 × ZMod 2 := fun _ => (fun _ => 1,0)
  let z' : Fin 1 → PlParity 1 × ZMod 2 := fun _ => (fun _ => 1,1)
  let out : PlParity 1 := fun _ => 0
  have adj : plNeighbor z z' := by
    refine ⟨0,by decide,?_⟩
    intro j hj
    exact False.elim (hj (Subsingleton.elim _ _))
  have inZ : out ∈ plParitySolutions z {0} := by
    simp [plParitySolutionsMem,z,out,plParityValue]
  have outZ' : out ∉ plParitySolutions z' {0} := by
    intro mem
    have q := (plParitySolutionsMem z' {0} out).mp mem 0 (by simp)
    exact (show ¬ plParityValue (fun _ : Fin 1 => 1) out = 1 by decide) q
  have zero : plParityOutputAfterSet z' {0} (some out) = 0 := by
    simp [plParityOutputAfterSet,plParityUniformOutput,outZ']
  have pos : 0 < plParityOutputAfterSet z {0} (some out) := by
    have hs : 0 < (plParitySolutions z {0}).card := Finset.card_pos.mpr ⟨out,inZ⟩
    simp only [plParityOutputAfterSet,plParityUniformOutput,if_pos inZ]
    have hp : 0 < ((plParitySolutions z {0}).card : ℝ) := by exact_mod_cast hs
    positivity
  have goal := h 1 1 4 (by norm_num) le_rfl z z' adj {some out}
  rw [Finset.sum_singleton,Finset.sum_singleton,plParityAtFullRate,plParityAtFullRate,zero,mul_zero] at goal
  exact not_le_of_gt pos goal



open scoped BigOperators ENNReal

abbrev PsParityKey (d : ℕ) := Fin d → ZMod 2
abbrev PsParityDb (d n : ℕ) := Fin n → PsParityKey d × ZMod 2
abbrev PsParityResult (d : ℕ) := Option (PsParityKey d)

def psParity {d : ℕ} (r x : PsParityKey d) : ZMod 2 := ∑ i, r i * x i

noncomputable def psPrintedK (β : ℝ) : ℤ :=
  ⌈Real.log (1/(β/2)) / Real.log (3/4:ℝ)⌉

theorem psPrintedKNegative (β : ℝ) (hβ : 0 < β) (hβ₁ : β < 1) : psPrintedK β ≤ -1 := by
  apply Int.ceil_le.mpr
  have hbase : Real.log (3/4:ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  norm_num only [Int.cast_neg,Int.cast_one]
  apply (div_le_iff_of_neg hbase).mpr
  have hadmissible : (4/3 : ℝ) ≤ 1/(β/2) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hl := Real.log_le_log (show 0 < (4/3:ℝ) by norm_num) hadmissible
  rw [show (4/3:ℝ) = (3/4:ℝ)⁻¹ by norm_num, Real.log_inv] at hl
  linarith

noncomputable def psPrintedTrainSize (d : ℕ) (c ε α : ℝ) : ℝ := c*d/(ε*(α/5))
noncomputable def psPrintedTestSize (k : ℤ) (c' ε α β : ℝ) : ℝ :=
  c'*(k:ℝ)/((α/5)*ε)*Real.log ((k:ℝ)/(β/2))

def psPrintedStageOne (d : ℕ) (c c' ε α β : ℝ) (k m s : ℕ) : Prop :=
  (k:ℤ) = psPrintedK β ∧ 0 < (k:ℝ)/(β/2) ∧
  (m:ℝ) = psPrintedTrainSize d c ε α ∧ (s:ℝ) = psPrintedTestSize (k:ℤ) c' ε α β

theorem psStageOneImpossible {d : ℕ} {c c' ε α β : ℝ} {k m s : ℕ}
    (hβ : 0 < β) (hβ₁ : β < 1) : ¬ psPrintedStageOne d c c' ε α β k m s := by
  intro H
  have hk := psPrintedKNegative β hβ hβ₁
  rw [← H.1] at hk
  exact (not_le_of_gt (show (-1:ℤ) < (k:ℤ) by omega)) hk

structure PsAmplifier where
  law : (d n : ℕ) → ℝ → ℝ → ℝ → PsParityDb d n → PMF (PsParityResult d)
  time : (d n : ℕ) → ℝ → ℝ → ℝ → PsParityDb d n → ℝ

noncomputable def psAlgorithmABaseline {d n : ℕ} (ε : ℝ) (z : PsParityDb d n)
    (S : Finset (Fin n)) : Finset (PsParityKey d) := by
  classical
  exact Finset.univ.filter fun r => ∀ i ∈ S, psParity r (z i).1 = (z i).2

noncomputable def psAlgorithmAMass {d n : ℕ} (ε : ℝ) (z : PsParityDb d n)
    (out : PsParityResult d) : ℝ≥0∞ := by
  classical
  exact (if out = none then 1/2 else 0) + (1/2 : ℝ≥0∞) *
    ∑ S : Finset (Fin n),
      (∏ i : Fin n, ENNReal.ofReal (if i ∈ S then ε/4 else 1-ε/4)) *
      let H := psAlgorithmABaseline ε z S
      (if H = ∅ then (if out = none then 1 else 0) else
        (if ∃ r ∈ H, out = some r then (H.card:ℝ≥0∞)⁻¹ else 0))

def psPrintedAmplifierAt (A : PsAmplifier) (d n : ℕ) (c c' ε α β : ℝ) : Prop :=
  ∃ k m s : ℕ, psPrintedStageOne d c c' ε α β k m s ∧
    (∀ z : PsParityDb d n, n ≤ k*m+s → A.law d n ε α β z none = 1)

def psPrintedAmplifier (A : PsAmplifier) : Prop :=
  ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ d n : ℕ, ∀ ε α β : ℝ,
    0 < d → 0 < n → 0 < ε → 0 < α → α < 1 → 0 < β → β < 1 →
    psPrintedAmplifierAt A d n c c' ε α β

theorem psNoPrintedAmplifier (A : PsAmplifier) : ¬ psPrintedAmplifier A := by
  rintro ⟨c,c',_,_,H⟩
  obtain ⟨k,m,s,G,_⟩ := H 1 1 (1/2) (1/4) (1/8) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact psStageOneImpossible (by norm_num) (by norm_num) G

noncomputable def psParityError {d : ℕ} (μ : PMF (PsParityKey d)) (r h : PsParityKey d) : ℝ≥0∞ :=
  ∑ x, if psParity r x ≠ psParity h x then μ x else 0

noncomputable def psParitySuccess (A : PsAmplifier) {d n : ℕ} (ε α β : ℝ)
    (μ : PMF (PsParityKey d)) (r : PsParityKey d) : ℝ≥0∞ := by
  classical
  exact ∑ x : Fin n → PsParityKey d, (∏ i, μ (x i)) *
    ∑ h : PsParityKey d, if ENNReal.ofReal α < psParityError μ r h then 0 else
      A.law d n ε α β (fun i => (x i,psParity r (x i))) (some h)

noncomputable def psPrintedSampleBound (C : ℝ) (d : ℕ) (ε α β : ℝ) : ℝ :=
  C * (d * Real.log (1/β)/(ε*α))

def psParityPACBound (A : PsAmplifier) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ d n : ℕ, ∀ ε α β : ℝ, ∀ μ : PMF (PsParityKey d), ∀ r : PsParityKey d,
    0 < d → 0 < n → 0 < ε → 0 < α → α < 1 → 0 < β → β < 1 →
    psPrintedSampleBound C d ε α β ≤ n → ENNReal.ofReal (1-β) ≤ psParitySuccess A (n := n) ε α β μ r

def psParityDP (A : PsAmplifier) : Prop :=
  ∀ d n : ℕ, ∀ ε α β : ℝ, 0 < d → 0 < n → 0 < ε → 0 < α → α < 1 → 0 < β → β < 1 →
    ∀ z z' : PsParityDb d n, (∃ i, ∀ j, j ≠ i → z j = z' j) →
    ∀ o, A.law d n ε α β z o ≤ ENNReal.ofReal (Real.exp ε) * A.law d n ε α β z' o

def psAStarPolynomial (A : PsAmplifier) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ d n ε α β z,
    0 < d → 0 < n → 0 < ε → 0 < α → α < 1 → 0 < β → β < 1 →
    A.time d n ε α β z ≤ C*(1+d+1/ε+1/α+Real.log (1/β))^p

def psPrintedPrivateParity : Prop :=
  ∃ A, psPrintedAmplifier A ∧ psParityPACBound A ∧ psParityDP A ∧ psAStarPolynomial A

def psPrintedAmplifierPrivacy : Prop := ∃ A, psPrintedAmplifier A ∧ psParityDP A

def psPrintedAmplifierUtility : Prop := ∃ A, psPrintedAmplifier A ∧ psParityPACBound A

theorem psRefutePrintedPrivateParity : ¬ psPrintedPrivateParity :=
  fun ⟨A,h,_,_,_⟩ => psNoPrintedAmplifier A h

theorem psRefutePrintedAmplifierPrivacy : ¬ psPrintedAmplifierPrivacy :=
  fun ⟨A,h,_⟩ => psNoPrintedAmplifier A h

theorem psRefutePrintedAmplifierUtility : ¬ psPrintedAmplifierUtility :=
  fun ⟨A,h,_⟩ => psNoPrintedAmplifier A h

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable def psHalf : ℝ≥0∞ := ENNReal.ofReal (1/2)

noncomputable def psLaplace (scale : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (1/(2*scale)*Real.exp (-|x|/scale)))

instance psSFinitelaplace (scale : ℝ) : SFinite (psLaplace scale) := by
  unfold psLaplace
  infer_instance

noncomputable def psSampleSum (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | 1 => μ
  | n+2 => Measure.map (fun xy : ℝ × ℝ => xy.1+xy.2) ((psSampleSum μ (n+1)).prod μ)

noncomputable def psAg (μ : Measure ℝ) (n : ℕ) (b ε : ℝ) : Measure ℝ :=
  Measure.map (fun xy : ℝ × ℝ => (xy.1+xy.2)/(n:ℝ))
    ((psSampleSum μ n).prod (psSampleSum (psLaplace (2*b/ε)) n))

noncomputable def psSamplesOne (c β b ε τ : ℝ) : ℝ :=
  c * (Real.log (1/β) * b^2 / (ε^2 * τ^2))

def psOneLocalSQUtility : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ b ε τ β : ℝ, ∀ μ : Measure ℝ, ∀ [IsProbabilityMeasure μ],
    0 < n → 0 < b → 0 < ε → 0 < τ → τ < 1 → 0 < β → β < 1 →
    (∀ᵐ x ∂μ, x ∈ Icc (-b) b) → psSamplesOne c β b ε τ ≤ n →
    ENNReal.ofReal (1-β) ≤ (psAg μ n b ε) {a | |a-(∫ x, x ∂μ)| ≤ τ}

theorem psLaplaceLeft (scale : ℝ) (hs : 0 < scale) : psLaplace scale (Iio 0) ≤ psHalf := by
  refine (measure_mono (Iio_subset_Iic_self (a := (0:ℝ)))).trans ?_
  rw [psLaplace, withDensity_apply _ measurableSet_Iic]
  have e : (fun x : ℝ => 1/(2*scale)*Real.exp (-|x|/scale)) =ᵐ[volume.restrict (Iic (0:ℝ))]
      (fun x => 1/(2*scale)*Real.exp (scale⁻¹*x)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Iic (a := (0:ℝ)))] with x hx
    simp only [mem_Iic] at hx
    rw [abs_of_nonpos hx,neg_neg,div_eq_mul_inv x scale,mul_comm x scale⁻¹]
  have eq := lintegral_congr_ae (e.fun_comp ENNReal.ofReal)
  simp only [Function.comp_apply] at eq
  rw [eq, ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Iic (inv_pos.mpr hs) 0).const_mul _)]
  · rw [integral_const_mul, integral_exp_mul_Iic (inv_pos.mpr hs)]
    have hcalc : 1/(2*scale)*(Real.exp (scale⁻¹*0)/scale⁻¹) = 1/2 := by
      simp only [mul_zero,Real.exp_zero,div_inv_eq_mul,one_mul]
      field_simp [hs.ne']
    rw [hcalc,psHalf]
  · exact Filter.Eventually.of_forall (fun x => by positivity)

theorem psLaplaceRight (scale : ℝ) (hs : 0 < scale) : psLaplace scale (Ioi 0) ≤ psHalf := by
  rw [psLaplace, withDensity_apply _ measurableSet_Ioi]
  have e : (fun x : ℝ => 1/(2*scale)*Real.exp (-|x|/scale)) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun x => 1/(2*scale)*Real.exp ((-scale⁻¹)*x)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    simp only [mem_Ioi] at hx
    rw [abs_of_nonneg hx.le,div_eq_mul_inv (-x) scale,mul_comm (-x) scale⁻¹]
    ring
  have eq := lintegral_congr_ae (e.fun_comp ENNReal.ofReal)
  simp only [Function.comp_apply] at eq
  have hn : -scale⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hs)
  rw [eq, ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi hn 0).const_mul _)]
  · rw [integral_const_mul, integral_exp_mul_Ioi hn]
    have hcalc : 1/(2*scale)*(-Real.exp ((-scale⁻¹)*0)/(-scale⁻¹)) = 1/2 := by
      simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, div_inv_eq_mul, one_mul]
      field_simp [hs.ne']
    rw [hcalc,psHalf]
  · exact Filter.Eventually.of_forall (fun x => by positivity)

noncomputable def psSymmetricBit : Measure ℝ :=
  psHalf • (Measure.dirac 1 + Measure.dirac (-1))

theorem psHalfAddHalf : psHalf + psHalf = 1 := by
  rw [psHalf, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem psSymmetricBitProbability : IsProbabilityMeasure psSymmetricBit := by
  constructor
  simp only [psSymmetricBit,smul_apply,add_apply,measure_univ,smul_eq_mul,mul_add,mul_one]
  exact psHalfAddHalf

theorem psSymmetricBitMean : (∫ x : ℝ, x ∂psSymmetricBit) = 0 := by
  rw [psSymmetricBit, integral_smul_measure, integral_add_measure]
  · simp [integral_dirac]
  · exact integrable_dirac (by simp)
  · exact integrable_dirac (by simp)

theorem psSymmetricBitSupport : ∀ᵐ x ∂psSymmetricBit, x ∈ Icc (-1) 1 := by
  rw [ae_iff]
  norm_num [psSymmetricBit,Measure.smul_apply,Measure.add_apply,Measure.dirac_apply',
    measurableSet_Icc.compl]

theorem psExpCheckForLargeEpsilon (c : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ psSamplesOne c (1/4) 1 ε (1/2) ≤ 1 := by
  let M := max (0:ℝ) (4*c*Real.log 4)
  let ε := Real.sqrt (M+1)
  have hm : 0 ≤ M := le_max_left _ _
  have he : 0 < ε := Real.sqrt_pos.mpr (by linarith)
  have hs : ε^2 = M+1 := Real.sq_sqrt (by linarith)
  refine ⟨ε,he,?_⟩
  unfold psSamplesOne
  rw [show (1/(1/4:ℝ)) = 4 by norm_num, hs]
  have hp : 0 < (M+1)*(1/2:ℝ)^2 := by positivity
  have hle : 4*c*Real.log 4 ≤ M := le_max_right _ _
  simp only [one_pow,mul_one]
  rw [← mul_div_assoc, div_le_iff₀ hp]
  norm_num
  linarith

theorem psBitOneFailure (ε : ℝ) (he : 0 < ε) :
    (psAg psSymmetricBit 1 1 ε) {a | |a| ≤ 1/2} ≤ psHalf := by
  have hm : Measurable (fun xy : ℝ × ℝ => (xy.1+xy.2)/(1:ℝ)) := by fun_prop
  have hA : MeasurableSet {a : ℝ | |a| ≤ 1/2} := measurableSet_le (by fun_prop) measurable_const
  simp only [psAg,psSampleSum,Nat.cast_one]
  rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA)]
  unfold psSymmetricBit
  rw [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac', lintegral_dirac']
  · have pp : 0 < 2 * (1:ℝ) / ε := by positivity
    have hpos : (Prod.mk (1:ℝ)) ⁻¹' ((fun xy : ℝ × ℝ => (xy.1+xy.2)/(1:ℝ)) ⁻¹' {a | |a| ≤ 1/2}) ⊆ Iio 0 := by
      intro x hx
      change |(1+x)/1| ≤ 1/2 at hx
      rw [div_one,abs_le] at hx
      exact show x < 0 by linarith [hx.2]
    have hneg : (Prod.mk (-1:ℝ)) ⁻¹' ((fun xy : ℝ × ℝ => (xy.1+xy.2)/(1:ℝ)) ⁻¹' {a | |a| ≤ 1/2}) ⊆ Ioi 0 := by
      intro x hx
      change |(-1+x)/1| ≤ 1/2 at hx
      rw [div_one,abs_le] at hx
      exact show 0 < x by linarith [hx.1]
    have hl := (measure_mono hpos).trans (psLaplaceLeft _ pp)
    have hr := (measure_mono hneg).trans (psLaplaceRight _ pp)
    simp only [smul_eq_mul]
    calc
      _ ≤ psHalf * (psHalf+psHalf) := by gcongr
      _ = _ := by rw [psHalfAddHalf,mul_one]
  · exact measurable_measure_prodMk_left (hm hA)
  · exact measurable_measure_prodMk_left (hm hA)

theorem psRefuteOneLocalSQUtility : ¬ psOneLocalSQUtility := by
  intro H
  obtain ⟨c,_,h⟩ := H
  obtain ⟨ε,he,hcases⟩ := psExpCheckForLargeEpsilon c
  have := psSymmetricBitProbability
  have hs := h 1 1 ε (1/2) (1/4) psSymmetricBit (by decide) (by norm_num) he
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) psSymmetricBitSupport hcases
  rw [psSymmetricBitMean] at hs
  simp only [sub_zero] at hs
  have neq := hs.trans (psBitOneFailure ε he)
  rw [psHalf] at neq
  have bad := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1/2)).1 neq
  norm_num at bad

open MeasureTheory Set
open scoped ENNReal BigOperators

def psTrainingBlock {d n k m s : ℕ} (room : k*m+s < n) (z : PsParityDb d n) (j : Fin k) : PsParityDb d m :=
  fun i => z ⟨j.val*m+i.val, by
    have hi : j.val * m + i.val < (j.val+1)*m := by rw [Nat.succ_mul]; omega
    have hj : (j.val+1)*m ≤ k*m := Nat.mul_le_mul_right m (by omega)
    omega⟩

def psTestBlock {d n k m s : ℕ} (room : k*m+s < n) (z : PsParityDb d n) : PsParityDb d s :=
  fun i => z ⟨k*m+i.val, by omega⟩

noncomputable def psTrainingError {d s : ℕ} (samples : PsParityDb d s) (h : PsParityKey d) : ℝ :=
  (∑ i : Fin s, if psParity h (samples i).1 ≠ (samples i).2 then (1:ℝ) else 0)/(s:ℝ)

noncomputable def psScoreMass {d n k m s : ℕ} (room : k*m+s < n) (z : PsParityDb d n) (ε : ℝ)
    (choose : (Fin k → ℝ) → Fin k) (r : PsParityKey d) : ℝ≥0∞ := by
  classical
  let test := psTestBlock room z
  let noise : Measure (Fin k → ℝ) := Measure.pi (fun _ : Fin k => psLaplace (k/(s*ε)))
  exact ∑ hs : Fin k → PsParityKey d,
    (∏ j : Fin k, psAlgorithmAMass ε (psTrainingBlock room z j) (some (hs j))) *
      noise {η | hs (choose (fun j => psTrainingError test (hs j) + η j)) = r}

def psPrintEntireRun (A : PsAmplifier) (d n : ℕ) (c c' ε α β : ℝ) : Prop :=
  ∃ k m s : ℕ, psPrintedStageOne d c c' ε α β k m s ∧
    (∀ z : PsParityDb d n, n ≤ k*m+s → A.law d n ε α β z none = 1) ∧
    ∀ (room : k*m+s < n), ∃ choose : (Fin k → ℝ) → Fin k,
      (∀ (f : Fin k → ℝ) (j : Fin k), f (choose f) ≤ f j) ∧ ∀ z : PsParityDb d n,
        A.law d n ε α β z none = 0 ∧
        ∀ r : PsParityKey d, A.law d n ε α β z (some r) = psScoreMass room z ε choose r

def psPrintEntireAmplifier (A : PsAmplifier) : Prop :=
  ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ d n : ℕ, ∀ ε α β : ℝ,
    0 < d → 0 < n → 0 < ε → 0 < α → α < 1 → 0 < β → β < 1 →
    psPrintEntireRun A d n c c' ε α β

theorem psLiteralConformance (A : PsAmplifier) (H : psPrintEntireAmplifier A) : psPrintedAmplifier A := by
  obtain ⟨c,c',hc,hc',run⟩ := H
  refine ⟨c,c',hc,hc',?_⟩
  intro d n ε α β hd hn he ha ha' hb hb'
  obtain ⟨k,m,s,stage,halt,_⟩ := run d n ε α β hd hn he ha ha' hb hb'
  exact ⟨k,m,s,stage,halt⟩

def psFullPrintedPrivateParity : Prop :=
  ∃ A, psPrintEntireAmplifier A ∧ psParityPACBound A ∧ psParityDP A ∧ psAStarPolynomial A

def psFullPrintedAmplifierPrivacy : Prop := ∃ A, psPrintEntireAmplifier A ∧ psParityDP A

def psFullPrintedAmplifierUtility : Prop := ∃ A, psPrintEntireAmplifier A ∧ psParityPACBound A

theorem psRefuteFullPrintedPrivateParity : ¬ psFullPrintedPrivateParity :=
  fun ⟨A,h,u,p,t⟩ => psRefutePrintedPrivateParity ⟨A,psLiteralConformance A h,u,p,t⟩

theorem psRefuteFullPrintedAmplifierPrivacy : ¬ psFullPrintedAmplifierPrivacy :=
  fun ⟨A,h,p⟩ => psRefutePrintedAmplifierPrivacy ⟨A,psLiteralConformance A h,p⟩

theorem psRefuteFullPrintedAmplifierUtility : ¬ psFullPrintedAmplifierUtility :=
  fun ⟨A,h,u⟩ => psRefutePrintedAmplifierUtility ⟨A,psLiteralConformance A h,u⟩
open MeasureTheory Set
open scoped ENNReal

structure PsQuery (D : Type) where
  query : D → ℝ
  tolerance : ℝ

inductive PsSqTree (D O : Type) where
  | done (out : O)
  | ask (q : PsQuery D) (next : ℝ → PsSqTree D O)

def psSqRun {D O : Type} (oracle : PsQuery D → ℝ) : PsSqTree D O → O
  | .done out => out
  | .ask q next => psSqRun oracle (next (oracle q))

def psSqBounded {D O : Type} [MeasurableSpace D] (b τ : ℝ) :
    ℕ → PsSqTree D O → Prop
  | _, .done _ => True
  | 0, .ask _ _ => False
  | t+1, .ask q next => Measurable q.query ∧ (∀ x, |q.query x| ≤ b) ∧
    τ ≤ q.tolerance ∧ q.tolerance < 1 ∧ ∀ a, psSqBounded b τ t (next a)

noncomputable def psSqExact {D : Type} [MeasurableSpace D] (μ : Measure D) (q : PsQuery D) : ℝ :=
  ∫ x, q.query x ∂μ

def psValidOracle {D : Type} [MeasurableSpace D] (μ : Measure D) (oracle : PsQuery D → ℝ) : Prop :=
  ∀ q, 0 ≤ q.tolerance → |oracle q - psSqExact μ q| ≤ q.tolerance

noncomputable def psFreshSqProb {D O : Type} [MeasurableSpace D] (μ : Measure D) (m : ℕ) (b ε : ℝ)
    (event : O → Prop) : PsSqTree D O → ℝ≥0∞
  | .done out => open Classical in if event out then 1 else 0
  | .ask q next => ∫⁻ a, psFreshSqProb μ m b ε event (next a) ∂psAg (μ.map q.query) m b ε

noncomputable def psFreshValidProb {D O : Type} [MeasurableSpace D] (μ : Measure D) (m : ℕ) (b ε : ℝ) :
    PsSqTree D O → ℝ≥0∞
  | .done _ => 1
  | .ask q next => ∫⁻ a, open Classical in
    (if |a-psSqExact μ q| ≤ q.tolerance then psFreshValidProb μ m b ε (next a) else 0)
      ∂psAg (μ.map q.query) m b ε

noncomputable def psSamplesAll (c β b ε τ : ℝ) (t : ℕ) : ℝ :=
  c * (t * Real.log (t/β) * b^2/(ε^2*τ^2))

def psFixedOracleOutput : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (D O : Type) [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]
    (t n : ℕ) (b ε τ β : ℝ) (tree : PsSqTree D O) (oracle : PsQuery D → ℝ),
    0 < t → 0 < n → 0 < ε → 0 < b → 0 < τ → τ < 1 → 0 < β → β < 1 →
    psSqBounded b τ t tree → psValidOracle μ oracle → psSamplesAll c β b ε τ t ≤ n →
    ENNReal.ofReal (1-β) ≤ psFreshSqProb μ (n/t) b ε (fun out => out = psSqRun oracle tree) tree

def psValidTranscriptReading : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (D O : Type) [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]
    (t n : ℕ) (b ε τ β : ℝ) (tree : PsSqTree D O),
    0 < t → 0 < n → 0 < ε → 0 < b → 0 < τ → τ < 1 → 0 < β → β < 1 →
    psSqBounded b τ t tree → psSamplesAll c β b ε τ t ≤ n →
    ENNReal.ofReal (1-β) ≤ psFreshValidProb μ (n/t) b ε tree

def psReadOne (τ : ℝ) : PsSqTree ℝ ℝ := .ask ⟨id,τ⟩ PsSqTree.done

theorem psOneReadMean : psSqExact psSymmetricBit ⟨id,1/2⟩ = 0 := psSymmetricBitMean

-- The query tree is also restricted to its original domain [-1,1] in the theorem below.
def psClippedId (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem psClipMap : Measure.map psClippedId psSymmetricBit = psSymmetricBit := by
  have e : psClippedId =ᵐ[psSymmetricBit] id := by
    filter_upwards [psSymmetricBitSupport] with x hx
    change -1 ≤ x ∧ x ≤ 1 at hx
    simp [psClippedId,min_eq_right hx.2,max_eq_right hx.1]
  rw [Measure.map_congr e,Measure.map_id]

theorem psClipMean : psSqExact psSymmetricBit ⟨psClippedId,1/2⟩ = 0 := by
  have e : psClippedId =ᵐ[psSymmetricBit] id := by
    filter_upwards [psSymmetricBitSupport] with x hx
    change -1 ≤ x ∧ x ≤ 1 at hx
    simp [psClippedId,min_eq_right hx.2,max_eq_right hx.1]
  unfold psSqExact
  exact (integral_congr_ae e).trans psSymmetricBitMean

theorem psClipBound (x : ℝ) : |psClippedId x| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem psWeakOneTree : psSqBounded 1 (1/2) 1
    (PsSqTree.ask ⟨psClippedId,1/2⟩ PsSqTree.done : PsSqTree ℝ ℝ) := by
  refine ⟨?_,psClipBound,le_rfl,by norm_num,fun _ => trivial⟩
  unfold psClippedId
  fun_prop

theorem psRefuteValidTranscriptReading : ¬ psValidTranscriptReading := by
  rintro ⟨c,_,h⟩
  obtain ⟨ε,he,hs⟩ := psExpCheckForLargeEpsilon c
  let tree : PsSqTree ℝ ℝ := .ask ⟨psClippedId,1/2⟩ .done
  have := psSymmetricBitProbability
  have hh := h ℝ ℝ psSymmetricBit 1 1 1 ε (1/2) (1/4) tree
    (by decide) (by decide) he (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    psWeakOneTree (by simpa [psSamplesAll,psSamplesOne] using hs)
  change ENNReal.ofReal (1-(1/4:ℝ)) ≤
    ∫⁻ a : ℝ, (if |a-psSqExact psSymmetricBit ⟨psClippedId,1/2⟩| ≤ 1/2 then 1 else 0)
      ∂psAg (Measure.map psClippedId psSymmetricBit) 1 1 ε at hh
  rw [psClipMap,psClipMean] at hh
  simp only [sub_zero] at hh
  have hA : MeasurableSet {a : ℝ | |a| ≤ 1/2} := measurableSet_le (by fun_prop) measurable_const
  have heq : (fun a : ℝ => if |a| ≤ 1/2 then (1:ℝ≥0∞) else 0) =
      Set.indicator {a : ℝ | |a| ≤ 1/2} (1 : ℝ → ℝ≥0∞) := by
    funext a
    rw [Set.indicator_apply]
    rfl
  rw [heq,lintegral_indicator_one hA] at hh
  have g := hh.trans (psBitOneFailure ε he)
  rw [psHalf] at g
  have bad := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1/2)).1 g
  norm_num at bad

theorem psRefuteFixedOracleOutput : ¬ psFixedOracleOutput := by
  rintro ⟨c,_,h⟩
  obtain ⟨ε,he,hs⟩ := psExpCheckForLargeEpsilon c
  let tree : PsSqTree ℝ ℝ := .ask ⟨psClippedId,1/2⟩ .done
  let oracle := psSqExact psSymmetricBit
  have valid : psValidOracle psSymmetricBit oracle := by
    intro q qn
    simpa [oracle] using qn
  have := psSymmetricBitProbability
  have hh := h ℝ ℝ psSymmetricBit 1 1 1 ε (1/2) (1/4) tree oracle
    (by decide) (by decide) he (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    psWeakOneTree valid (by simpa [psSamplesAll,psSamplesOne] using hs)
  change ENNReal.ofReal (1-(1/4:ℝ)) ≤
    ∫⁻ a : ℝ, (if a = psSqExact psSymmetricBit ⟨psClippedId,1/2⟩ then 1 else 0)
      ∂psAg (Measure.map psClippedId psSymmetricBit) 1 1 ε at hh
  rw [psClipMap,psClipMean] at hh
  have hA : MeasurableSet {a : ℝ | |a| ≤ 1/2} := measurableSet_le (by fun_prop) measurable_const
  have mono : (fun a : ℝ => if a=0 then (1:ℝ≥0∞) else 0) ≤
      Set.indicator {a : ℝ | |a| ≤ 1/2} (1 : ℝ → ℝ≥0∞) := by
    intro a
    by_cases ha : a=0 <;> simp [ha,Set.indicator_apply]
  have ord := lintegral_mono (μ := psAg psSymmetricBit 1 1 ε) mono
  rw [lintegral_indicator_one hA] at ord
  have g := (hh.trans ord).trans (psBitOneFailure ε he)
  rw [psHalf] at g
  have bad := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1/2)).1 g
  norm_num at bad

noncomputable def psFixedBlockLaw {D : Type} (m offset : ℕ) (b ε : ℝ)
    (z : ℕ → D) (q : PsQuery D) : Measure ℝ :=
  Measure.map (fun s => ((∑ i : Fin m, q.query (z (offset+i.val))) + s)/(m:ℝ))
    (psSampleSum (psLaplace (2*b/ε)) m)

noncomputable def psFixedRunProb {D O : Type} (m offset : ℕ) (b ε : ℝ) (z : ℕ → D)
    (event : O → Prop) : PsSqTree D O → ℝ≥0∞
  | .done out => open Classical in if event out then 1 else 0
  | .ask q next => ∫⁻ a, psFixedRunProb m (offset+m) b ε z event (next a) ∂psFixedBlockLaw m offset b ε z q

def psLocalSQPrivacy : Prop :=
  ∀ (D O : Type) [MeasurableSpace D] (m t : ℕ) (b ε τ : ℝ) (tree : PsSqTree D O),
    0 < m → 0 < t → 0 < b → 0 < ε → 0 < τ →
    psSqBounded b τ t tree → ∀ z z' : ℕ → D, (∃ i < t*m, ∀ j, j ≠ i → z j = z' j) →
    ∀ event : O → Prop, psFixedRunProb m 0 b ε z event tree ≤
      ENNReal.ofReal (Real.exp ε) * psFixedRunProb m 0 b ε z' event tree

def psSqBatch {D O : Type} : List (PsQuery D) → (List ℝ → O) → PsSqTree D O
  | [], out => .done (out [])
  | q::qs, out => .ask q (fun a => psSqBatch qs (fun ans => out (a::ans)))

def psPreparedSq {D O : Type} (tree : PsSqTree D O) : Prop :=
  ∃ qs out, tree = psSqBatch qs out

def psFixedBlockPlan {D : Type} (m : ℕ) (qs : List (PsQuery D)) : List (ℕ × PsQuery D) :=
  (qs.zipIdx).flatMap fun (q,j) => (List.range m).map fun i => (j*m+i,q)

def psBatchLocalPlan (D O : Type) : Prop :=
  ∀ (tree : PsSqTree D O) (m : ℕ), psPreparedSq tree →
    ∃ qs out plan, tree = psSqBatch qs out ∧ plan = psFixedBlockPlan m qs ∧ plan.length = m*qs.length

def psTreeTimeBound {D O : Type} (queryCost : (D → ℝ) → ℕ) (outCost : O → ℕ) :
    ℕ → PsSqTree D O → Prop
  | q, .done o => outCost o ≤ q
  | q, .ask req next => ∃ t < q, queryCost req.query + 1 + t ≤ q ∧ ∀ a, psTreeTimeBound queryCost outCost t (next a)

def psLocalSimulationEfficiency : Prop :=
  ∀ (D O : Type) (tree : PsSqTree D O) (m c : ℕ) (qCost : (D → ℝ) → ℕ) (oCost : O → ℕ),
    psTreeTimeBound qCost oCost c tree → 0 < m →
    psTreeTimeBound (fun g => m*(qCost g + 2)) oCost ((3*m+1)*(c+1)) tree

def psPrintedLocalSQSimulation : Prop :=
  psFixedOracleOutput ∧ psLocalSQPrivacy ∧ (∀ D O, psBatchLocalPlan D O) ∧ psLocalSimulationEfficiency

theorem psRefutePrintedLocalSQSimulation : ¬ psPrintedLocalSQSimulation :=
  fun h => psRefuteFixedOracleOutput h.1
open MeasureTheory Set
open scoped ENNReal

instance psSampleSumSFinite (μ : Measure ℝ) [SFinite μ] (n : ℕ) : SFinite (psSampleSum μ n) := by
  induction n with
  | zero => simpa only [psSampleSum] using (inferInstance : SFinite (Measure.dirac (0:ℝ)))
  | succ n ih =>
    cases n with
    | zero => simpa only [psSampleSum] using (inferInstance : SFinite μ)
    | succ k =>
      have := ih
      change SFinite (Measure.map (fun xy : ℝ × ℝ => xy.1 + xy.2) ((psSampleSum μ (k+1)).prod μ))
      infer_instance

theorem psLaplaceSingleton (scale a : ℝ) : psLaplace scale {a} = 0 := by
  rw [psLaplace]
  exact measure_singleton a

theorem psLaplaceSumSingleton (scale : ℝ) (n : ℕ) (hn : 0 < n) (a : ℝ) :
    psSampleSum (psLaplace scale) n {a} = 0 := by
  match n with
  | 1 => exact psLaplaceSingleton scale a
  | n+2 =>
    rw [psSampleSum]
    have hm : Measurable (fun xy : ℝ × ℝ => xy.1+xy.2) := by fun_prop
    rw [Measure.map_apply hm (measurableSet_singleton a), Measure.prod_apply (hm (measurableSet_singleton a))]
    have sections (x : ℝ) :
        (Prod.mk x) ⁻¹' ((fun xy : ℝ × ℝ => xy.1+xy.2) ⁻¹' ({a} : Set ℝ)) = {a-x} := by
      ext y
      simp only [mem_preimage,mem_singleton_iff]
      constructor <;> intro H <;> linarith
    simp only [sections,psLaplaceSingleton,lintegral_zero]

theorem psAgSingleton (μ : Measure ℝ) (n : ℕ) (hn : 0 < n) (b ε a : ℝ) :
    psAg μ n b ε {a} = 0 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hm : Measurable (fun xy : ℝ × ℝ => (xy.1+xy.2)/(n:ℝ)) := by fun_prop
  rw [psAg,Measure.map_apply hm (measurableSet_singleton a),
    Measure.prod_apply (hm (measurableSet_singleton a))]
  have sections (x : ℝ) :
      (Prod.mk x) ⁻¹' ((fun xy : ℝ × ℝ => (xy.1+xy.2)/(n:ℝ)) ⁻¹' ({a} : Set ℝ)) =
        {a*n-x} := by
    ext y
    simp only [mem_preimage,mem_singleton_iff]
    rw [div_eq_iff hn']
    constructor <;> intro H <;> linarith
  simp only [sections,psLaplaceSumSingleton _ n hn,lintegral_zero]

theorem psFixedExactOracleZeroProbability (n : ℕ) (hn : 0 < n) (ε : ℝ) :
    psFreshSqProb psSymmetricBit n 1 ε
      (fun out => out = psSqRun (psSqExact psSymmetricBit)
        (PsSqTree.ask ⟨psClippedId,1/2⟩ PsSqTree.done : PsSqTree ℝ ℝ))
      (PsSqTree.ask ⟨psClippedId,1/2⟩ PsSqTree.done : PsSqTree ℝ ℝ) = 0 := by
  change (∫⁻ a : ℝ, (if a = psSqExact psSymmetricBit ⟨psClippedId,1/2⟩ then 1 else 0)
    ∂psAg (Measure.map psClippedId psSymmetricBit) n 1 ε) = 0
  rw [psClipMap,psClipMean]
  have e : (fun a : ℝ => if a = 0 then (1:ℝ≥0∞) else 0) = ({0} : Set ℝ).indicator (1 : ℝ→ℝ≥0∞) := by
    funext a
    rw [Set.indicator_apply]
    rfl
  rw [e,lintegral_indicator_one (measurableSet_singleton (0:ℝ)),psAgSingleton _ n hn]

open MeasureTheory Set
open scoped ENNReal

structure PsLrRequest (D W : Type) (n : ℕ) where
  i : Fin n
  ε : ℝ
  law : D → PMF W

def psLocallyPrivate {D W : Type} {n : ℕ} (q : PsLrRequest D W n) : Prop :=
  0 ≤ q.ε ∧ ∀ a b w, q.law a w ≤ ENNReal.ofReal (Real.exp q.ε)*q.law b w

inductive PsLrTree (D W O : Type) (n : ℕ) where
  | done (out : O)
  | ask (q : PsLrRequest D W n) (next : W → PsLrTree D W O n)

def psLocalBudget {D W O : Type} {n : ℕ} :
    ℕ → (Fin n → ℝ) → PsLrTree D W O n → Prop
  | _, _, .done _ => True
  | 0, _, .ask _ _ => False
  | t+1, budget, .ask req next => psLocallyPrivate req ∧ req.ε ≤ budget req.i ∧
    ∀ w, psLocalBudget t (Function.update budget req.i (budget req.i-req.ε)) (next w)

def psLrBatch {D W O : Type} {n : ℕ} : List (PsLrRequest D W n) →
    (List W → O) → PsLrTree D W O n
  | [], out => .done (out [])
  | q::qs, out => .ask q (fun a => psLrBatch qs (fun ans => out (a::ans)))

noncomputable def psLrEventFixed {D W O : Type} {n : ℕ} (z : Fin n → D) (event : Set O) :
    PsLrTree D W O n → ℝ≥0∞
  | .done out => open Classical in if out ∈ event then 1 else 0
  | .ask req next => ∑' w : W, req.law (z req.i) w * psLrEventFixed z event (next w)

structure PsLocalProcess (D W O Seed : Type) [MeasurableSpace Seed] (n : ℕ) where
  seedLaw : Measure Seed
  start : Seed → PsLrTree D W O n

def psNoninteractiveLocal {D W O Seed : Type} [MeasurableSpace Seed] {n : ℕ}
    (A : PsLocalProcess D W O Seed n) : Prop :=
  ∀ s, ∃ qs out, A.start s = psLrBatch qs out

noncomputable def psLocalEvent {D W O Seed : Type} [MeasurableSpace Seed] {n : ℕ}
    (μ : PMF D) (A : PsLocalProcess D W O Seed n) (event : Set O) : ℝ≥0∞ :=
  ∫⁻ s, ∑' z : Fin n → D, (∏ i, μ (z i))*psLrEventFixed z event (A.start s) ∂A.seedLaw

structure PsStatMachine (D O State : Type) [MeasurableSpace State] where
  seedLaw : Measure State
  next : State → O ⊕ (PsQuery D × (ℝ → State))

def psAfterReply {D O State : Type} [MeasurableSpace State]
    (A : PsStatMachine D O State) (oracle : PsQuery D → ℝ) : ℕ → State → Option State
  | 0, s => some s
  | k+1, s =>
    ((psAfterReply A oracle k s).bind fun q => match A.next q with
      | .inl _ => none
      | .inr (req, step) => some (step (oracle req)))

def psStatHaltSet {D O State : Type} [MeasurableSpace State]
    (A : PsStatMachine D O State) (oracle : PsQuery D → ℝ) (k : ℕ) (E : Set O) : Set State :=
  {s | ∃ r, psAfterReply A oracle k s = some r ∧ ∃ o ∈ E, A.next r = .inl o}

noncomputable def psSQOut {D O State : Type} [MeasurableSpace State]
    (A : PsStatMachine D O State) (oracle : PsQuery D → ℝ) (E : Set O) : ℝ≥0∞ :=
  ∑' k, A.seedLaw (psStatHaltSet A oracle k E)

noncomputable def psSQExpected {D O State : Type} [MeasurableSpace State]
    (A : PsStatMachine D O State) (oracle : PsQuery D → ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, (k:ℝ≥0∞) * A.seedLaw (psStatHaltSet A oracle k Set.univ)

def psNonadaptiveStat {D O S : Type} [MeasurableSpace S] (A : PsStatMachine D O S) : Prop :=
  ∃ prepared : S → ℕ → PsQuery D, ∀ oracle s j r req step,
    psAfterReply A oracle j s = some r → A.next r = .inr (req,step) → req = prepared s j

noncomputable def psPMFQueryMean {D : Type} (μ : PMF D) (q : PsQuery D) : ℝ :=
  ∑' d, (μ d).toReal * q.query d

def psPmfOracle {D : Type} (μ : PMF D) (oracle : PsQuery D → ℝ) : Prop :=
  ∀ q, 0 ≤ q.tolerance → |oracle q - psPMFQueryMean μ q| ≤ q.tolerance

def psTrySQAccuracy {D O S : Type} [MeasurableSpace S] (B : PsStatMachine D O S) (τ : ℝ) : Prop :=
  ∀ r req step, B.next r = .inr (req,step) →
    τ ≤ req.tolerance ∧ req.tolerance < 1 ∧ ∀ x, |req.query x| ≤ 1

noncomputable def psSQToleranceRate (ε β : ℝ) (t : ℕ) : ℝ := β/(Real.exp (2*ε)*t)

def psSQSimulationAt {D W O Seed : Type} [MeasurableSpace Seed] {n : ℕ}
    (A : PsLocalProcess D W O Seed n) (t : ℕ) (ε β lo hi cost : ℝ)
    (fixedCount preserveNonadaptive : Bool) : Prop :=
  ∃ (S : Type) (_ : MeasurableSpace S) (B : PsStatMachine D O S) (τ : ℝ),
    IsProbabilityMeasure B.seedLaw ∧
    lo*psSQToleranceRate ε β t ≤ τ ∧ τ ≤ hi*psSQToleranceRate ε β t ∧
    psTrySQAccuracy B τ ∧ (preserveNonadaptive = true → psNonadaptiveStat B) ∧
    ∀ (μ : PMF D) (oracle : PsQuery D → ℝ), psPmfOracle μ oracle →
      psSQOut B oracle univ = 1 ∧
      (if fixedCount then psSQExpected B oracle = ENNReal.ofReal (t*Real.exp ε)
        else psSQExpected B oracle ≤ ENNReal.ofReal (cost*t*Real.exp ε)) ∧
      ∀ E : Set O, |(psSQOut B oracle E).toReal - (psLocalEvent μ A E).toReal| ≤ β

def psPrintedLocalToSQ : Prop :=
  ∃ lo hi C : ℝ, 0 < lo ∧ lo ≤ hi ∧ 0 < C ∧
    ∀ (D W O Seed : Type) [MeasurableSpace Seed] (n t : ℕ) (ε β : ℝ)
      (A : PsLocalProcess D W O Seed n),
      0 < n → 0 < t → 0 < ε → 0 < β → β < 1 → IsProbabilityMeasure A.seedLaw →
      (∀ s, psLocalBudget t (fun _ => ε) (A.start s)) →
      psSQSimulationAt A t ε β lo hi C false false ∧
      (psNoninteractiveLocal A → psSQSimulationAt A t ε β lo hi C false true)

def psPrintedNonadaptiveToSQ : Prop :=
  ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
    ∀ (D W O Seed : Type) [MeasurableSpace Seed] (n t : ℕ) (ε β : ℝ)
      (A : PsLocalProcess D W O Seed n),
      0 < n → 0 < t → 0 < ε → 0 < β → β < 1 → IsProbabilityMeasure A.seedLaw →
      (∀ s, psLocalBudget t (fun _ => ε) (A.start s)) → psNoninteractiveLocal A →
      psSQSimulationAt A t ε β lo hi 1 true true

def psPrintedInteractiveToSQ : Prop :=
  ∃ lo hi C : ℝ, 0 < lo ∧ lo ≤ hi ∧ 0 < C ∧
    ∀ (D W O Seed : Type) [MeasurableSpace Seed] (n t : ℕ) (ε β : ℝ)
      (A : PsLocalProcess D W O Seed n),
      0 < n → 0 < t → 0 < ε → 0 < β → β < 1 → IsProbabilityMeasure A.seedLaw →
      (∀ s, psLocalBudget t (fun _ => ε) (A.start s)) →
      psSQSimulationAt A t ε β lo hi C false false

theorem psRatioPerturbation (a b a' b' φ : ℝ) (hb : 0 < b) (ha : 0 ≤ a)
    (hφ : 0 ≤ φ) (hφ₁ : φ ≤ 1/3) (haL : (1-φ)*a ≤ a') (haU : a' ≤ (1+φ)*a)
    (hbL : (1-φ)*b ≤ b') (hbU : b' ≤ (1+φ)*b) :
    (1-3*φ)*(a/b) ≤ a'/b' ∧ a'/b' ≤ (1+3*φ)*(a/b) := by
  have h0 : 0 < 1-φ := by linarith
  have hb' : 0 < b' := (mul_pos h0 hb).trans_le hbL
  have hlow : 0 ≤ (1-3*φ)*a := mul_nonneg (by linarith) ha
  have hupp : 0 ≤ (1+3*φ)*a := mul_nonneg (by linarith) ha
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ hb hb']
    have h1 := mul_le_mul_of_nonneg_left hbU hlow
    have h2 : (1-3*φ)*a*((1+φ)*b) ≤ (1-φ)*a*b := by
      have h22 : 0 ≤ (φ+3*φ^2)*(a*b) := by positivity
      nlinarith only [h22]
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right haL hb.le)
  · rw [← mul_div_assoc, div_le_div_iff₀ hb' hb]
    have h1 := mul_le_mul_of_nonneg_right haU hb.le
    have h2 : (1+φ)*a*b ≤ (1+3*φ)*a*((1-φ)*b) := by
      have h22 : 0 ≤ (φ*(1-3*φ))*(a*b) := mul_nonneg
        (mul_nonneg hφ (by linarith)) (mul_nonneg ha hb.le)
      nlinarith only [h22]
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left hbL hupp)

theorem psPrintedRejectionExactOracleMean {W : Type} [Fintype W] (p : W → ℝ)
    (hp : ∑ w, p w = 1) (ε φ : ℝ) (hφ : 0 < φ) :
    (∑ w, p w / ((1+φ)*Real.exp ε)) = 1 / ((1+φ)*Real.exp ε) ∧
    Real.exp ε < (∑ w, p w / ((1+φ)*Real.exp ε))⁻¹ := by
  have hs : (∑ w, p w / ((1+φ)*Real.exp ε)) = 1 / ((1+φ)*Real.exp ε) := by
    rw [← Finset.sum_div,hp]
  refine ⟨hs,?_⟩
  rw [hs, one_div,inv_inv]
  have hp := Real.exp_pos ε
  nlinarith [mul_pos hφ hp]

open MeasureTheory Set
open scoped ENNReal

structure PsLabelFamily where
  X : ℕ → Type
  concepts : ∀ d, Set (X d → Bool)
  hypotheses : ∀ d, Set (X d → Bool)
  representationSize : ∀ d, (X d → Bool) → ℕ

abbrev PsLabeled (F : PsLabelFamily) (d : ℕ) := F.X d × Bool
abbrev PsHyp (F : PsLabelFamily) (d : ℕ) := ↥(F.hypotheses d)

noncomputable def psLabelDistribution {F : PsLabelFamily} {d : ℕ} (μ : PMF (F.X d))
    (c : F.X d → Bool) : PMF (PsLabeled F d) := μ.bind (fun x => PMF.pure (x,c x))

noncomputable def psGoodHypEvent {F : PsLabelFamily} {d : ℕ} (μ : PMF (F.X d))
    (c : F.X d → Bool) (α : ℝ) : Set (PsHyp F d) :=
  {h | (∑' x : F.X d, open Classical in if h.val x ≠ c x then μ x else 0) ≤ ENNReal.ofReal α}

noncomputable def psLearnScale (d s : ℕ) (ε α β : ℝ) : ℝ :=
  1+(d:ℝ)+(s:ℝ)+1/ε+1/α+Real.log (1/β)

structure PsLocalLearner (F : PsLabelFamily) where
  alphabet : ℕ → Type
  seed : ℕ → Type
  seedSpace : ∀ d, MeasurableSpace (seed d)
  numSamples : ℕ → ℝ → ℝ → ℝ → ℕ
  numCalls : ℕ → ℝ → ℝ → ℝ → ℕ
  raw : ∀ d ε α β,
    @PsLocalProcess (PsLabeled F d) (alphabet d) (PsHyp F d) (seed d) (seedSpace d)
      (numSamples d ε α β)
  time : ℕ → ℝ → ℝ → ℝ → ℝ
  evaluateRandomizerTime : ℕ → ℝ → ℝ → ℝ → ℝ
  probabilityTime : ℕ → ℝ → ℝ → ℝ → ℝ

structure PsSQLearner (F : PsLabelFamily) where
  state : ℕ → Type
  stateSpace : ∀ d, MeasurableSpace (state d)
  raw : ∀ d, ℝ → ℝ → @PsStatMachine (PsLabeled F d) (PsHyp F d) (state d) (stateSpace d)
  time : ℕ → ℝ → ℝ → ℝ
  evaluateQueryTime : ℕ → ℝ → ℝ → ℝ

def psLocalLearns (F : PsLabelFamily) (prepared efficient transparent : Bool) : Prop :=
  ∃ A : PsLocalLearner F, ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ,
    ∀ d (c : F.X d → Bool), c ∈ F.concepts d → ∀ (μ : PMF (F.X d)) (ε α β : ℝ),
    0 < ε → 0 < α → α < 1 → 0 < β → β < 1 →
    letI := A.seedSpace d
    let program := A.raw d ε α β
    let poly := C*(psLearnScale d (F.representationSize d c) ε α β)^p
    0 < A.numSamples d ε α β ∧ A.numSamples d ε α β ≤ poly ∧ A.numCalls d ε α β ≤ poly ∧
    IsProbabilityMeasure program.seedLaw ∧
    (∀ s, psLocalBudget (A.numCalls d ε α β) (fun _ => ε) (program.start s)) ∧
    ENNReal.ofReal (1-β) ≤ psLocalEvent (psLabelDistribution μ c) program (psGoodHypEvent μ c α) ∧
    (prepared = true → psNoninteractiveLocal program) ∧
    (efficient = true → A.time d ε α β ≤ poly ∧ A.evaluateRandomizerTime d ε α β ≤ poly) ∧
    (transparent = true → A.evaluateRandomizerTime d ε α β ≤ poly ∧ A.probabilityTime d ε α β ≤ poly)

def psSQLearns (F : PsLabelFamily) (prepared efficient : Bool) : Prop :=
  ∃ A : PsSQLearner F, ∃ C : ℝ, 1 ≤ C ∧ ∃ p : ℕ,
    ∀ d (c : F.X d → Bool), c ∈ F.concepts d → ∀ (μ : PMF (F.X d)) (α β : ℝ),
    0 < α → α < 1 → 0 < β → β < 1 →
    letI := A.stateSpace d
    let program := A.raw d α β
    let queryPoly := C*(psLearnScale d (F.representationSize d c) 1 α β)^p
    let runPoly := C*(psLearnScale d 0 1 α β)^p
    IsProbabilityMeasure program.seedLaw ∧ psTrySQAccuracy program (1/queryPoly) ∧
    (prepared = true → psNonadaptiveStat program) ∧
    (efficient = true → A.time d α β ≤ runPoly ∧ A.evaluateQueryTime d α β ≤ runPoly) ∧
    ∀ oracle, psPmfOracle (psLabelDistribution μ c) oracle →
      (∀ s, ∃ k : ℕ, k ≤ queryPoly ∧ s ∈ psStatHaltSet program oracle k Set.univ) ∧
      ENNReal.ofReal (1-β) ≤ psSQOut program oracle (psGoodHypEvent μ c α)

def psPrintedLocalSQEquivalence : Prop :=
  ∀ F : PsLabelFamily,
    (psLocalLearns F false false false ↔ psSQLearns F false false) ∧
    (psSQLearns F false true → psLocalLearns F false true true) ∧
    (psLocalLearns F false true true → psSQLearns F false true) ∧
    (psSQLearns F true false → psLocalLearns F true false false) ∧
    (psLocalLearns F true false false → psSQLearns F true false)


open scoped BigOperators

abbrev DlBits (d : ℕ) := Fin d → Bool
abbrev DlDomain (d : ℕ) := DlBits d × Fin d × Bool
abbrev DlQuery (d : ℕ) := DlDomain d → Bool → Bool

noncomputable def dlAvg {A : Type} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card A

def dlBit (b : Bool) : ℝ := if b then 1 else 0

def dlParity {d : ℕ} (r x : DlBits d) : Bool :=
  decide ((∑ j, if r j && x j then (1 : ℕ) else 0) % 2 = 1)

def dlTarget {d : ℕ} (r : DlBits d) (a : Bool) (u : DlDomain d) : Bool :=
  if u.2.2 then r u.2.1 else (dlParity r u.1).xor a

def dlFirstQuery {d : ℕ} (j : Fin d) : DlQuery d :=
  fun u y => decide (u.2.1 = j) && u.2.2 && y

def dlSecondQuery {d : ℕ} (r : DlBits d) : DlQuery d :=
  fun u y => !u.2.2 && (y.xor (dlParity r u.1))

noncomputable def dlMean {d : ℕ} (r : DlBits d) (a : Bool) (q : DlQuery d) : ℝ :=
  dlAvg (fun u => dlBit (q u (dlTarget r a u)))

noncomputable def dlTolerance (d : ℕ) : ℝ := 1 / (4 * (d : ℝ) + 1)
noncomputable def dlFirstRead {d : ℕ} (answers : Fin d → ℝ) : DlBits d :=
  fun j => decide (answers j > 1 / (4 * (d : ℝ)))

noncomputable def dlMaskRead (answer : ℝ) : Bool := decide (answer > 1 / 4)

theorem dlAvg_domain {d : ℕ} (hd : 0 < d) (f : Fin d → Bool → ℝ) :
    dlAvg (fun u : DlDomain d => f u.2.1 u.2.2) =
      (∑ j : Fin d, (f j false + f j true)) / (2 * (d : ℝ)) := by
  classical
  unfold dlAvg
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, Fintype.sum_bool, add_comm (f _ true) (f _ false)]
  have hb : (Fintype.card (DlBits d) : ℝ) ≠ 0 := by positivity
  have hD : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp [hb, hD]

theorem dlMean_first {d : ℕ} (hd : 0 < d) (r : DlBits d) (a : Bool)
    (j : Fin d) : dlMean r a (dlFirstQuery j) = dlBit (r j) / (2 * (d : ℝ)) := by
  classical
  have hfun : (fun u : DlDomain d => dlBit (dlFirstQuery j u (dlTarget r a u))) =
      fun u => (if u.2.1 = j ∧ u.2.2 = true then dlBit (r j) else 0) := by
    funext u
    rcases u with ⟨x, i, b⟩
    cases b <;> by_cases hij : i = j <;>
      simp [dlFirstQuery, dlTarget, dlBit, hij]
  rw [dlMean, hfun, dlAvg_domain hd (fun i b => if i = j ∧ b = true then dlBit (r j) else 0)]
  have hsum : (∑ i : Fin d, (if i = j then dlBit (r j) else 0)) = dlBit (r j) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro a _ haj; simp [haj]
    · simp
  simpa only [Bool.false_eq_true, and_false, Bool.true_eq, and_true, if_false,
    zero_add, hsum]

theorem dlMean_second {d : ℕ} (hd : 0 < d) (r : DlBits d) (a : Bool) :
    dlMean r a (dlSecondQuery r) = dlBit a / 2 := by
  classical
  have hfun : (fun u : DlDomain d => dlBit (dlSecondQuery r u (dlTarget r a u))) =
      fun u => (if u.2.2 then 0 else dlBit a) := by
    funext u
    rcases u with ⟨x, i, b⟩
    cases b <;> cases a <;> cases hp : dlParity r x <;> simp [dlSecondQuery, dlTarget, dlBit, hp]
  rw [dlMean, hfun, dlAvg_domain hd (fun _ b => if b then 0 else dlBit a)]
  simp only [Bool.false_eq_true, if_false, if_true, Bool.true_eq, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hD : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp [hD]

theorem dlFirstRead_exact {d : ℕ} (hd : 0 < d) (r : DlBits d) (a : Bool)
    (answers : Fin d → ℝ)
    (valid : ∀ j, |answers j - dlMean r a (dlFirstQuery j)| ≤ dlTolerance d) :
    dlFirstRead answers = r := by
  have hD : 0 < (d : ℝ) := by exact_mod_cast hd
  have hsep : dlTolerance d < 1 / (4 * (d : ℝ)) := by
    unfold dlTolerance
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  funext j
  have hj := valid j
  rw [dlMean_first hd] at hj
  have low := (abs_le.mp hj).1
  have high := (abs_le.mp hj).2
  have hsplit : (1 : ℝ) / (2 * (d : ℝ)) =
    1 / (4 * (d : ℝ)) + 1 / (4 * (d : ℝ)) := by field_simp; ring
  cases hbit : r j
  · simp only [hbit, dlBit, Bool.false_eq_true, if_false, zero_div, sub_zero] at high
    simp only [dlFirstRead, decide_eq_false_iff_not]
    exact not_lt_of_ge (le_trans high hsep.le)
  · simp only [hbit, dlBit, Bool.true_eq, if_true] at low
    rw [hsplit] at low
    simp only [dlFirstRead, decide_eq_true_eq]
    linarith

theorem dlMaskRead_exact {d : ℕ} (hd : 0 < d) (r : DlBits d) (a : Bool) (answer : ℝ)
    (valid : |answer - dlMean r a (dlSecondQuery r)| ≤ 1 / 5) :
    dlMaskRead answer = a := by
  rw [dlMean_second hd] at valid
  have low := (abs_le.mp valid).1
  have high := (abs_le.mp valid).2
  cases a
  · norm_num [dlBit] at high
    simp only [dlMaskRead, decide_eq_false_iff_not]
    exact not_lt_of_ge (by linarith)
  · norm_num [dlBit] at low
    simp only [dlMaskRead, decide_eq_true_eq]
    linarith

noncomputable def dlRoundQueries {d : ℕ} (firstAnswers : Fin d → ℝ) :
    Fin d ⊕ Unit → (Fin 2 × DlQuery d × ℝ) :=
  Sum.elim (fun j => (0, dlFirstQuery j, dlTolerance d))
    (fun _ => (1, dlSecondQuery (dlFirstRead firstAnswers), 1 / 5))

-- Coordinate primitive operations (projections, Boolean operations and comparison), counting
-- parity's coordinate fold and reconstruction. Oracle transitions themselves are counted separately.
def dlBitWork (d : ℕ) : ℕ := 9 * d + 12

def dlPrintedAdaptive : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (r : DlBits d) (a : Bool)
    (answers : Fin d → ℝ) (last : ℝ),
    (∀ j, |answers j - dlMean r a (dlFirstQuery j)| ≤ dlTolerance d) →
    |last - dlMean r a (dlSecondQuery (dlFirstRead answers))| ≤ 1 / 5 →
    (∀ u, dlTarget (dlFirstRead answers) (dlMaskRead last) u = dlTarget r a u) ∧
    Fintype.card (Fin d ⊕ Unit) = d + 1 ∧
    (∀ j, (dlRoundQueries answers (Sum.inl j)).1 = (0 : Fin 2) ∧
      (dlRoundQueries answers (Sum.inl j)).2.2 = dlTolerance d) ∧
    (dlRoundQueries answers (Sum.inr ())).1 = (1 : Fin 2) ∧
    (dlRoundQueries answers (Sum.inr ())).2.2 = 1 / 5 ∧
    (∀ q, dlTolerance d ≤ (dlRoundQueries answers q).2.2) ∧
    dlBitWork d ≤ 12 * (d + 1)

theorem dlProvePrintedAdaptive : dlPrintedAdaptive := by
  intro d hd r a answers last first second
  have hr := dlFirstRead_exact hd r a answers first
  rw [hr] at second
  have ha := dlMaskRead_exact hd r a last second
  refine ⟨fun u => by rw [hr, ha], by simp, fun j => ⟨rfl, rfl⟩, rfl, rfl, ?_, ?_⟩
  · rintro (j | u)
    · exact le_rfl
    · have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
      change dlTolerance d ≤ 1 / 5
      unfold dlTolerance
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · unfold dlBitWork; omega


open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

theorem dlLogOneAdd_lower (x : ℝ) (hx : 0 ≤ x) : 2 * x / (2 + x) ≤ Real.log (1+x) := by
  let q := x / (2+x)
  have hden : 0 < 2+x := by linarith
  have hq : 0 ≤ q := div_nonneg hx hden.le
  have hq1 : q < 1 := (div_lt_one hden).2 (by linarith)
  have hquot : (1+q)/(1-q) = 1+x := by
    dsimp [q]
    field_simp
    <;> ring
  have z := Real.sum_range_le_log_div hq hq1 1
  rw [hquot] at z
  norm_num at z
  rw [← mul_div_assoc' 2 x (2+x)]
  dsimp [q] at z
  linarith

theorem dlUpperExponent (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    x - (1+x) * Real.log (1+x) ≤ -x^2/3 := by
  let f : ℝ → ℝ := fun z => (1+z) * Real.log (1+z) - z - z^2/3
  have hd {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
      HasDerivAt f (Real.log (1+z) - 2*z/3) z := by
    have hpos : 0 < 1+z := by linarith [hz.1]
    have hlin : HasDerivAt (fun v : ℝ => 1+v) 1 z := by
      simpa using (hasDerivAt_id z).const_add 1
    have hlog := (Real.hasDerivAt_log hpos.ne').comp z hlin
    have hpoly := ((hasDerivAt_id z).pow 2).div_const 3
    convert ((hlin.mul hlog).sub (hasDerivAt_id z)).sub hpoly using 1
    · ext v
      simp [f, Function.comp_def, Pi.pow_apply]
    · simp only [Function.comp_apply, id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat]
      field_simp [hpos.ne']
      <;> ring
  have hd0 {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : 0 ≤ deriv f z := by
    rw [(hd hz).deriv]
    have hden : 0 < 2+z := by linarith [hz.1]
    have hrate : 2*z/3 ≤ 2*z/(2+z) := by
      apply div_le_div_of_nonneg_left (by linarith [hz.1]) hden
      linarith [hz.2]
    linarith [hrate.trans (dlLogOneAdd_lower z hz.1)]
  have hmono : MonotoneOn f (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun z hz => (hd hz).continuousAt.continuousWithinAt
    · intro z hz
      exact (hd (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      exact hd0 (interior_subset hz)
  have hf := hmono (show (0:ℝ) ∈ Icc 0 1 by simp)
    (show x ∈ Icc (0:ℝ) 1 from ⟨hx,hx1⟩) hx
  simp only [f, add_zero, Real.log_one, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at hf
  linarith

theorem dlExpNegQuadratic (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1-x+x^2/2 := by
  let f : ℝ → ℝ := fun z => 1-z+z^2/2-Real.exp (-z)
  have hd (z : ℝ) : HasDerivAt f (-1 + z + Real.exp (-z)) z := by
    have he := Real.hasDerivAt_exp (-z) |>.comp z ((hasDerivAt_id z).neg)
    have hp := ((hasDerivAt_id z).pow 2).div_const 2
    convert (((hasDerivAt_id z).const_sub 1).add hp).sub he using 1
    · ext v
      simp [f, Function.comp_def, Pi.pow_apply]
    · simp only [Function.comp_apply, id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat]
      ring
  have hmono : MonotoneOn f (Ici (0:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun z _ => (hd z).continuousAt.continuousWithinAt
    · intro z _
      exact (hd z).differentiableAt.differentiableWithinAt
    · intro z _
      rw [(hd z).deriv]
      linarith [Real.add_one_le_exp (-z)]
  have hf := hmono (show (0:ℝ) ∈ Ici 0 by simp)
    (show x ∈ Ici (0:ℝ) from hx) hx
  norm_num [f] at hf
  linarith

theorem dlBernoulliMGF {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X)
    (ber : ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = 1) (u t : ℝ)
    (hu : P.real {ω | X ω = 1} = u) :
    mgf X P t = 1 + u * (Real.exp t - 1) := by
  let A : Set Ω := {ω | X ω = 1}
  have hA : MeasurableSet A := hX (measurableSet_singleton 1)
  have hfun : (fun ω => Real.exp (t * X ω)) =ᵐ[P]
      (fun ω => 1 + A.indicator (fun _ => Real.exp t - 1) ω) := by
    filter_upwards [ber] with ω hω
    rcases hω with hz | ho
    · have hno : ω ∉ A := by simp [A, hz]
      simp [Set.indicator_of_notMem hno, hz]
    · have hy : ω ∈ A := ho
      simp [Set.indicator_of_mem hy, ho]
  rw [mgf, integral_congr_ae hfun]
  rw [integral_add (integrable_const 1) ((integrable_const _).indicator hA),
    integral_const, integral_indicator_const _ hA]
  simp [hu, A]

def dlPrintedChernoff : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
    ∀ (n : ℕ) (X : Fin n → Ω → ℝ) (u φ : ℝ), 0 < n →
      0 ≤ u → u ≤ 1 → 0 < φ → φ ≤ 1 →
      (∀ i, Measurable (X i)) → iIndepFun X P →
      (∀ i j, IdentDistrib (X i) (X j) P P) →
      (∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) →
      (∀ i, P.real {ω | X i ω = 1} = u) →
      P.real {ω | (1 + φ) * u ≤ (∑ i, X i ω) / (n : ℝ)} ≤
        Real.exp (-(φ^2 * u * (n : ℝ)) / 3) ∧
      P.real {ω | (∑ i, X i ω) / (n : ℝ) ≤ (1 - φ) * u} ≤
        Real.exp (-(φ^2 * u * (n : ℝ)) / 2)

set_option maxHeartbeats 1600000 in
theorem dlProvePrintedChernoff : dlPrintedChernoff := by
  intro Ω _ P _ n X u φ hn hu _ hφ hφ1 hm hi _ hb hmean
  classical
  let S : Ω → ℝ := fun ω => ∑ i, X i ω
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmS : Measurable S := Finset.measurable_sum _ fun i _ => hm i
  have hbS : ∀ᵐ ω ∂P, 0 ≤ S ω ∧ S ω ≤ n := by
    have h := ae_all_iff.2 hb
    filter_upwards [h] with ω hω
    have hbounds (i : Fin n) : 0 ≤ X i ω ∧ X i ω ≤ 1 := by
      rcases hω i with eq | eq <;> simp [eq]
    constructor
    · exact Finset.sum_nonneg fun i _ => (hbounds i).1
    · calc
        S ω ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (hbounds i).2)
        _ = n := by simp
  have hint (t : ℝ) : Integrable (fun ω => Real.exp (t * S ω)) P := by
    refine Integrable.of_bound ((measurable_const.mul hmS).exp.aestronglyMeasurable)
      (Real.exp (|t| * n)) ?_
    filter_upwards [hbS] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left hω.2 ht
    · have hneg : t * S ω ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht) hω.1
      have hpos : 0 ≤ |t| * (n : ℝ) := by positivity
      linarith
  have hmgf (t : ℝ) : mgf S P t ≤ Real.exp ((n : ℝ) * (u * (Real.exp t - 1))) := by
    have he : (∏ i : Fin n, mgf (X i) P t) ≤ ∏ _i : Fin n, Real.exp (u * (Real.exp t - 1)) := by
      apply Finset.prod_le_prod₀
      · intro i _; exact mgf_nonneg
      · intro i _
        rw [dlBernoulliMGF P (X i) (hm i) (hb i) u t (hmean i)]
        linarith [Real.add_one_le_exp (u * (Real.exp t - 1))]
    have hs : S = ∑ i : Fin n, X i := by
      ext ω
      simp [S, Finset.sum_apply]
    rw [hs, hi.mgf_sum (t := t) hm Finset.univ]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul] using he
  have highEq : {ω | (1+φ)*u ≤ (∑ i, X i ω)/(n:ℝ)} =
      {ω | (1+φ)*u*n ≤ S ω} := by
    ext ω; exact le_div_iff₀ hnR
  have lowEq : {ω | (∑ i, X i ω)/(n:ℝ) ≤ (1-φ)*u} =
      {ω | S ω ≤ (1-φ)*u*n} := by
    ext ω; exact div_le_iff₀ hnR
  rw [highEq, lowEq]
  constructor
  · let t := Real.log (1+φ)
    have ht : 0 ≤ t := Real.log_nonneg (by linarith)
    calc
      _ ≤ Real.exp (-t * ((1+φ)*u*n)) * mgf S P t :=
        measure_ge_le_exp_mul_mgf _ ht (hint t)
      _ ≤ Real.exp (-t * ((1+φ)*u*n)) * Real.exp ((n : ℝ) * (u * (Real.exp t-1))) :=
        mul_le_mul_of_nonneg_left (hmgf t) (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have he : Real.exp t = 1+φ := Real.exp_log (by linarith)
        rw [he]
        have hs := mul_le_mul_of_nonneg_right (dlUpperExponent φ hφ.le hφ1)
          (mul_nonneg hu hnR.le : 0 ≤ u * (n : ℝ))
        dsimp [t]
        nlinarith only [hs]
  · calc
      _ ≤ Real.exp (-(-φ)*((1-φ)*u*n)) * mgf S P (-φ) :=
        measure_le_le_exp_mul_mgf _ (by linarith) (hint (-φ))
      _ ≤ Real.exp (-(-φ)*((1-φ)*u*n)) * Real.exp ((n : ℝ) * (u * (Real.exp (-φ)-1))) :=
        mul_le_mul_of_nonneg_left (hmgf (-φ)) (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have hs := mul_le_mul_of_nonneg_right (dlExpNegQuadratic φ hφ.le)
          (mul_nonneg hu hnR.le : 0 ≤ u * (n : ℝ))
        nlinarith only [hs]


open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

structure DlPrivateLearner (F : PsLabelFamily) where
  numSamples : ℕ → ℝ → ℝ → ℝ → ℕ
  run : ∀ d ε α β, (Fin (numSamples d ε α β) → PsLabeled F d) → PMF (PsHyp F d)
  time : ℕ → ℝ → ℝ → ℝ → ℕ

noncomputable def dlPrivateSuccess (F : PsLabelFamily) (A : DlPrivateLearner F)
    (d : ℕ) (c : F.X d → Bool) (μ : PMF (F.X d)) (ε α β : ℝ) : ℝ≥0∞ :=
  ∑' z : Fin (A.numSamples d ε α β) → PsLabeled F d,
    (∏ i, (psLabelDistribution μ c) (z i)) *
      (A.run d ε α β z).toOuterMeasure (psGoodHypEvent μ c α)

def dlPrivatePAC (F : PsLabelFamily) (efficient : Bool) : Prop :=
  ∃ A : DlPrivateLearner F, ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ,
    ∀ d (c : F.X d → Bool), c ∈ F.concepts d → ∀ (μ : PMF (F.X d)) (ε α β : ℝ),
    0 < ε → 0 < α → α < 1 → 0 < β → β < 1 →
    let poly := C*(psLearnScale d (F.representationSize d c) ε α β)^p
    0 < A.numSamples d ε α β ∧ A.numSamples d ε α β ≤ poly ∧
    plPmfPrivate ε (A.run d ε α β) ∧
    ENNReal.ofReal (1-β) ≤ dlPrivateSuccess F A d c μ ε α β ∧
    (efficient = true → A.time d ε α β ≤ poly)

def dlPrintedLocalPrivateSeparation : Prop :=
  ∀ efficient : Bool,
    (∀ F : PsLabelFamily, psLocalLearns F false efficient false → dlPrivatePAC F efficient) ∧
    ∃ F : PsLabelFamily, dlPrivatePAC F efficient ∧ ¬ psLocalLearns F false efficient false

structure DlFiniteLabelFamily extends PsLabelFamily where
  finiteX : ∀ d, Fintype (X d)

noncomputable def dlUniformPMF (F : DlFiniteLabelFamily) (d : ℕ) [Nonempty (F.X d)] : PMF (F.X d) := by
  letI : Fintype (F.X d) := F.finiteX d
  let N : ℝ≥0∞ := Fintype.card (F.X d)
  have hN : N ≠ 0 := by positivity
  have hN' : N ≠ ⊤ := ENNReal.natCast_ne_top _
  refine ⟨fun _ => N⁻¹, ?_⟩
  have hf : (∑ _x : F.X d, N⁻¹) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel hN hN'
  rw [← hf]
  exact hasSum_fintype _

def dlUniformLocalLearns (F : DlFiniteLabelFamily) (prepared efficient : Bool) : Prop :=
  ∃ A : PsLocalLearner F.toPsLabelFamily, ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ,
    ∀ d (c : F.X d → Bool), c ∈ F.concepts d → ∀ [Nonempty (F.X d)] (ε α β : ℝ),
    0 < ε → 0 < α → α < 1 → 0 < β → β < 1 →
    letI := A.seedSpace d
    let program := A.raw d ε α β
    let poly := C*(psLearnScale d (F.representationSize d c) ε α β)^p
    0 < A.numSamples d ε α β ∧ A.numSamples d ε α β ≤ poly ∧ A.numCalls d ε α β ≤ poly ∧
    IsProbabilityMeasure program.seedLaw ∧
    (∀ s, psLocalBudget (A.numCalls d ε α β) (fun _ => ε) (program.start s)) ∧
    ENNReal.ofReal (1-β) ≤ psLocalEvent (psLabelDistribution (dlUniformPMF F d) c) program
      (psGoodHypEvent (dlUniformPMF F d) c α) ∧
    (prepared = true → psNoninteractiveLocal program) ∧
    (efficient = true → A.time d ε α β ≤ poly ∧ A.evaluateRandomizerTime d ε α β ≤ poly)

def dlUniformSQLearns (F : DlFiniteLabelFamily) (prepared efficient : Bool) : Prop :=
  ∃ A : PsSQLearner F.toPsLabelFamily, ∃ C : ℝ, 1 ≤ C ∧ ∃ p : ℕ,
    ∀ d (c : F.X d → Bool), c ∈ F.concepts d → ∀ [Nonempty (F.X d)] (α β : ℝ),
    0 < α → α < 1 → 0 < β → β < 1 →
    letI := A.stateSpace d
    let program := A.raw d α β
    let queryPoly := C*(psLearnScale d (F.representationSize d c) 1 α β)^p
    let runPoly := C*(psLearnScale d 0 1 α β)^p
    IsProbabilityMeasure program.seedLaw ∧ psTrySQAccuracy program (1/queryPoly) ∧
    (prepared = true → psNonadaptiveStat program) ∧
    (efficient = true → A.time d α β ≤ runPoly ∧ A.evaluateQueryTime d α β ≤ runPoly) ∧
    ∀ oracle, psPmfOracle (psLabelDistribution (dlUniformPMF F d) c) oracle →
      (∀ s, ∃ k : ℕ, k ≤ queryPoly ∧ s ∈ psStatHaltSet program oracle k Set.univ) ∧
      ENNReal.ofReal (1-β) ≤ psSQOut program oracle (psGoodHypEvent (dlUniformPMF F d) c α)

def dlPrintedInteractionSeparation : Prop :=
  ∀ efficient : Bool,
    (∀ F : DlFiniteLabelFamily, dlUniformSQLearns F true efficient → dlUniformSQLearns F false efficient) ∧
    (∃ F : DlFiniteLabelFamily, dlUniformSQLearns F false efficient ∧ ¬ dlUniformSQLearns F true efficient) ∧
    (∀ F : DlFiniteLabelFamily,
      dlUniformLocalLearns F true efficient → dlUniformLocalLearns F false efficient) ∧
    (∃ F : DlFiniteLabelFamily,
      dlUniformLocalLearns F false efficient ∧ ¬ dlUniformLocalLearns F true efficient)

def dlMaskedFamily : DlFiniteLabelFamily where
  X := DlDomain
  finiteX := fun _ => inferInstance
  concepts := fun d => {f | ∃ (r : DlBits d) (a : Bool), f = dlTarget r a}
  hypotheses := fun _ => Set.univ
  representationSize := fun d _ => d+1

abbrev DlOracle (d : ℕ) := DlBits d → Bool → DlQuery d → ℝ → ℝ

noncomputable def dlSignMean {d : ℕ} (r : DlBits d) (a : Bool) (q : DlQuery d) : ℝ :=
  dlAvg (fun u => if q u (dlTarget r a u) then -1 else 1)

def dlValidMaskOracle {d : ℕ} (O : DlOracle d) : Prop :=
  ∀ r a q τ, 0 < τ → τ < 1 → |O r a q τ - dlSignMean r a q| ≤ τ

noncomputable def dlMaskError {d : ℕ} (r : DlBits d) (a : Bool) (h : DlDomain d → Bool) : ℝ :=
  dlAvg (fun u => if h u = dlTarget r a u then 0 else 1)

def dlPrintedNonadaptiveMaskLower : Prop :=
  ∀ (d : ℕ), 0 < d → ∃ O : DlOracle d, dlValidMaskOracle O ∧
    ∀ (t : ℕ) (queries : Fin t → DlQuery d) (tolerances : Fin t → ℝ)
      (finish : (Fin t → ℝ) → DlDomain d → Bool),
      (∀ j, (2 : ℝ) ^ (-(d : ℝ)/3) ≤ tolerances j ∧ tolerances j < 1) →
      (1/2 : ℝ) - t / (2 : ℝ) ^ ((d : ℝ)/3 + 2) ≤
        dlAvg (fun key : DlBits d × Bool =>
          if (1/4 : ℝ) ≤ dlMaskError key.1 key.2
            (finish (fun j => O key.1 key.2 (queries j) (tolerances j)))
          then 1 else 0)

def dlPrintedMaskedSeparation : Prop :=
  dlUniformSQLearns dlMaskedFamily false true ∧
    ¬ dlUniformSQLearns dlMaskedFamily true false ∧ dlPrintedNonadaptiveMaskLower



theorem dlUniformSQInclusion (F : DlFiniteLabelFamily) (efficient : Bool)
    (learns : dlUniformSQLearns F true efficient) : dlUniformSQLearns F false efficient := by
  rcases learns with ⟨A, C, hC, p, h⟩
  refine ⟨A, C, hC, p, ?_⟩
  intro d c hc _ α β ha ha' hb hb'
  rcases h d c hc α β ha ha' hb hb' with ⟨hs, ht, _, he, ho⟩
  exact ⟨hs, ht, by simp, he, ho⟩

theorem dlUniformLocalInclusion (F : DlFiniteLabelFamily) (efficient : Bool)
    (learns : dlUniformLocalLearns F true efficient) : dlUniformLocalLearns F false efficient := by
  rcases learns with ⟨A, C, hC, p, h⟩
  refine ⟨A, C, hC, p, ?_⟩
  intro d c hc _ ε α β hε ha ha' hb hb'
  rcases h d c hc ε α β hε ha ha' hb hb' with ⟨hs0, hs, hq, hμ, hBudget, hGood, _, hEff⟩
  exact ⟨hs0, hs, hq, hμ, hBudget, hGood, by simp, hEff⟩

theorem dlBadFractionAsPrinted (d : ℝ) :
    (2 : ℝ) ^ (2*d/3-1) / (2 : ℝ) ^ (d+1) = 1 / (2 : ℝ) ^ (d/3+2) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [← Real.rpow_sub h2, one_div, ← Real.rpow_neg h2.le]
  congr 1
  ring



open scoped BigOperators

abbrev DpUBits (d : ℕ) := Fin d → Bool
abbrev DpUExample (d : ℕ) := DpUBits d × Fin d × Bool

def dpUParity {d : ℕ} (r x : DpUBits d) : Bool :=
  decide (Odd (∑ j, if r j && x j then (1 : ℕ) else 0))

def dpUMasked {d : ℕ} (r : DpUBits d) (a : Bool) (u : DpUExample d) : Bool :=
  if u.2.2 then r u.2.1 else Bool.xor (dpUParity r u.1) a

noncomputable def dpUMean {A : Type} [Fintype A] (g : A → ℝ) : ℝ :=
  (∑ x, g x) / Fintype.card A

noncomputable def dpUQuery {d : ℕ} (j : Fin d) (p : DpUExample d × Bool) : ℝ :=
  if p.1.2.1 = j ∧ p.1.2.2 = true ∧ p.2 = true then 1 else 0

noncomputable def dpURisk {d : ℕ} (r : DpUBits d) (a : Bool)
    (h : DpUExample d → Bool) : ℝ :=
  dpUMean fun u => if h u = dpUMasked r a u then 0 else 1

noncomputable def dpUFirstRound {d : ℕ} (answers : Fin d → ℝ) : DpUBits d :=
  fun j => decide ((1 : ℝ)/(4*d) < answers j)

def dpUWeakHyp {d : ℕ} (j₀ : Fin d) (r : DpUBits d)
    (u : DpUExample d) : Bool :=
  if u.2.2 then r u.2.1 else Bool.xor (dpUParity r u.1) (u.1 j₀)

def dpUWeakNonadaptive : Prop :=
  ∀ d : ℕ, 0 < d →
    ∃ (t : ℝ) (qs : Fin d → DpUExample d × Bool → ℝ)
      (respond : (Fin d → ℝ) → DpUExample d → Bool),
      t = 1/(4*(d:ℝ)+1) ∧
      (∀ j z, qs j z ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ (r : DpUBits d) (a : Bool) (answers : Fin d → ℝ),
        (∀ j, |answers j - dpUMean (fun u : DpUExample d => qs j (u, dpUMasked r a u))| ≤ t) →
        dpURisk r a (respond answers) = 1/4

theorem dpUQueryMass {d : ℕ} (hd : 0 < d) (r : DpUBits d) (a : Bool) (j : Fin d) :
    dpUMean (fun u : DpUExample d => dpUQuery j (u,dpUMasked r a u)) =
      if r j then (1:ℝ)/(2*d) else 0 := by
  classical
  unfold dpUMean
  have sum : (∑ u : DpUExample d, dpUQuery j (u,dpUMasked r a u)) =
      (Fintype.card (DpUBits d) : ℝ) * if r j then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    change (∑ x : DpUBits d, ∑ u : Fin d × Bool, _) = _
    simp only [Fintype.sum_prod_type, dpUQuery, dpUMasked]
    have zs (x : DpUBits d) (i : Fin d) :
      (∑ b : Bool, (if i = j ∧ b = true ∧ (if b = true then r i else Bool.xor (dpUParity r x) a) = true
        then (1 : ℝ) else 0)) = if i = j then (if r j then 1 else 0) else 0 := by
      rw [Fintype.sum_bool]
      by_cases hi : i = j
      · subst i
        cases r j <;> simp
      · simp [hi]
    simp only [zs, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hc : (0:ℝ) < Fintype.card (DpUBits d) := by exact_mod_cast Fintype.card_pos
  cases h : r j
  · simp [h]
  · simp only [h, Bool.true_eq, if_true, mul_one, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    <;> ring

def dpUFlip {d : ℕ} (j : Fin d) : DpUBits d ≃ DpUBits d where
  toFun x i := if i = j then ! x i else x i
  invFun x i := if i = j then ! x i else x i
  left_inv x := by
    funext i
    by_cases hi : i = j <;> simp [hi]
  right_inv x := by
    funext i
    by_cases hi : i = j <;> simp [hi]

theorem dpUHalf {d : ℕ} (j : Fin d) (a : Bool) :
    (∑ x : DpUBits d, if x j = a then (0:ℝ) else 1) =
       (Fintype.card (DpUBits d) : ℝ)/2 := by
  classical
  let D (x : DpUBits d) : ℝ := if x j = a then 0 else 1
  have sum_eq : (∑ x, D (dpUFlip j x)) = ∑ x, D x :=
    Equiv.sum_comp (dpUFlip j) D
  have pointwise (x : DpUBits d) : D x + D (dpUFlip j x) = 1 := by
    cases ha : a <;> cases hx : x j <;> simp [D, dpUFlip, ha, hx]
  have joint : (∑ x : DpUBits d, D x) + (∑ x : DpUBits d, D x) =
      (Fintype.card (DpUBits d) : ℝ) := by
    calc
      _ = (∑ x : DpUBits d, D x) + (∑ x : DpUBits d, D (dpUFlip j x)) := by rw [sum_eq]
      _ = ∑ x : DpUBits d, (D x + D (dpUFlip j x)) := Finset.sum_add_distrib.symm
      _ = _ := by simp [pointwise]
  change (∑ x, D x) = _
  linarith

theorem dpUWeakRisk {d : ℕ} (j₀ : Fin d) (r : DpUBits d) (a : Bool) :
    dpURisk r a (dpUWeakHyp j₀ r) = 1/4 := by
  classical
  unfold dpURisk dpUMean
  rw [Fintype.sum_prod_type]
  change (∑ x : DpUBits d, ∑ u : Fin d × Bool,
      if dpUWeakHyp j₀ r (x,u) = dpUMasked r a (x,u) then (0:ℝ) else 1) / _ = _
  simp only [Fintype.sum_prod_type]
  have localSum (x : DpUBits d) (i : Fin d) :
      (∑ b : Bool, if dpUWeakHyp j₀ r (x,i,b) = dpUMasked r a (x,i,b) then (0:ℝ) else 1) =
      if x j₀ = a then 0 else 1 := by
    rw [Fintype.sum_bool]
    cases h : dpUParity r x <;> cases ha : a <;> cases hx : x j₀ <;> simp [dpUWeakHyp, dpUMasked, h, ha, hx]
  simp only [localSum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← Finset.mul_sum,dpUHalf j₀ a,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  have hd : (0:ℝ) < d := by exact_mod_cast Fin.pos j₀
  have hc : (0:ℝ) < Fintype.card (DpUBits d) := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp
  <;> ring

theorem dpUProveWeakNonadaptive : dpUWeakNonadaptive := by
  intro d hd
  let j₀ : Fin d := ⟨0,hd⟩
  refine ⟨1/(4*(d:ℝ)+1), dpUQuery, fun answers => dpUWeakHyp j₀ (dpUFirstRound answers),
    rfl, ?_, ?_⟩
  · intro q z
    unfold dpUQuery
    split_ifs <;> norm_num
  intro r a answers hAns
  have dpos : (0:ℝ) < d := by exact_mod_cast hd
  have small : 1/(4*(d:ℝ)+1) < 1/(4*(d:ℝ)) := by
    have a : (0:ℝ) < 4*d := by positivity
    exact one_div_lt_one_div_of_lt a (by linarith)
  have hit : dpUFirstRound answers = r := by
    funext j
    have h := hAns j
    rw [dpUQueryMass hd r a j,abs_le] at h
    by_cases c : r j = true
    · have hh : (1:ℝ)/(4*d) < answers j := by
        rw [if_pos c] at h
        have E : (1:ℝ)/(2*d) = 2*(1/(4*d)) := by ring
        linarith [h.1]
      change decide ((1:ℝ)/(4*d) < answers j) = r j
      rw [c, decide_eq_true_eq]
      exact hh
    · have hh : ¬ ((1:ℝ)/(4*d) < answers j) := by
        rw [if_neg c, sub_zero] at h
        exact not_lt_of_ge (le_trans h.2 small.le)
      have cf : r j = false := by cases h : r j <;> simp_all
      change decide ((1:ℝ)/(4*d) < answers j) = r j
      rw [cf, decide_eq_false_iff_not]
      exact hh
  change dpURisk r a (dpUWeakHyp j₀ (dpUFirstRound answers)) = _
  rw [hit]
  exact dpUWeakRisk j₀ r a

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

def dpUOrdinarySuccessful {X Y H : Type} [DecidableEq Y] [Fintype H]
    [MeasurableSpace (X × Y)] (predict : H → X → Y) (D : Measure (X × Y)) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/2 →
    ∃ outputMass : H → ℝ,
      (∀ h, 0 ≤ outputMass h) ∧ (∑ h, outputMass h) = 1 ∧
      (∑ h, if η < plAgnosticRisk predict D h then outputMass h else 0) ≤ 1/4

theorem dpUOrdinaryHasGood {X Y H : Type} [DecidableEq Y] [Fintype H]
    [MeasurableSpace (X × Y)] (predict : H → X → Y) (D : Measure (X × Y))
    (canLearn : dpUOrdinarySuccessful predict D) (η : ℝ) (ηpos : 0 < η) (ηsmall : η < 1/2) :
    ∃ h : H, plAgnosticRisk predict D h ≤ η := by
  classical
  obtain ⟨outputMass,_,sumMass,badMass⟩ := canLearn η ηpos ηsmall
  by_contra! noGood
  simp only [noGood,ite_true,sumMass] at badMass
  norm_num at badMass

noncomputable def dpUPACFailMass {X Y H : Type} [DecidableEq Y] [Fintype H]
    {n : ℕ} [MeasurableSpace (X × Y)] (predict : H → X → Y) (D : Measure (X × Y))
    (ε α : ℝ) (z : Fin n → X × Y) : ℝ :=
  ∑ h, if α < plAgnosticRisk predict D h then plExpProbability predict ε z h else 0

noncomputable def dpUPolyBitRate (bits : ℕ) : ℝ :=
  ((bits : ℝ)+1)*Real.log 2

theorem dpULogCardBound {H : Type} [Fintype H] [Nonempty H] {bits : ℕ}
    (encode : H ↪ (Fin (bits+1) → Bool)) :
    Real.log (Fintype.card H) ≤ dpUPolyBitRate bits := by
  have bound : Fintype.card H ≤ 2^(bits+1) := by
    simpa using Fintype.card_le_of_injective _ encode.injective
  have pos : (0:ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have rank : (Fintype.card H : ℝ) ≤ (2:ℝ)^(bits+1) := by exact_mod_cast bound
  calc
    _ ≤ Real.log ((2:ℝ)^(bits+1)) := Real.log_le_log pos rank
    _ = _ := by rw [Real.log_pow]; simp [dpUPolyBitRate]

def dpUPrivateShortOutput : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ (d bits : ℕ) (X Y H : Type) [Fintype X] [Fintype Y] [DecidableEq Y]
      [Fintype H] [Nonempty H] [MeasurableSpace X] [MeasurableSpace Y]
      [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
      (encode : H ↪ (Fin (bits+1) → Bool)) (predict : H → X → Y),
      (∀ n ε, 0 < ε → plFinitePrivate (n := n) ε (plExpProbability predict ε)) ∧
      ∀ (D : Measure (X × Y)) [IsProbabilityMeasure D] (n : ℕ)
        (samples : Measure (Fin n → X × Y)) [IsProbabilityMeasure samples]
        (ε α β : ℝ), 0 < n → 0 < ε → 0 < α → α < 1/2 → 0 < β → β < 1/2 →
        iIndepFun (fun (j : Fin n) (z : Fin n → X × Y) => z j) samples →
        (∀ j : Fin n, Measure.map (fun (z : Fin n → X × Y) => z j) samples = D) →
        dpUOrdinarySuccessful predict D →
        (K*(Real.log (Fintype.card H)+Real.log (1/β))*max (1/(ε*α)) (1/α^2) ≤ n ∨
         K*(dpUPolyBitRate bits+Real.log (1/β))*max (1/(ε*α)) (1/α^2) ≤ n) →
        (∫ z, dpUPACFailMass predict D ε α z ∂samples) ≤ β

theorem dpUProvePrivateShortOutput : dpUPrivateShortOutput := by
  classical
  obtain ⟨C,hC,hLearner⟩ := prove_claim_4
  refine ⟨4*C, by positivity, ?_⟩
  intro d bits X Y H _ _ _ _ _ _ _ _ _ encode predict
  obtain ⟨privacy,utility⟩ := hLearner X Y H predict
  refine ⟨privacy,?_⟩
  intro D _ n samples _ ε α β hn hε hα hα' hβ hβ' independence marginals possible h
  let L := Real.log (Fintype.card H) + Real.log (1/β)
  let half := α/2
  have halfPos : 0 < half := by dsimp [half]; linarith
  have g : 1/(ε*half) = 2*(1/(ε*α)) := by dsimp [half]; ring
  have q : 1/half^2 = 4*(1/α^2) := by dsimp [half]; ring
  have maxScale : max (1/(ε*half)) (1/half^2) ≤ 4*max (1/(ε*α)) (1/α^2) := by
    rw [g,q]
    have hp : 0 ≤ 1/(ε*α) := by positivity
    have h₁ : 1/(ε*α) ≤ max (1/(ε*α)) (1/α^2) := le_max_left _ _
    have h₂ : 1/α^2 ≤ max (1/(ε*α)) (1/α^2) := le_max_right _ _
    exact max_le (by linarith) (by linarith)
  have logH : 0 ≤ Real.log (Fintype.card H) := by
    apply Real.log_nonneg
    exact_mod_cast Fintype.card_pos
  have logB : 0 ≤ Real.log (1/β) := by
    apply Real.log_nonneg
    exact (le_div_iff₀ hβ).2 (by linarith)
  have Lnonneg : 0 ≤ L := add_nonneg logH logB
  have hBound : (4*C)*L*max (1/(ε*α)) (1/α^2) ≤ n := by
    rcases h with h | h
    · exact h
    · have hL : L ≤ dpUPolyBitRate bits+Real.log (1/β) :=
        add_le_add (dpULogCardBound encode) le_rfl
      have hm : 0 ≤ max (1/(ε*α)) (1/α^2) :=
        (by positivity : (0:ℝ) ≤ 1/(ε*α)).trans (le_max_left _ _)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity)) hm).trans h
  have t : C*L*max (1/(ε*half)) (1/half^2) ≤ n := calc
    _ ≤ C*L*(4*max (1/(ε*α)) (1/α^2)) := mul_le_mul_of_nonneg_left maxScale (by positivity)
    _ = (4*C)*L*max (1/(ε*α)) (1/α^2) := by ring
    _ ≤ n := hBound
  have halfSmall : half < 1/2 := by dsimp [half]; linarith
  obtain ⟨h₀,opt,err⟩ := utility D n samples ε half β hn hε halfPos halfSmall hβ hβ'
    independence marginals t
  obtain ⟨candidate,candidateGood⟩ := dpUOrdinaryHasGood predict D possible half halfPos halfSmall
  have best : plAgnosticRisk predict D h₀ + half ≤ α := by
    have step := (opt candidate).trans candidateGood
    dsimp [half] at *
    linarith
  have bounded (z : Fin n → X × Y) :
      dpUPACFailMass predict D ε α z ≤
        plAgnosticFailMass predict (plAgnosticRisk predict D) (plAgnosticRisk predict D h₀) ε half z := by
    unfold dpUPACFailMass plAgnosticFailMass
    apply Finset.sum_le_sum
    intro h _
    split_ifs with hαbad hHalfBad hHalfBad
    · rfl
    · exact False.elim (hHalfBad (best.trans_lt hαbad))
    · exact plExpProbNonneg predict ε z h
    · rfl
  have ia : Integrable (fun z => dpUPACFailMass predict D ε α z) samples :=
    Integrable.of_finite
  have ib : Integrable (fun z => plAgnosticFailMass predict (plAgnosticRisk predict D)
    (plAgnosticRisk predict D h₀) ε half z) samples := Integrable.of_finite
  exact (integral_mono ia ib bounded).trans err

noncomputable def dpUIndexedMean {d : ℕ} (r : DpUBits d) (a : Bool)
    (query : (DpUBits d × Fin d) × Bool → ℝ) : ℝ :=
  dpUMean (fun z : DpUBits d × Fin d =>
    query (z, dpUMasked r a (z.1,z.2,false)))

noncomputable def dpUStripQuery {d : ℕ}
    (query : (DpUBits d × Fin d) × Bool → ℝ) (z : DpUBits d × Bool) : ℝ :=
  dpUMean (fun i : Fin d => query ((z.1,i),z.2))

theorem dpUMeanProduct {A B : Type} [Fintype A] [Fintype B]
    (g : A × B → ℝ) :
    dpUMean g = dpUMean (fun x : A => dpUMean (fun y : B => g (x,y))) := by
  classical
  simp only [dpUMean,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,div_eq_mul_inv,
    ← Finset.sum_mul,mul_inv_rev]
  ring

theorem dpUIndexedMeanEq {d : ℕ} (r : DpUBits d) (a : Bool)
    (query : (DpUBits d × Fin d) × Bool → ℝ) :
    dpUIndexedMean r a query =
      dpUMean (fun x : DpUBits d =>
        dpUStripQuery query (x,Bool.xor (dpUParity r x) a)) := by
  rw [dpUIndexedMean,dpUMeanProduct]
  rfl

theorem dpUIndexedErrorEq {d : ℕ} (r : DpUBits d) (a : Bool)
    (h : DpUBits d × Fin d → Bool) :
    dpUMean (fun z : DpUBits d × Fin d =>
      if h z = dpUMasked r a (z.1,z.2,false) then (0:ℝ) else 1) =
    dpUMean (fun i : Fin d =>
      dpUMean (fun x : DpUBits d => if h (x,i) = Bool.xor (dpUParity r x) a then (0:ℝ) else 1)) := by
  classical
  let g (z : DpUBits d × Fin d) : ℝ :=
    if h z = dpUMasked r a (z.1,z.2,false) then 0 else 1
  calc
    _ = dpUMean (fun z : Fin d × DpUBits d => g (z.2,z.1)) := by
      unfold dpUMean
      change (∑ z : DpUBits d × Fin d, g z) / Fintype.card (DpUBits d × Fin d) =
        (∑ z : Fin d × DpUBits d, g ((Equiv.prodComm (Fin d) (DpUBits d)) z)) /
          Fintype.card (Fin d × DpUBits d)
      rw [Equiv.sum_comp (Equiv.prodComm _ _) g,Fintype.card_prod,Fintype.card_prod,Nat.mul_comm]
    _ = _ := by rw [dpUMeanProduct]; rfl

theorem dpUStripQueryBound {d : ℕ} (hd : 0 < d) {q : (DpUBits d × Fin d) × Bool → ℝ}
    (hq : ∀ z, q z ∈ Set.Icc (-1:ℝ) 1) (z : DpUBits d × Bool) :
    dpUStripQuery q z ∈ Set.Icc (-1:ℝ) 1 := by
  unfold dpUStripQuery dpUMean
  have h : (0:ℝ) < Fintype.card (Fin d) := by
    rw [Fintype.card_fin]
    exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ h).mpr
    calc
      _ = ∑ _ : Fin d, (-1:ℝ) := by simp [mul_comm, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => (hq ((z.1,i),z.2)).1
  · apply (div_le_iff₀ h).mpr
    calc
      _ ≤ ∑ _ : Fin d, (1:ℝ) := Finset.sum_le_sum fun i _ => (hq ((z.1,i),z.2)).2
      _ = _ := by simp

def dpUBZeroOracleEquivalence : Prop :=
  (∀ d (r : DpUBits d) a (q : (DpUBits d × Fin d) × Bool → ℝ),
    dpUIndexedMean r a q =
      dpUMean (fun x : DpUBits d => dpUStripQuery q (x,Bool.xor (dpUParity r x) a))) ∧
  (∀ d, 0 < d → ∀ q : (DpUBits d × Fin d) × Bool → ℝ,
    (∀ z, q z ∈ Set.Icc (-1:ℝ) 1) → ∀ z, dpUStripQuery q z ∈ Set.Icc (-1:ℝ) 1) ∧
  (∀ d (r : DpUBits d) a (h : DpUBits d × Fin d → Bool),
    dpUMean (fun z : DpUBits d × Fin d =>
      if h z = dpUMasked r a (z.1,z.2,false) then (0:ℝ) else 1) =
    dpUMean (fun i : Fin d =>
      dpUMean (fun x : DpUBits d => if h (x,i) = Bool.xor (dpUParity r x) a then (0:ℝ) else 1)))

theorem dpUProveBZeroOracleEquivalence : dpUBZeroOracleEquivalence :=
  ⟨fun _ => dpUIndexedMeanEq, fun _ hd _ => dpUStripQueryBound hd, fun _ => dpUIndexedErrorEq⟩
theorem dpUBZeroGoodSlice {d : ℕ} (hd : 0 < d) (r : DpUBits d) (a : Bool)
    (h : DpUBits d × Fin d → Bool) {α : ℝ}
    (good : dpUMean (fun z : DpUBits d × Fin d =>
      if h z = dpUMasked r a (z.1,z.2,false) then (0:ℝ) else 1) ≤ α) :
    ∃ i : Fin d,
      dpUMean (fun x : DpUBits d =>
        if h (x,i) = Bool.xor (dpUParity r x) a then (0:ℝ) else 1) ≤ α := by
  classical
  let score (i : Fin d) :=
    dpUMean (fun x : DpUBits d => if h (x,i) = Bool.xor (dpUParity r x) a then (0:ℝ) else 1)
  obtain ⟨i,_,opt⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin d)) score (by
    exact ⟨⟨0,hd⟩,Finset.mem_univ _⟩)
  refine ⟨i,?_⟩
  change score i ≤ α
  apply le_trans _ good
  rw [dpUIndexedErrorEq]
  change score i ≤ dpUMean score
  unfold dpUMean
  have pos : (0:ℝ) < Fintype.card (Fin d) := by rw [Fintype.card_fin]; exact_mod_cast hd
  apply (le_div_iff₀ pos).mpr
  calc
    _ = ∑ _ : Fin d, score i := by simp [nsmul_eq_mul,mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun j hj => opt j hj)

theorem dpUBZeroLiftHyp {d : ℕ} (hd : 0 < d) (r : DpUBits d) (a : Bool)
    (h : DpUBits d → Bool) :
    dpUMean (fun z : DpUBits d × Fin d =>
        if h z.1 = dpUMasked r a (z.1,z.2,false) then (0:ℝ) else 1) =
      dpUMean (fun x : DpUBits d => if h x = Bool.xor (dpUParity r x) a then (0:ℝ) else 1) := by
  classical
  rw [dpUIndexedErrorEq (h := fun z => h z.1)]
  let error := dpUMean (fun x : DpUBits d =>
    if h x = Bool.xor (dpUParity r x) a then (0:ℝ) else 1)
  change dpUMean (fun _ : Fin d => error) = error
  unfold dpUMean
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hpos : (0:ℝ) < Fintype.card (Fin d) := by rw [Fintype.card_fin]; exact_mod_cast hd
  exact mul_div_cancel_left₀ _ hpos.ne'

open scoped BigOperators

def dpUSign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def dpUCorrelation {X : Type} [Fintype X]
    (μ : X → ℝ) (c h : X → Bool) : ℝ :=
  ∑ x, μ x * (dpUSign (c x) * dpUSign (h x))

noncomputable def dpUFairError {X : Type} [Fintype X]
    (μ : X → ℝ) (c h : X → Bool) : ℝ :=
  ∑ x, μ x * if c x = h x then 0 else 1

theorem dpUCorrelateError {X : Type} [Fintype X]
    (μ : X → ℝ) (norm : (∑ x, μ x) = 1) (c h : X → Bool) :
    dpUCorrelation μ c h = 1 - 2 * dpUFairError μ c h := calc
  _ = ∑ x, (μ x - 2 * (μ x * if c x = h x then 0 else 1)) := by
    unfold dpUCorrelation
    refine Finset.sum_congr rfl ?_
    intro x _
    cases c x <;> cases h x <;> unfold dpUSign <;> norm_num <;> ring
  _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum,norm]; rfl

theorem dpUCorrelateFlip {X : Type} [Fintype X]
    (μ : X → ℝ) (c h : X → Bool) :
    dpUCorrelation μ c (fun x => !(h x)) = -dpUCorrelation μ c h := by
  simp only [dpUCorrelation, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  cases h x <;> unfold dpUSign <;> norm_num <;> ring

def dpUCoveringWeakBatch : Prop :=
  ∀ (X : Type) [Fintype X] (μ : X → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x) = 1 →
    ∀ (concepts : Set (X → Bool)) (m : ℕ), 0 < m →
    ∀ (reference : Fin m → X → Bool) (γ : ℝ), 0 < γ →
      (∀ c ∈ concepts, ∃ j, γ ≤ |dpUCorrelation μ c (reference j)|) →
      ∃ (finish : (Fin m → ℝ) → X → Bool), ∀ c ∈ concepts, ∀ (answers : Fin m → ℝ),
        (∀ j, |answers j - dpUCorrelation μ c (reference j)| ≤ γ/4) →
        dpUFairError μ c (finish answers) ≤ 1/2 - γ/4

theorem dpUProveCoveringWeakBatch : dpUCoveringWeakBatch := by
  classical
  intro X _ μ μnonneg μnorm concepts m mpos ref γ γpos cover
  have found (answers : Fin m → ℝ) :
      ∃ j : Fin m, ∀ i : Fin m, |answers i| ≤ |answers j| := by
    obtain ⟨j,_,best⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
      (fun j => |answers j|) (by exact ⟨⟨0,mpos⟩,Finset.mem_univ _⟩)
    exact ⟨j,fun i => best i (Finset.mem_univ i)⟩
  let choose (answers : Fin m → ℝ) := Classical.choose (found answers)
  refine ⟨fun answers x => if 0 ≤ answers (choose answers) then
    ref (choose answers) x else !(ref (choose answers) x),?_⟩
  intro c hc answers oracle
  obtain ⟨i,hi⟩ := cover c hc
  let j := choose answers
  have maxAbs := Classical.choose_spec (found answers) i
  change |answers i| ≤ |answers j| at maxAbs
  have small : |dpUCorrelation μ c (ref i) - answers i| ≤ γ/4 := by
    rw [abs_sub_comm]
    exact oracle i
  have tri : |dpUCorrelation μ c (ref i)| ≤
      |dpUCorrelation μ c (ref i) - answers i| + |answers i| := by
    calc
      _ = |dpUCorrelation μ c (ref i) - answers i + answers i| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have corrLarge : 3*γ/4 ≤ |answers j| := by linarith
  have corr := oracle j
  rw [abs_le] at corr
  change dpUFairError μ c (fun x => if 0 ≤ answers j then ref j x else !(ref j x)) ≤ _
  by_cases h : 0 ≤ answers j
  · rw [abs_of_nonneg h] at corrLarge
    simp only [if_pos h]
    have eq := dpUCorrelateError μ μnorm c (ref j)
    linarith [corr.2]
  · rw [abs_of_neg (lt_of_not_ge h)] at corrLarge
    simp only [if_neg h]
    have eq := dpUCorrelateError μ μnorm c (fun x => !(ref j x))
    rw [dpUCorrelateFlip] at eq
    linarith [corr.1]

open scoped BigOperators

abbrev DpUSample (d n : ℕ) := Fin n → DpUBits d × Bool

def dpUBinaryOutputMass {d : ℕ} (law : DpUBits d → ℝ)
    (x : DpUBits d) (y : Bool) : ℝ :=
  ∑ h, if dpUParity h x = y then law h else 0

theorem dpUBinaryOutputSplit {d : ℕ} (law : DpUBits d → ℝ) (x : DpUBits d) :
    dpUBinaryOutputMass law x false + dpUBinaryOutputMass law x true = ∑ h, law h := by
  classical
  unfold dpUBinaryOutputMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro h _
  cases hx : dpUParity h x <;> simp [hx]

def dpUUniformPointRate (cost : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∃ d₀ : ℕ, ∃ C : ℝ, 0 < C ∧
    ∃ m : ℕ → ℝ → ℝ → ℝ → ℕ,
    ∃ A : ∀ d ε α β, DpUSample d (m d ε α β) → DpUBits d → ℝ,
    (∀ d ε α β (z : DpUSample d (m d ε α β)),
      (∀ h, 0 ≤ A d ε α β z h) ∧ (∑ h, A d ε α β z h) = 1) ∧
    ∀ d, d₀ ≤ d → 0 < d → ∀ ε α β : ℝ,
      0 < ε → 0 < α → α < 1/2 → 0 < β → β < 1/2 →
      (m d ε α β : ℝ) ≤ C * cost d α β / ε ∧
      ∀ x r : DpUBits d,
        1-β ≤ dpUBinaryOutputMass (A d ε α β (fun _ => (x,dpUParity r x))) x (dpUParity r x)

theorem dpURefuteUniformPointRate (cost : ℕ → ℝ → ℝ → ℝ) : ¬ dpUUniformPointRate cost := by
  classical
  rintro ⟨d₀,C,hC,m,A,law,hyp⟩
  let d := d₀+1
  let j₀ : Fin d := ⟨0, by dsimp [d]; omega⟩
  let ε := abs (C * cost d (1/4) (1/4)) + 1
  have εpos : 0 < ε := by exact add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have bound := hyp d (by dsimp [d]; omega) (by dsimp [d]; omega) ε (1/4) (1/4)
    εpos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have small : C * cost d (1/4) (1/4) / ε < 1 := by
    apply (div_lt_iff₀ εpos).2
    rw [one_mul]
    dsimp [ε]
    linarith [le_abs_self (C * cost d (1/4) (1/4))]
  have sampleZero : m d ε (1/4) (1/4) = 0 := by
    have realLt := bound.1.trans_lt small
    have : m d ε (1/4) (1/4) < 1 := by exact_mod_cast realLt
    omega
  let x : DpUBits d := fun i => decide (i = j₀)
  let r₀ : DpUBits d := fun _ => false
  have p₀ : dpUParity r₀ x = false := by simp [dpUParity,r₀]
  have p₁ : dpUParity x x = true := by
    have oneBit : (∑ j : Fin d, if x j && x j then (1 : ℕ) else 0) = 1 := by
      simp [x, Bool.and_self]
    unfold dpUParity
    rw [oneBit]
    decide
  have eqS : (fun _ : Fin (m d ε (1/4) (1/4)) => (x,dpUParity r₀ x)) =
      (fun _ => (x,dpUParity x x)) := by
    funext j
    have bad : (j : ℕ) < 0 := j.isLt.trans_eq sampleZero
    omega
  have s₀ := bound.2 x r₀
  have s₁ := bound.2 x x
  rw [eqS,p₀] at s₀
  rw [p₁] at s₀ s₁
  let z : DpUSample d (m d ε (1/4) (1/4)) := fun _ => (x,true)
  change (1:ℝ)-1/4 ≤ dpUBinaryOutputMass (A d ε (1/4) (1/4) z) x false at s₀
  change (1:ℝ)-1/4 ≤ dpUBinaryOutputMass (A d ε (1/4) (1/4) z) x true at s₁
  have split := dpUBinaryOutputSplit (A d ε (1/4) (1/4) z) x
  rw [(law d ε (1/4) (1/4) z).2] at split
  linarith

noncomputable def dpUParitySampleCost (d : ℕ) (α β : ℝ) : ℝ :=
  ((d : ℝ) + Real.log (1/β)) / α

noncomputable def dpUPrintedHeadlineCost (d : ℕ) (α β : ℝ) : ℝ :=
  (Real.log (1/β)/Real.log 2) *
    (((d : ℝ) + Real.log (1/β)/Real.log 2)/α)

noncomputable def dpUFinalParityRemarkCost (d : ℕ) (α β : ℝ) : ℝ :=
  Real.log (1/β) * dpUParitySampleCost d α β

theorem dpURefuteNoCeilHeadlineRate : ¬ dpUUniformPointRate dpUPrintedHeadlineCost :=
  dpURefuteUniformPointRate _

theorem dpURefuteNoCeilFinalParityRate : ¬ dpUUniformPointRate dpUFinalParityRemarkCost :=
  dpURefuteUniformPointRate _

theorem dpURefuteNoCeilPlainPacRate : ¬ dpUUniformPointRate dpUParitySampleCost :=
  dpURefuteUniformPointRate _

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

theorem dpUAgnosticRateEq (ε α : ℝ) (hε : 0 < ε) (hα : 0 < α) :
    max (1/(ε*α)) (1/α^2) = (if ε < α then α/ε else 1) * (1/α^2) := by
  have pos : (0:ℝ) < α^2 := by positivity
  have prod : 0 < ε*α := by positivity
  by_cases h : ε < α
  · rw [if_pos h,max_eq_left]
    · field_simp
    · exact one_div_le_one_div_of_le prod (by nlinarith [mul_lt_mul_of_pos_right h hα])
  · rw [if_neg h,one_mul,max_eq_right]
    exact one_div_le_one_div_of_le pos (by nlinarith [mul_le_mul_of_nonneg_right (le_of_not_gt h) hα.le])

def dpUPublishedAgnosticTradeoff : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ (X Y H : Type) [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype H] [Nonempty H]
      [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
      (predict : H → X → Y),
      (∀ n ε, 0 < ε → plFinitePrivate (n := n) ε (plExpProbability predict ε)) ∧
      ∀ (D : Measure (X × Y)) [IsProbabilityMeasure D] (n : ℕ)
        (S : Measure (Fin n → X × Y)) [IsProbabilityMeasure S] (ε α β : ℝ),
        0 < n → 0 < ε → 0 < α → α < 1/2 → 0 < β → β < 1/2 →
        iIndepFun (fun (i : Fin n) (z : Fin n → X × Y) => z i) S →
        (∀ i : Fin n, Measure.map (fun (z : Fin n → X × Y) => z i) S = D) →
        let budget := K*(Real.log (Fintype.card H)+Real.log (1/β))*(1/α^2)
        let guarantee (s : ℝ) :=
          ∃ h₀ : H, (∀ h, plAgnosticRisk predict D h₀ ≤ plAgnosticRisk predict D h) ∧
            (∫ z, plAgnosticFailMass predict (plAgnosticRisk predict D)
              (plAgnosticRisk predict D h₀) s α z ∂S) ≤ β
        (budget ≤ (n:ℝ) → guarantee α) ∧
        (budget*(if ε < α then α/ε else 1) ≤ (n:ℝ) → guarantee ε)

theorem dpUProvePublishedAgnosticTradeoff : dpUPublishedAgnosticTradeoff := by
  obtain ⟨K,Kpos,h⟩ := prove_claim_4
  refine ⟨K,Kpos,?_⟩
  intro X Y H _ _ _ _ _ _ _ _ _ predict
  obtain ⟨privacy,utility⟩ := h X Y H predict
  refine ⟨privacy,?_⟩
  intro D _ n S _ ε α β hn hε hα hα' hβ hβ' I M
  dsimp
  constructor
  · intro b
    apply utility D n S α α β hn hα hα hα' hβ hβ' I M
    rw [dpUAgnosticRateEq α α hα hα]
    simpa using b
  · intro b
    apply utility D n S ε α β hn hε hα hα' hβ hβ' I M
    rw [dpUAgnosticRateEq ε α hε hα, ← mul_assoc]
    simpa only [mul_comm (if ε < α then α / ε else 1) (1 / α^2), mul_assoc] using b

open MeasureTheory Set
open scoped ENNReal

theorem dpULaplaceShiftSingleton (scale μ w : ℝ) :
    (Measure.map (fun η : ℝ => μ+η) (psLaplace scale)) {w} = 0 := by
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have eq : (fun η : ℝ => μ+η) ⁻¹' {w} = {w-μ} := by
    ext η
    simp only [Set.mem_preimage,Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  rw [eq,psLaplaceSingleton]

theorem dpULaplaceHasNoProposalAtom (scale : ℝ) {D : Type} (g : D → ℝ) (base : D) :
    ¬ ∃ w : ℝ, 0 < (Measure.map (fun η : ℝ => g base+η) (psLaplace scale)) {w} := by
  rintro ⟨w,hw⟩
  rw [dpULaplaceShiftSingleton] at hw
  exact lt_irrefl _ hw

open scoped BigOperators

def dpUWeakSQModel (F : PsLabelFamily) (prepared : Bool) : Prop :=
  ∃ A : PsSQLearner F, ∃ C : ℝ, 4 ≤ C ∧ ∃ p : ℕ,
    ∀ d (c : F.X d → Bool), c ∈ F.concepts d →
    ∀ μ : PMF (F.X d),
    letI := A.stateSpace d
    let complexity := C * (1 + (d : ℝ) + F.representationSize d c)^p
    let program := A.raw d (1/2 - 1/complexity) (1/3)
    IsProbabilityMeasure program.seedLaw ∧ psTrySQAccuracy program (1/complexity) ∧
      (prepared = true → psNonadaptiveStat program) ∧
      ∀ oracle, psPmfOracle (psLabelDistribution μ c) oracle →
        (∀ s, ∃ k : ℕ, (k : ℝ) ≤ complexity ∧ s ∈ psStatHaltSet program oracle k Set.univ) ∧
        ENNReal.ofReal (2/3) ≤
          psSQOut program oracle (psGoodHypEvent μ c (1/2 - 1/complexity))

def dpUWeakSQEquivalence : Prop :=
  ∀ F : PsLabelFamily, dpUWeakSQModel F false ↔ dpUWeakSQModel F true

def dpUParitySampleProbability {d n : ℕ} (law : DpUBits d → ℝ) (x : Fin n → DpUBits d) : ℝ :=
  ∏ i, law (x i)

noncomputable def dpUParityRisk {d : ℕ} (law : DpUBits d → ℝ) (h r : DpUBits d) : ℝ :=
  ∑ x, if dpUParity h x = dpUParity r x then 0 else law x

noncomputable def dpUParityPACRate (cost : ℕ → ℝ → ℝ → ℝ) (privately : Bool) : Prop :=
  ∃ d₀ : ℕ, ∃ C : ℝ, 0 < C ∧
    ∃ m : ℕ → ℝ → ℝ → ℝ → ℕ,
    ∃ A : ∀ d ε α β, DpUSample d (m d ε α β) → DpUBits d → ℝ,
    (∀ d ε α β z, (∀ h, 0 ≤ A d ε α β z h) ∧ ∑ h, A d ε α β z h = 1) ∧
    ∀ (d : ℕ), d₀ ≤ d → 0 < d → ∀ ε α β : ℝ,
      0 < ε → 0 < α → α < 1/2 → 0 < β → β < 1/2 →
      (m d ε α β : ℝ) ≤ C * cost d α β / (if privately then ε else 1) ∧
      (privately = true → plFinitePrivate ε (A d ε α β)) ∧
      ∀ r (law : DpUBits d → ℝ), (∀ x, 0 ≤ law x) → ∑ x, law x = 1 →
        1 - β ≤ ∑ x : Fin (m d ε α β) → DpUBits d,
          dpUParitySampleProbability law x *
            (∑ h : DpUBits d,
              if dpUParityRisk law h r ≤ α then
                A d ε α β (fun j => (x j, dpUParity r (x j))) h
              else 0)

def dpUPublishedParityRemark : Prop :=
  dpUParityPACRate dpUParitySampleCost false ∧ dpUParityPACRate dpUFinalParityRemarkCost true
def dpUGenericPACFor {X H : Type} [Fintype X] [Fintype H]
    (predict : H → X → Bool) (m : ℕ) (A : (Fin m → X × Bool) → H → ℝ) (α β : ℝ) : Prop :=
  (∀ z, (∀ h, 0 ≤ A z h) ∧ ∑ h, A z h = 1) ∧
  ∀ (r : H) (law : X → ℝ), (∀ x, 0 ≤ law x) → ∑ x, law x = 1 →
    1 - β ≤ ∑ x : Fin m → X,
      (∏ i, law (x i)) * (∑ h : H,
        if (∑ u : X, if predict h u = predict r u then 0 else law u) ≤ α
        then A (fun i => (x i,predict r (x i))) h else 0)

noncomputable def dpUGenericPACComparison : Prop :=
  ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
    ∀ (X H : Type) [Fintype X] [Fintype H] [Nonempty H] (predict : H → X → Bool)
      (ε α β : ℝ), 0 < ε → 0 < α → α < 1/2 → 0 < β → β < 1/2 →
    let rate := (Real.log (Fintype.card H) + Real.log (1/β))/α
    (∃ m : ℕ, ∃ A, (m : ℝ) ≤ C₀*rate ∧ dpUGenericPACFor predict m A α β) ∧
    (∃ m : ℕ, ∃ A, (m : ℝ) ≤ C₁*(rate/ε) ∧
      plFinitePrivate ε A ∧ dpUGenericPACFor predict m A α β)

def dpUCompleteAgnosticPACRemark : Prop :=
  dpUPublishedAgnosticTradeoff ∧ dpUGenericPACComparison



noncomputable def claim_9 : Prop := psFullPrintedPrivateParity

theorem refute_claim_9 : ¬ claim_9 := psRefuteFullPrintedPrivateParity

noncomputable def claim_10 : Prop := psFullPrintedAmplifierPrivacy

theorem refute_claim_10 : ¬ claim_10 := psRefuteFullPrintedAmplifierPrivacy

noncomputable def claim_11 : Prop := psFullPrintedAmplifierUtility

theorem refute_claim_11 : ¬ claim_11 := psRefuteFullPrintedAmplifierUtility

noncomputable def claim_12 : Prop := psOneLocalSQUtility

theorem refute_claim_12 : ¬ claim_12 := psRefuteOneLocalSQUtility

noncomputable def claim_13 : Prop := psPrintedLocalSQSimulation

theorem refute_claim_13 : ¬ claim_13 := psRefutePrintedLocalSQSimulation

noncomputable def claim_14 : Prop := psPrintedLocalToSQ

noncomputable def claim_15 : Prop := psPrintedNonadaptiveToSQ

noncomputable def claim_16 : Prop := psPrintedInteractiveToSQ

noncomputable def claim_17 : Prop := psPrintedLocalSQEquivalence

noncomputable def claim_18 : Prop := dlPrintedLocalPrivateSeparation

noncomputable def claim_19 : Prop := dlPrintedMaskedSeparation

noncomputable def claim_20 : Prop := dlPrintedInteractionSeparation

noncomputable def claim_21 : Prop := dlPrintedAdaptive

theorem prove_claim_21 : claim_21 := dlProvePrintedAdaptive

noncomputable def claim_22 : Prop := dlPrintedChernoff

theorem prove_claim_22 : claim_22 := dlProvePrintedChernoff

noncomputable def claim_25 : Prop := dpUCompleteAgnosticPACRemark

noncomputable def claim_26 : Prop := dpUPrivateShortOutput

theorem prove_claim_26 : claim_26 := dpUProvePrivateShortOutput

noncomputable def claim_30 : Prop := dpUWeakNonadaptive

theorem prove_claim_30 : claim_30 := dpUProveWeakNonadaptive

noncomputable def claim_31 : Prop := dpUWeakSQEquivalence

noncomputable def claim_34 : Prop := dpUPublishedParityRemark

noncomputable def claim_32 : Prop := dpUBZeroOracleEquivalence

theorem prove_claim_32 : claim_32 := dpUProveBZeroOracleEquivalence

end Audit.A3766
