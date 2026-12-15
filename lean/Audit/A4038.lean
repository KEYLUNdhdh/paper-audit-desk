import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4038

open Finset
open scoped BigOperators Classical

abbrev LV (n : ℕ) := Fin n → ℝ
abbrev LX (n m : ℕ) := Fin m → LV n
variable {n m : ℕ}

noncomputable def lrDot (x y : LV n) : ℝ := ∑ i, x i*y i
noncomputable def lrSq (x : LV n) := lrDot x x
noncomputable def lrPlus (x : LV n) (g : ℝ) (z : LV n) : LV n := fun i => x i + g*z i
noncomputable def lrFit (X : LX n m) (b : LV m) : LV n := fun i => ∑ j, b j*X j i
noncomputable def lrLoss (y μ : LV n) := lrSq (y - μ)
noncomputable def lrT (b : LV m) := ∑ j, |b j|
noncomputable def lrC (X : LX n m) (y μ : LV n) : LV m := fun j => lrDot (X j) (y-μ)
def lrCentered (y : LV n) := (∑ i, y i) = 0
def lrDesign (X : LX n m) : Prop :=
  (∀ j, lrCentered (X j) ∧ lrSq (X j) = 1) ∧ (∀ b, lrFit X b = 0 → b = 0)
def lrLasso (X : LX n m) (y : LV n) (t : ℝ) (b : LV m) :=
  lrT b ≤ t ∧ ∀ z, lrT z ≤ t → lrLoss y (lrFit X b) ≤ lrLoss y (lrFit X z)
def lrOLS (X : LX n m) (y : LV n) (I : Finset (Fin m)) (b : LV m) :=
  (∀ j, j ∉ I → b j = 0) ∧ ∀ j ∈ I, lrC X y (lrFit X b) j = 0

lemma lrNonneg (x : LV n) : 0 ≤ lrSq x :=
  sum_nonneg (s := univ) (f := fun i => x i * x i) (fun i _ => mul_self_nonneg (x i))
lemma lrVanish (x : LV n) (h : lrSq x = 0) : x = 0 := by
  funext i
  have h1 : x i * x i ≤ lrSq x :=
    single_le_sum (f:=fun j => x j*x j) (fun j _ => mul_self_nonneg _) (mem_univ i)
  change x i = 0
  rw [h] at h1
  nlinarith
lemma lrDotSub (x y z : LV n) :
    lrDot x (y-z) = lrDot x y - lrDot x z := by
  simp only [lrDot,Pi.sub_apply,mul_sub,sum_sub_distrib]
lemma lrDotComm (x y : LV n) : lrDot x y = lrDot y x := by
  simp [lrDot,mul_comm]
lemma lrDotPlus (x y z : LV n) (g : ℝ) :
    lrDot x (lrPlus y g z) = lrDot x y + g*lrDot x z := by
  simp only [lrDot,lrPlus,mul_add,sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl (fun i _ => by ring)
lemma lrAdj (X : LX n m) (b : LV m) (x : LV n) :
    lrDot (lrFit X b) x = ∑ j, b j * lrDot (X j) x := by
  simp only [lrDot,lrFit,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
lemma lrFitAdd (X : LX n m) (b d : LV m) (g : ℝ) :
    lrFit X (lrPlus b g d) = lrPlus (lrFit X b) g (lrFit X d) := by
  funext i
  simp only [lrFit,lrPlus,add_mul,sum_add_distrib,mul_sum,mul_assoc]
lemma lrExpand (y μ u : LV n) (g : ℝ) :
    lrLoss y (lrPlus μ g u) - lrLoss y μ =
     -2 * lrDot u (y - μ) * g + lrSq u * g^2 := by
  simp only [lrLoss,lrSq,lrDot,lrPlus,Pi.sub_apply,mul_sum,sum_mul,← sum_sub_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by ring)

def claim_10 : Prop :=
  ∀ (n m : ℕ) (X : LX n m) (y : LV n) (b d : LV m) (g : ℝ),
    lrDesign X → lrCentered y →
    lrLoss y (lrFit X (lrPlus b g d)) - lrLoss y (lrFit X b) =
      -2 * lrDot (lrC X y (lrFit X b)) d * g +
      lrDot d (fun j => lrDot (X j) (lrFit X d)) * g^2

theorem prove_claim_10 : claim_10 := by
  intro n m X y b d g _ _
  rw [lrFitAdd,lrExpand,lrDotComm (lrC _ _ _)]
  unfold lrSq
  rw [lrAdj,lrAdj]
  rfl

def claim_28 : Prop :=
  ∀ (n : ℕ) (X : LX n 2) (y μ : LV n) (b : LV 2), lrDesign X → lrCentered y →
  lrOLS X y univ b → lrC X y μ = lrC X (lrFit X b) μ

theorem prove_claim_28 : claim_28 := by
  intro n X y μ b _ _ hb
  funext i
  have h := hb.2 i (mem_univ i)
  unfold lrC at *
  rw [lrDotSub] at h
  rw [lrDotSub,lrDotSub,sub_eq_zero.mp h]

noncomputable def lrPE (μ z : LV n) : ℝ := 1 - lrLoss μ z / lrSq μ
def claim_47 : Prop := ∀ (n : ℕ) (μ : LV n), μ ≠ 0 → lrPE μ 0 = 0 ∧ lrPE μ μ = 1

theorem prove_claim_47 : claim_47 := by
  intro n μ h
  have hμ : lrSq μ ≠ 0 := fun he => h (lrVanish μ he)
  simp [lrPE,lrLoss,lrSq,lrDot,show ∑ i, μ i * μ i ≠ 0 from hμ]

-- T22. Source rows 1 to 6, 441 and 442 only. Columns start with row number,
-- then age, sex, BMI, BP, six serum covariates and the one-year response.
-- Source file uses at most four decimal places. The printed rows show
-- at most one. The decimal place counts are given by the column scales.
def lrCells : List (List ℕ) := [
  [10000, 590000, 20000, 321000, 1010000, 1570000, 932000, 380000, 40000, 48598, 870000, 1510000],
  [20000, 480000, 10000, 216000, 870000, 1830000, 1032000, 700000, 30000, 38918, 690000, 750000],
  [30000, 720000, 20000, 305000, 930000, 1560000, 936000, 410000, 40000, 46728, 850000, 1410000],
  [40000, 240000, 10000, 253000, 840000, 1980000, 1314000, 400000, 50000, 48903, 890000, 2060000],
  [50000, 500000, 10000, 230000, 1010000, 1920000, 1254000, 520000, 40000, 42905, 800000, 1350000],
  [60000, 230000, 10000, 226000, 890000, 1390000, 648000, 610000, 20000, 41897, 680000, 970000],
  [4410000, 360000, 10000, 300000, 950000, 2010000, 1252000, 420000, 47900, 51299, 850000, 2200000],
  [4420000, 360000, 10000, 196000, 710000, 2500000, 1332000, 970000, 30000, 45951, 920000, 570000]]
def lrPrint : List (List ℕ) := [
  [1, 59, 2, 321, 101, 157, 932, 38, 4, 49, 87, 151],
  [2, 48, 1, 216, 87, 183, 1032, 70, 3, 39, 69, 75],
  [3, 72, 2, 305, 93, 156, 936, 41, 4, 47, 85, 141],
  [4, 24, 1, 253, 84, 198, 1314, 40, 5, 49, 89, 206],
  [5, 50, 1, 230, 101, 192, 1254, 52, 4, 43, 80, 135],
  [6, 23, 1, 226, 89, 139, 648, 61, 2, 42, 68, 97],
  [441, 36, 1, 300, 95, 201, 1252, 42, 5, 51, 85, 220],
  [442, 36, 1, 196, 71, 250, 1332, 97, 3, 46, 92, 57]]
def lrScale : List ℕ := [1, 1, 1, 10, 1, 1, 10, 1, 1, 10, 1, 1]
def lrRendered (r : List ℕ) := List.zipWith (fun x s => (x*s+5000)/10000) r lrScale

def auxDisplay22 : Prop :=
  (442 : ℕ) = 6 + 434 + 2 ∧ lrScale.length = 1 + (4 + 6) + 1 ∧
  lrCells.map lrRendered = lrPrint ∧ (∀ r ∈ lrCells, r.length = 12) ∧
  (lrPrint.map List.head?) = [some 1,some 2,some 3,some 4,some 5,some 6,some 441,some 442]

theorem auxprove_Display22 : auxDisplay22 := by
  unfold auxDisplay22
  refine ⟨by decide, by decide, by decide, ?_, by decide⟩
  simp [lrCells]

noncomputable def lrMul (a : ℝ) (v : LV n) : LV n := fun i => a*v i
noncomputable def lrSigned (X : LX n m) (s : LV m) : LX n m := fun j => lrMul (s j) (X j)
noncomputable def lrDir (X : LX n m) (s z : LV m) (a : ℝ) :=
  lrFit (lrSigned X s) (lrMul a z)

-- z is the solution of the signed Gram system G z = 1, extended by zero
-- off I. The scalar a is the positive inverse square root of sum z.
structure lrAngle (X : LX n m) (I : Finset (Fin m)) (s z : LV m) (a : ℝ) : Prop where
  nonempty : I.Nonempty
  signs : ∀ j ∈ I, s j = 1 ∨ s j = -1
  off : ∀ j, j ∉ I → z j = 0
  gram : ∀ j ∈ I, lrDot (lrSigned X s j) (lrFit (lrSigned X s) z) = 1
  pos : 0 < a
  scale : a^2 * ∑ j, z j = 1

lemma lrFitMul (X : LX n m) (z : LV m) (a : ℝ) :
    lrFit X (lrMul a z) = lrMul a (lrFit X z) := by
  funext i
  simp [lrFit,lrMul,mul_sum,mul_assoc]
lemma lrMulDot (a : ℝ) (v w : LV n) : lrDot (lrMul a v) w = a*lrDot v w := by
  simp [lrMul,lrDot,mul_sum,mul_assoc]
lemma lrDotMul (a : ℝ) (v w : LV n) : lrDot v (lrMul a w) = a*lrDot v w := by
  rw [lrDotComm,lrMulDot,lrDotComm]
lemma lrMulSq (a : ℝ) (v : LV n) : lrSq (lrMul a v) = a^2*lrSq v := by
  rw [lrSq,lrMulDot,lrDotMul,lrSq]
  ring
lemma lrAngleEq {X : LX n m} {I : Finset (Fin m)} {s z : LV m} {a : ℝ}
    (h : lrAngle X I s z a) {j : Fin m} (hj : j ∈ I) :
    lrDot (lrSigned X s j) (lrDir X s z a) = a := by
  rw [lrDir,lrFitMul,lrDotMul,h.gram j hj,mul_one]
lemma lrAngleUnit {X : LX n m} {I : Finset (Fin m)} {s z : LV m} {a : ℝ}
    (h : lrAngle X I s z a) : lrSq (lrDir X s z a) = 1 := by
  have h0 : lrSq (lrFit (lrSigned X s) z) = ∑ j, z j := by
    rw [lrSq,lrAdj]
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ I
    · rw [h.gram j hj,mul_one]
    · rw [h.off j hj,zero_mul]
  rw [lrDir,lrFitMul,lrMulSq,h0,h.scale]

def claim_29 : Prop :=
  ∀ (n m : ℕ) (X : LX n m) (I : Finset (Fin m)) (s z : LV m) (a : ℝ),
  lrDesign X → lrAngle X I s z a →
  (∀ j ∈ I, lrDot (lrSigned X s j) (lrDir X s z a) = a) ∧ 0 < a ∧ lrSq (lrDir X s z a) = 1

theorem prove_claim_29 : claim_29 := by
  intro n m X I s z a _ h
  exact ⟨fun _ hj => lrAngleEq h hj,h.pos,lrAngleUnit h⟩

structure lrCurrent (X : LX n m) (y μ : LV n) (I : Finset (Fin m))
    (s z : LV m) (C a : ℝ) : Prop extends lrAngle X I s z a where
  cpos : 0 < C
  inside : ∀ j ∈ I, lrC X y μ j = s j * C
  outside : ∀ j, j ∉ I → |lrC X y μ j| < C

lemma lrActiveDot {X : LX n m} {I : Finset (Fin m)} {s z : LV m} {a : ℝ}
    (h : lrAngle X I s z a) {j : Fin m} (hj : j ∈ I) :
    lrDot (X j) (lrDir X s z a) = s j * a := by
  have he := lrAngleEq h hj
  unfold lrSigned at he
  rw [lrMulDot] at he
  rcases h.signs j hj with hs|hs <;> rw [hs] at he ⊢ <;> linarith
lemma lrLineC (X : LX n m) (y μ u : LV n) (g : ℝ) (j : Fin m) :
    lrC X y (lrPlus μ g u) j = lrC X y μ j - g*lrDot (X j) u := by
  unfold lrC
  rw [lrDotSub, lrDotPlus, lrDotSub]
  ring

-- In a LARS step the absolute-value identity holds up to the zero
-- of the active correlations. The signed formula has no such endpoint.
lemma lrActiveC {X : LX n m} {I : Finset (Fin m)} {s z : LV m} {y μ : LV n} {a C : ℝ}
    (h : lrCurrent X y μ I s z C a) {j : Fin m} (hj : j ∈ I) (g : ℝ) :
    lrC X y (lrPlus μ g (lrDir X s z a)) j = s j*(C-g*a) := by
  rw [lrLineC,h.inside j hj,lrActiveDot h.tolrAngle hj]
  ring
lemma lrAbsC {X : LX n m} {I : Finset (Fin m)} {s z : LV m} {y μ : LV n} {a C : ℝ}
    (h : lrCurrent X y μ I s z C a) {j : Fin m} (hj : j ∈ I)
    {g : ℝ} (hg : g ≤ C/a) :
    |lrC X y (lrPlus μ g (lrDir X s z a)) j| = C-g*a := by
  have he : 0 ≤ C-g*a := sub_nonneg.mpr ((le_div_iff₀ h.pos).mp hg)
  rw [lrActiveC h hj,abs_mul,abs_of_nonneg he]
  rcases h.signs j hj with hs|hs <;> simp [hs]

-- The two signed equations in (2.13) have strictly positive numerators
-- outside I. A zero denominator gives no root and no candidate.
def lrCatch (X : LX n m) (y μ u : LV n) (I : Finset (Fin m)) (C a g : ℝ) :=
  0 < g ∧ ∃ j, j ∉ I ∧
    (g*(a - lrDot (X j) u) = C - lrC X y μ j ∨
     g*(a + lrDot (X j) u) = C + lrC X y μ j)
def lrAdvance (X : LX n m) (y μ u : LV n) (I : Finset (Fin m)) (C a g : ℝ) :=
  (I = univ ∧ g = C/a) ∨
  (I ≠ univ ∧ IsLeast {t | lrCatch X y μ u I C a t} g)

inductive lrAt (X : LX n m) (y : LV n) : ℕ → LV n → Prop
| start : lrAt X y 0 0
| step {k : ℕ} {μ : LV n} {I : Finset (Fin m)} {s z : LV m} {C a g : ℝ}
    (prev : lrAt X y k μ) (now : lrCurrent X y μ I s z C a)
    (next : lrAdvance X y μ (lrDir X s z a) I C a g) :
    lrAt X y (k+1) (lrPlus μ g (lrDir X s z a))

noncomputable def lrR2 (y μ : LV n) := 1 - lrLoss y μ / lrSq y
def claim_52 : Prop :=
  ∀ (n m k : ℕ) (X : LX n m) (y μ : LV n) (I : Finset (Fin m)) (s z b : LV m)
    (C a g : ℝ), lrDesign X → lrCentered y → y ≠ 0 → k < m → lrAt X y k μ →
    lrCurrent X y μ I s z C a → lrAdvance X y μ (lrDir X s z a) I C a g →
    lrOLS X y I b →
    let ρ := g / (C/a)
    let μ' := lrPlus μ g (lrDir X s z a)
    lrR2 y μ' ≤ lrR2 y (lrFit X b) ∧
    lrR2 y (lrFit X b) - lrR2 y μ' =
      (1-ρ^2)/(ρ*(2-ρ)) * (lrR2 y μ' - lrR2 y μ)

noncomputable def lrX : LX 4 2 :=
  ![![(1:ℝ)/2,1/2,-1/2,-1/2], ![(1:ℝ)/2,-1/2,1/2,-1/2]]
noncomputable def lrY : LV 4 := ![(3:ℝ)/2,1/2,-1/2,-3/2]
noncomputable def lrZ : LV 2 := ![1,0]
noncomputable def lrE : LV 2 := ![2,0]
noncomputable def lrS : LV 2 := ![1,1]

lemma lrXDesign : lrDesign lrX := by
  constructor
  · intro j
    fin_cases j <;> norm_num [lrX,lrSq,lrDot,lrCentered,Fin.sum_univ_succ]
  · intro b hb
    have ha := congrFun hb 0
    have hc := congrFun hb 1
    norm_num [lrFit,lrX,Fin.sum_univ_succ] at ha hc
    funext i
    fin_cases i <;> norm_num <;> linarith
lemma lrYcenter : lrCentered lrY := by
  norm_num [lrCentered,lrY,Fin.sum_univ_succ]
lemma lrYne : lrY ≠ 0 := by
  intro h
  have := congrFun h 0
  norm_num [lrY] at this
lemma lrXCurrent : lrCurrent lrX lrY 0 {0} lrS lrZ 2 1 := by
  refine ⟨⟨singleton_nonempty _,?_,?_,?_,by norm_num,?_⟩,by norm_num,?_,?_⟩
  · simp [lrS]
  · intro j
    fin_cases j <;> norm_num [lrZ]
  · simp only [mem_singleton,forall_eq]
    norm_num [lrSigned,lrX,lrS,lrMul,lrDot,lrFit,lrZ,Fin.sum_univ_succ]
  · norm_num [lrZ,Fin.sum_univ_succ]
  · simp only [mem_singleton,forall_eq]
    norm_num [lrC,lrDot,lrX,lrY,lrS,Fin.sum_univ_succ]
  · intro j
    fin_cases j <;> norm_num [lrC,lrDot,lrX,lrY,lrS,Fin.sum_univ_succ]
lemma lrXDir : lrDir lrX lrS lrZ 1 = lrX 0 := by
  funext i
  fin_cases i <;> norm_num [lrDir,lrSigned,lrX,lrS,lrZ,lrMul,lrFit,Fin.sum_univ_succ]
lemma lrXStep : lrAdvance lrX lrY 0 (lrDir lrX lrS lrZ 1) {0} 2 1 1 := by
  rw [lrXDir]
  right
  constructor
  · intro h
    have : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := h.symm ▸ mem_univ _
    simp at this
  · constructor
    · refine ⟨by norm_num,1,by decide,Or.inl ?_⟩
      norm_num [lrC,lrDot,lrX,lrY,Fin.sum_univ_succ]
    · intro t ht
      obtain ⟨_,j,hj,he⟩ := ht
      fin_cases j
      · simp at hj
      · norm_num [lrC,lrDot,lrX,lrY,Fin.sum_univ_succ] at he
        rcases he with h|h <;> linarith
lemma lrXOLS : lrOLS lrX lrY {0} lrE := by
  constructor
  · intro j
    fin_cases j <;> norm_num [lrE]
  · simp only [mem_singleton,forall_eq]
    norm_num [lrC,lrDot,lrX,lrY,lrFit,lrE,Fin.sum_univ_succ]

theorem refute_claim_52 : ¬ claim_52 := by
  intro h
  have h0 := (h 4 2 0 lrX lrY 0 {0} lrS lrZ lrE 2 1 1 lrXDesign lrYcenter
    lrYne (by decide) lrAt.start lrXCurrent lrXStep lrXOLS).2
  rw [lrXDir] at h0
  norm_num [lrPlus,lrR2,lrLoss,lrSq,lrDot,lrX,lrY,lrFit,lrE,Fin.sum_univ_succ] at h0

lemma lrStepPos {X : LX n m} {I : Finset (Fin m)} {s z : LV m}
    {y μ : LV n} {a C g : ℝ} (h : lrCurrent X y μ I s z C a)
    (hs : lrAdvance X y μ (lrDir X s z a) I C a g) : 0 < g := by
  rcases hs with ⟨_,rfl⟩|⟨_,hmin⟩
  · exact div_pos h.cpos h.pos
  · exact hmin.1.1

lemma lrFirstRoot {c d C a g : ℝ} (hc : c < C) (hg : 0 ≤ g)
    (h : C-g*a ≤ c-g*d) :
    ∃ t, 0 < t ∧ t ≤ g ∧ t*(a-d) = C-c := by
  have hn := sub_pos.mpr hc
  have hu : C-c ≤ g*(a-d) := by linarith
  have ha : 0 < a-d := by
    by_contra! he
    linarith [mul_nonpos_of_nonneg_of_nonpos hg he]
  exact ⟨(C-c)/(a-d),div_pos hn ha,(div_le_iff₀ ha).mpr hu,div_mul_cancel₀ _ ha.ne'⟩

lemma lrBefore {X : LX n m} {I : Finset (Fin m)} {s z : LV m}
    {y μ : LV n} {a C g : ℝ} (h : lrCurrent X y μ I s z C a)
    (hs : lrAdvance X y μ (lrDir X s z a) I C a g) {t : ℝ} (ht : 0 ≤ t)
    (htg : t < g) {j : Fin m} (hj : j ∉ I) :
    |lrC X y (lrPlus μ t (lrDir X s z a)) j| < C-t*a := by
  have hmin : IsLeast {r | lrCatch X y μ (lrDir X s z a) I C a r} g := by
    rcases hs with ⟨rfl,_⟩|⟨_,hm⟩
    · exact (hj (mem_univ j)).elim
    · exact hm
  have hc := abs_lt.mp (h.outside j hj)
  rw [lrLineC]
  apply abs_lt.mpr
  constructor
  · by_contra! he
    obtain ⟨r,hr,hb,heq⟩ := lrFirstRoot (c:=-lrC X y μ j) (a:=a)
      (d:=-lrDot (X j) (lrDir X s z a)) (C:=C) (by linarith [hc.1]) ht (by linarith)
    exact (not_lt_of_ge (show g ≤ r from hmin.2 ⟨hr,j,hj,.inr (by simpa only [sub_neg_eq_add] using heq)⟩)) (hb.trans_lt htg)
  · by_contra! he
    obtain ⟨r,hr,hb,heq⟩ := lrFirstRoot hc.2 ht he
    exact (not_lt_of_ge (show g ≤ r from hmin.2 ⟨hr,j,hj,.inl heq⟩)) (hb.trans_lt htg)

lemma lrStepBound {X : LX n m} {I : Finset (Fin m)} {s z : LV m}
    {y μ : LV n} {a C g : ℝ} (h : lrCurrent X y μ I s z C a)
    (hs : lrAdvance X y μ (lrDir X s z a) I C a g) : g ≤ C/a := by
  by_contra! hg
  rcases hs with ⟨_,rfl⟩|hmin
  · exact (lt_irrefl _ hg)
  obtain ⟨j,hj,_⟩ := hmin.2.1.2
  have he := lrBefore h (.inr hmin) (div_pos h.cpos h.pos).le hg hj
  rw [div_mul_cancel₀ _ h.pos.ne',sub_self] at he
  exact not_lt_of_ge (abs_nonneg _) he

lemma lrDuring {X : LX n m} {I : Finset (Fin m)} {s z : LV m}
    {y μ : LV n} {a C g : ℝ} (h : lrCurrent X y μ I s z C a)
    (hs : lrAdvance X y μ (lrDir X s z a) I C a g) {t : ℝ} (ht : t ≤ g) :
    (∀ j, lrC X y (lrPlus μ t (lrDir X s z a)) j =
      lrC X y μ j - t*lrDot (X j) (lrDir X s z a)) ∧
    (∀ j ∈ I, |lrC X y (lrPlus μ t (lrDir X s z a)) j| = C-t*a) :=
  ⟨lrLineC X y μ _ t, fun _ hj => lrAbsC h hj (ht.trans (lrStepBound h hs))⟩

lemma lrAtEnd {X : LX n m} {I : Finset (Fin m)} {s z : LV m}
    {y μ : LV n} {a C g : ℝ} (h : lrCurrent X y μ I s z C a)
    (hs : lrAdvance X y μ (lrDir X s z a) I C a g) (j : Fin m) :
    |lrC X y (lrPlus μ g (lrDir X s z a)) j| ≤ C-g*a := by
  by_cases hj : j ∈ I
  · exact ((lrDuring h hs le_rfl).2 _ hj).le
  have hm : IsLeast {r | lrCatch X y μ (lrDir X s z a) I C a r} g := by
    rcases hs with ⟨rfl,_⟩|⟨_,hm⟩
    · exact (hj (mem_univ j)).elim
    · exact hm
  have aux (e d : ℝ) (he : e < C)
      (hit : ∀ t, t*(a-d) = C-e → 0 < t → lrCatch X y μ (lrDir X s z a) I C a t) :
      e - g*d ≤ C-g*a := by
    by_contra! hlt
    have hpos := lrStepPos h hs
    have hr : 0 < C-e := sub_pos.mpr he
    have hmul : C-e < g*(a-d) := by linarith
    have hp : 0 < a-d := by
      by_contra! hu
      linarith [mul_nonpos_of_nonneg_of_nonpos hpos.le hu]
    exact not_lt_of_ge (show g ≤ (C-e)/(a-d) from
      hm.2 (hit _ (div_mul_cancel₀ _ hp.ne') (div_pos hr hp))) ((div_lt_iff₀ hp).mpr hmul)
  rw [lrLineC]
  apply abs_le.mpr
  have hc := abs_lt.mp (h.outside j hj)
  constructor
  · have hv := aux (-lrC X y μ j) (-lrDot (X j) (lrDir X s z a)) (by linarith [hc.1])
      (fun t he ht => ⟨ht,j,hj,.inr (by simpa only [sub_neg_eq_add] using he)⟩)
    linarith
  · exact aux _ _ hc.2 (fun t he ht => ⟨ht,j,hj,.inl he⟩)

def claim_33 : Prop :=
  ∀ (n m k : ℕ) (X : LX n m) (y μ : LV n) (I J : Finset (Fin m))
    (s z s' z' : LV m) (C a g C' a' : ℝ),
    lrDesign X → lrCentered y → k < m → lrAt X y k μ →
    lrCurrent X y μ I s z C a → lrAdvance X y μ (lrDir X s z a) I C a g →
    let ν := lrPlus μ g (lrDir X s z a)
    lrCurrent X y ν J s' z' C' a' →
    C' = C-g*a ∧ C' < C ∧ I ⊆ J ∧ (∃ j ∈ J, j ∉ I) ∧
    (∀ j ∈ J, |lrC X y ν j| = C') ∧ ∀ j ∈ I, s' j = s j

lemma lrMaxInside {X : LX n m} {I : Finset (Fin m)} {s z : LV m}
    {y μ : LV n} {a C : ℝ} (h : lrCurrent X y μ I s z C a) {j : Fin m} (hj : j ∈ I) :
    |lrC X y μ j| = C := by
  rw [h.inside j hj,abs_mul,abs_of_pos h.cpos]
  rcases h.signs j hj with he|he <;> simp [he]

lemma lrNext {X : LX n m} {I J : Finset (Fin m)} {s z s' z' : LV m}
    {y μ : LV n} {a C g a' C' : ℝ} (h : lrCurrent X y μ I s z C a)
    (hs : lrAdvance X y μ (lrDir X s z a) I C a g)
    (hn : lrCurrent X y (lrPlus μ g (lrDir X s z a)) J s' z' C' a') :
    C' = C-g*a ∧ C' < C ∧ I ⊆ J ∧ (∃ j ∈ J, j ∉ I) ∧ ∀ j ∈ I, s' j = s j := by
  have hc : C' = C-g*a := by
    apply le_antisymm
    · obtain ⟨j,hj⟩ := hn.nonempty
      exact (lrMaxInside hn hj).symm.trans_le (lrAtEnd h hs j)
    · obtain ⟨i,hi⟩ := h.nonempty
      rw [← (lrDuring h hs le_rfl).2 i hi]
      by_cases hj : i ∈ J
      · exact (lrMaxInside hn hj).le
      · exact (hn.outside i hj).le
  have hs' : I ⊆ J := by
    intro i hi
    by_contra hi'
    have hlt := hn.outside i hi'
    rw [(lrDuring h hs le_rfl).2 i hi,hc] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hc,by linarith [mul_pos (lrStepPos h hs) h.pos],hs',?_,?_⟩
  · rcases hs with ⟨_,rfl⟩|⟨_,hm⟩
    · rw [div_mul_cancel₀ _ h.pos.ne', sub_self] at hc
      exact (hn.cpos.ne' hc).elim
    obtain ⟨j,hj,he⟩ := hm.1.2
    refine ⟨j,?_,hj⟩
    by_contra hh
    have hlt := abs_lt.mp (hn.outside j hh)
    rw [lrLineC,hc] at hlt
    rcases he with h1|h1 <;> linarith [hlt.1,hlt.2]
  · intro j hj
    apply mul_right_cancel₀ hn.cpos.ne'
    rw [← hn.inside j (hs' hj),lrActiveC h hj,hc]

theorem prove_claim_33 : claim_33 := by
  intro n m k X y μ I J s z s' z' C a g C' a' _ _ _ _ h hs ν hn
  obtain ⟨he,hl,hi,hj,hk⟩ := lrNext h hs hn
  exact ⟨he,hl,hi,hj,fun _ hq => lrMaxInside hn hq,hk⟩

def lrOn (X : LX n m) (I : Finset (Fin m)) (μ : LV n) :=
  ∃ b, (∀ j, j ∉ I → b j = 0) ∧ lrFit X b = μ

lemma lrOfDir {X : LX n m} {I : Finset (Fin m)} {s z : LV m} {a : ℝ}
    (h : lrAngle X I s z a) : lrOn X I (lrDir X s z a) := by
  refine ⟨fun j => a*z j*s j,?_,?_⟩
  · intro j hj
    simp [h.off j hj]
  · funext i
    simp only [lrFit,lrDir,lrSigned,lrMul,mul_assoc]
lemma lrCombine {X : LX n m} {I : Finset (Fin m)} {v w : LV n}
    (hv : lrOn X I v) (hw : lrOn X I w) (a : ℝ) : lrOn X I (lrPlus v a w) := by
  obtain ⟨b,hb,rfl⟩ := hv
  obtain ⟨d,hd,rfl⟩ := hw
  refine ⟨lrPlus b a d,?_,lrFitAdd X b d a⟩
  intro j hj
  simp [lrPlus,hb j hj,hd j hj]
lemma lrPrevOn {X : LX n m} {y μ : LV n} {k : ℕ} (hk : lrAt X y k μ)
    {I : Finset (Fin m)} {s z : LV m} {C a : ℝ} (h : lrCurrent X y μ I s z C a) :
    lrOn X I μ := by
  induction hk generalizing I s z C a with
  | start =>
    refine ⟨0,fun _ _ => rfl,?_⟩
    funext i
    simp [lrFit]
  | @step k μ J t w D b g _ hp hs ih =>
    have hsub := (lrNext hp hs h).2.2.1
    obtain ⟨c,hc,he⟩ := lrCombine (ih hp) (lrOfDir hp.tolrAngle) g
    exact ⟨c,fun j hj => hc j (fun hj' => hj (hsub hj')),he⟩

lemma lrDotPerp {X : LX n m} {I : Finset (Fin m)} {v w : LV n}
    (hv : lrOn X I v) (hw : ∀ j ∈ I, lrDot (X j) w = 0) : lrDot v w = 0 := by
  obtain ⟨c,hc,rfl⟩ := hv
  rw [lrAdj]
  apply sum_eq_zero
  intro j _
  by_cases hj : j ∈ I
  · rw [hw j hj,mul_zero]
  · rw [hc j hj,zero_mul]

lemma lrProjectEq {X : LX n m} {I : Finset (Fin m)} {s z b : LV m}
    {y μ : LV n} {a C : ℝ} (h : lrCurrent X y μ I s z C a)
    (hi : lrOn X I μ) (ho : lrOLS X y I b) :
    lrFit X b = lrPlus μ (C/a) (lrDir X s z a) := by
  let ν := lrPlus μ (C/a) (lrDir X s z a)
  have hzero (j) (hj : j ∈ I) : lrDot (X j) (lrFit X b - ν) = 0 := by
    have hv : lrC X y ν j = 0 := by
      unfold ν
      rw [lrActiveC h hj,div_mul_cancel₀ _ h.pos.ne',sub_self,mul_zero]
    have hb := ho.2 j hj
    unfold lrC at hv hb
    rw [lrDotSub] at hv hb ⊢
    linarith
  have h1 := lrDotPerp (show lrOn X I (lrFit X b) from ⟨b,ho.1,rfl⟩) hzero
  have h2 := lrDotPerp (show lrOn X I ν from lrCombine hi (lrOfDir h.tolrAngle) (C/a)) hzero
  apply sub_eq_zero.mp
  apply lrVanish
  change lrDot (lrFit X b - ν) (lrFit X b - ν) = 0
  rw [lrDotComm,lrDotSub,lrDotComm _ (lrFit X b),lrDotComm _ ν,h1,h2,sub_zero]

def claim_34 : Prop :=
  ∀ (n m k : ℕ) (X : LX n m) (y μ : LV n) (I : Finset (Fin m)) (s z b : LV m)
    (C a : ℝ), lrDesign X → lrCentered y → k < m → lrAt X y k μ →
    lrCurrent X y μ I s z C a → lrOLS X y I b →
    (∀ j ∈ I, lrDot (lrSigned X s j) (y-μ) = C) ∧
    (∀ j ∈ I, lrDot (lrSigned X s j) (lrFit (lrSigned X s) (lrMul C z)) =
       lrDot (lrSigned X s j) (y-μ)) ∧
    lrFit X b = μ + lrFit (lrSigned X s) (lrMul C z) ∧
    lrFit X b = lrPlus μ (C/a) (lrDir X s z a) ∧ Real.sqrt (lrSq (lrFit X b - μ)) = C/a

theorem prove_claim_34 : claim_34 := by
  intro n m k X y μ I s z b C a _ _ _ hk h ho
  have hp := lrProjectEq h (lrPrevOn hk h) ho
  have hc (j) (hj : j ∈ I) : lrDot (lrSigned X s j) (y-μ) = C := by
    have hu := h.inside j hj
    unfold lrC at hu
    rw [lrSigned,lrMulDot,hu]
    rcases h.signs j hj with he|he <;> simp [he]
  refine ⟨hc,?_,?_,hp,?_⟩
  · intro j hj
    rw [lrFitMul,lrDotMul,h.gram j hj,mul_one,hc j hj]
  · rw [hp,lrDir,lrFitMul,lrFitMul]
    funext i
    simp only [lrPlus,lrMul,Pi.add_apply]
    have ha := h.pos
    field_simp
  · rw [hp, show lrPlus μ (C/a) (lrDir X s z a) - μ =
        lrMul (C/a) (lrDir X s z a) by funext i;simp [lrPlus,lrMul],lrMulSq,
        lrAngleUnit h.tolrAngle,mul_one,Real.sqrt_sq (div_pos h.cpos h.pos).le]

lemma lrPerpAfter {X : LX n m} {I : Finset (Fin m)} {s z : LV m}
    {y μ : LV n} {a C : ℝ} (h : lrCurrent X y μ I s z C a) :
    ∀ j ∈ I, lrDot (X j) (y - lrPlus μ (C/a) (lrDir X s z a)) = 0 := by
  intro j hj
  change lrC X y _ _ = 0
  rw [lrActiveC h hj,div_mul_cancel₀ _ h.pos.ne',sub_self,mul_zero]

lemma lrResidual {X : LX n m} {I : Finset (Fin m)} {s z : LV m}
    {y μ v : LV n} {a C : ℝ} (h : lrCurrent X y μ I s z C a)
    (hv : lrOn X I v) :
    lrDot v (y-μ) = (C/a)*lrDot v (lrDir X s z a) := by
  have he := lrDotPerp hv (lrPerpAfter h)
  rw [lrDotSub,lrDotPlus] at he
  rw [lrDotSub]
  linarith

lemma lrR2gain {X : LX n m} {I : Finset (Fin m)} {s z : LV m}
    {y μ : LV n} {a C : ℝ} (h : lrCurrent X y μ I s z C a) (g : ℝ) :
    lrR2 y (lrPlus μ g (lrDir X s z a)) - lrR2 y μ =
      (2*(C/a)*g-g^2)/lrSq y := by
  have h1 := lrExpand y μ (lrDir X s z a) g
  have h2 := lrResidual h (lrOfDir h.tolrAngle)
  rw [show lrDot (lrDir X s z a) (lrDir X s z a) = 1 from lrAngleUnit h.tolrAngle,mul_one] at h2
  rw [h2,lrAngleUnit h.tolrAngle] at h1
  unfold lrR2
  rw [sub_sub_sub_cancel_left, ← sub_div]
  congr 1
  linarith

-- Separate corrected formula. This is not used to close claim_52.
lemma lrCorrection {X : LX n m} {I : Finset (Fin m)} {s z b : LV m}
    {y μ : LV n} {a C g : ℝ} (h : lrCurrent X y μ I s z C a)
    (hi : lrOn X I μ) (ho : lrOLS X y I b)
    (hs : lrAdvance X y μ (lrDir X s z a) I C a g) :
    let ρ := g/(C/a)
    let ν := lrPlus μ g (lrDir X s z a)
    lrR2 y (lrFit X b) - lrR2 y ν =
      (1-ρ)^2 / (ρ*(2-ρ)) * (lrR2 y ν - lrR2 y μ) := by
  dsimp only
  rw [lrProjectEq h hi ho,← sub_sub_sub_cancel_right _ _ (lrR2 y μ),
    lrR2gain h,lrR2gain h]
  have hp := lrStepPos h hs
  have hq := div_pos h.cpos h.pos
  have hl := lrStepBound h hs
  have hf : 2 - g/(C/a) ≠ 0 := by
    have : g/(C/a) ≤ 1 := (div_le_one hq).mpr hl
    linarith
  have hnn : g/(C/a)*(2-g/(C/a)) ≠ 0 := mul_ne_zero (div_pos hp hq).ne' hf
  rw [div_mul_eq_mul_div,eq_div_iff hnn]
  generalize C/a = p at hq ⊢
  by_cases hy : lrSq y = 0
  · simp [hy]
  field_simp
  <;> ring

-- Section 3.2, Figure 2 and (3.7).
def claim_40 : Prop :=
  ∀ (n : ℕ) (X : LX n 2) (y μ : LV n),
    lrDesign X → lrCentered y → lrAt X y 1 μ →
    0 < lrC X y μ 0 → lrC X y μ 0 = lrC X y μ 1 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      let ν := lrPlus μ ε (X 0)
      lrC X y ν 0 < lrC X y ν 1 ∧
      (∀ i, (∀ j, |lrC X y ν j| ≤ |lrC X y ν i|) → i = 1)

lemma lrLess {X : LX n m} (hx : lrDesign X) {i j : Fin m} (hij : i ≠ j) :
    lrDot (X i) (X j) < 1 := by
  have hi := (hx.1 i).2
  have hj := (hx.1 j).2
  have hpos : 0 < lrSq (X i-X j) := by
    apply lt_of_le_of_ne (lrNonneg _)
    intro he
    have heq := lrVanish (X i-X j) he.symm
    let b : LV m := fun k => (if k = i then (1:ℝ) else 0) - (if k = j then (1:ℝ) else 0)
    have hb : lrFit X b = 0 := by
      rw [← heq]
      funext p
      simp [lrFit,b,sub_mul,sum_sub_distrib]
    have := congrFun (hx.2 b hb) i
    simp [b,hij] at this
  unfold lrSq at hpos hi hj
  rw [lrDotSub,lrDotComm _ (X i),lrDotComm _ (X j),lrDotSub,lrDotSub,lrDotComm (X j) (X i)] at hpos
  linarith

theorem prove_claim_40 : claim_40 := by
  intro n X y μ hx _ _ hcpos hc
  refine ⟨lrC X y μ 0, hcpos, ?_⟩
  intro ε hε ν
  have hu : lrDot (X 0) (X 0) = 1 := (hx.1 0).2
  have hl : lrC X y ν 0 < lrC X y ν 1 := by
    unfold ν
    rw [lrLineC, lrLineC, hc, hu]
    exact sub_lt_sub_left
      (mul_lt_mul_of_pos_left (lrLess hx (by decide : (1 : Fin 2) ≠ 0)) hε.1) _
  have hp : 0 < lrC X y ν 0 := by
    unfold ν
    rw [lrLineC, hu, mul_one]
    exact sub_pos.mpr hε.2
  have ha : |lrC X y ν 0| < |lrC X y ν 1| := by
    rwa [abs_of_pos hp, abs_of_pos (hp.trans hl)]
  refine ⟨hl, ?_⟩
  intro i hi
  fin_cases i
  · exact (not_le_of_gt ha (hi 1)).elim
  · rfl


-- Figure 4 and (2.22). Active OLS can already be the full OLS
-- even if there are still inactive columns.
def claim_35 : Prop :=
  ∀ (n m k : ℕ) (X : LX n m) (y μ : LV n) (I : Finset (Fin m)) (s z b : LV m)
    (C a g : ℝ), lrDesign X → lrCentered y → k < m → lrAt X y k μ →
    lrCurrent X y μ I s z C a →
    lrAdvance X y μ (lrDir X s z a) I C a g → lrOLS X y I b →
    let ν := lrPlus μ g (lrDir X s z a)
    ν - μ = lrMul (g/(C/a)) (lrFit X b - μ) ∧
    (I ≠ univ → g < C/a ∧ lrSq (ν-μ) < lrSq (lrFit X b-μ)) ∧
    (I = univ → g = C/a ∧ ν = lrFit X b ∧ lrOLS X y univ b ∧
      ∀ w, lrFit X w = ν → w = b)

lemma lrXSingle : lrCurrent lrX (lrX 0) 0 {0} lrS lrZ 1 1 := by
  refine ⟨lrXCurrent.tolrAngle,by norm_num,?_,?_⟩
  · simp only [mem_singleton,forall_eq]
    norm_num [lrC,lrDot,lrX,lrS,Fin.sum_univ_succ]
  · intro j
    fin_cases j <;> norm_num [lrC,lrDot,lrX,lrS,Fin.sum_univ_succ]
lemma lrXSingleStep : lrAdvance lrX (lrX 0) 0 (lrDir lrX lrS lrZ 1) {0} 1 1 1 := by
  rw [lrXDir]
  right
  constructor
  · intro h
    have : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := h.symm ▸ mem_univ _
    simp at this
  · constructor
    · refine ⟨by norm_num,1,by decide,Or.inl ?_⟩
      norm_num [lrC,lrDot,lrX,Fin.sum_univ_succ]
    · intro t ht
      obtain ⟨_,j,hj,he⟩ := ht
      fin_cases j
      · simp at hj
      · norm_num [lrC,lrDot,lrX,Fin.sum_univ_succ] at he
        linarith
lemma lrXSingleOLS : lrOLS lrX (lrX 0) {0} lrZ := by
  constructor
  · intro j
    fin_cases j <;> norm_num [lrZ]
  · simp only [mem_singleton,forall_eq]
    norm_num [lrC,lrDot,lrX,lrFit,lrZ,Fin.sum_univ_succ]
theorem refute_claim_35 : ¬ claim_35 := by
  intro h
  have h0 := ((h 4 2 0 lrX (lrX 0) 0 {0} lrS lrZ lrZ 1 1 1 lrXDesign
    (lrXDesign.1 0).1 (by decide) lrAt.start lrXSingle
    lrXSingleStep lrXSingleOLS).2.1 (by decide)).1
  norm_num at h0

lemma lrStrictUnless {X : LX n m} {I : Finset (Fin m)} {s z : LV m}
    {y μ : LV n} {a C g : ℝ} (h : lrCurrent X y μ I s z C a)
    (hs : lrAdvance X y μ (lrDir X s z a) I C a g)
    (hmore : ∃ j, lrC X y (lrPlus μ g (lrDir X s z a)) j ≠ 0) :
    g < C/a := by
  obtain ⟨j,hj⟩ := hmore
  have hv := (abs_pos.mpr hj).trans_le (lrAtEnd h hs j)
  rw [lt_div_iff₀ h.pos]
  linarith

def claim_36 : Prop :=
  ∀ (n m : ℕ) (X : LX n m) (y : LV n) (I : Finset (Fin m)) (s z b : LV m)
    (C a t : ℝ), lrDesign X → lrCentered y →
    lrCurrent X y (lrFit X b) I s z C a → lrLasso X y t b →
    let d : LV m := fun j => s j*(a*z j)
    let E : Set ℝ := {g | 0 < g ∧ ∃ j ∈ I, d j ≠ 0 ∧ g = -(b j)/d j}
    (∀ j, j ∉ I → d j = 0) ∧
    (∀ g, lrPlus (lrFit X b) g (lrDir X s z a) = lrFit X (lrPlus b g d)) ∧
    (∀ j ∈ I, d j ≠ 0 → ∀ g, lrPlus b g d j = 0 ↔ g = -(b j)/d j) ∧
    ((E = ∅ ∧ ∀ g, 0 < g → ∀ j ∈ I, d j ≠ 0 → lrPlus b g d j ≠ 0) ∨
     ∃ u, IsLeast E u ∧ ∀ g, 0 < g → g < u → ∀ j ∈ I, d j ≠ 0 → lrPlus b g d j ≠ 0)

theorem prove_claim_36 : claim_36 := by
  intro n m X y I s z b C a t _ _ h _ d E
  have hz (j : Fin m) (hj : d j ≠ 0) (g : ℝ) :
      lrPlus b g d j = 0 ↔ g = -(b j)/d j := by
    rw [lrPlus,eq_div_iff hj]
    constructor <;> intro he <;> linarith
  refine ⟨?_,?_,fun j _ hd => hz j hd,?_⟩
  · intro j hj
    simp [d,h.off j hj]
  · intro g
    rw [lrFitAdd]
    have he : lrDir X s z a = lrFit X d := by
      funext i
      simp only [lrDir,lrFit,lrMul,lrSigned,d]
      exact sum_congr rfl (fun j _ => by ring)
    rw [he]
  · have hf : E.Finite := by
      apply (Set.finite_range (fun j => -(b j)/d j)).subset
      rintro g ⟨_,j,_,_,he⟩
      exact ⟨j,he.symm⟩
    by_cases hn : E.Nonempty
    · have hne : hf.toFinset.Nonempty := by
        obtain ⟨u,hu⟩ := hn
        exact ⟨u,hf.mem_toFinset.mpr hu⟩
      let u := hf.toFinset.min' hne
      have hu : IsLeast E u := ⟨hf.mem_toFinset.mp (min'_mem _ _),
        fun v hv => min'_le _ _ (hf.mem_toFinset.mpr hv)⟩
      refine .inr ⟨u,hu,?_⟩
      intro g hg hlt j hj hd he
      exact (not_le_of_gt hlt) (hu.2 ⟨hg,j,hj,hd,(hz j hd g).mp he⟩)
    · refine .inl ⟨Set.not_nonempty_iff_eq_empty.mp hn,?_⟩
      intro g hg j hj hd he
      exact hn ⟨g,hg,j,hj,hd,(hz j hd g).mp he⟩

lemma lrTnonneg (b : LV m) : 0 ≤ lrT b := by
  unfold lrT
  exact sum_nonneg fun i _ => abs_nonneg _
lemma lrFeas {b z : LV m} {t ε : ℝ} (hb : lrT b ≤ t) (hz : lrT z ≤ t)
    (hε : 0 ≤ ε) (hu : ε ≤ 1) : lrT (lrPlus b ε (z-b)) ≤ t := by
  have aux (j : Fin m) : |lrPlus b ε (z-b) j| ≤ (1-ε)*|b j| + ε*|z j| := by
    rw [show lrPlus b ε (z-b) j = (1-ε)*b j + ε*z j by simp [lrPlus];ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu),abs_of_nonneg hε]
  apply (sum_le_sum (s:=univ) (fun i _ => aux i)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left hz hε)).trans (by linarith)

lemma lrDual {X : LX n m} {y : LV n} {t : ℝ} {b : LV m}
    (h : lrLasso X y t b) {z : LV m} (hz : lrT z ≤ t) :
    lrDot (lrC X y (lrFit X b)) z ≤ lrDot (lrC X y (lrFit X b)) b := by
  by_contra! hv
  let p := lrDot (lrC X y (lrFit X b)) (z-b)
  let q := lrSq (lrFit X (z-b))
  have hp : 0 < p := by unfold p;rw [lrDotSub]; exact sub_pos.mpr hv
  have hq : 0 ≤ q := lrNonneg _
  let ε := min 1 (p/(q+1))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hp (by linarith))
  have hl : ε*(q+1) ≤ p := (le_div_iff₀ (by linarith : 0<q+1)).mp (min_le_right _ _)
  have hfe := h.2 _ (lrFeas h.1 hz hε.le (min_le_left _ _))
  rw [lrFitAdd] at hfe
  have he := lrExpand y (lrFit X b) (lrFit X (z-b)) ε
  have hadj : lrDot (lrFit X (z-b)) (y-lrFit X b) = p := by
    unfold p
    rw [lrAdj,lrDotComm]
    rfl
  rw [hadj] at he
  have hneg : -2*p*ε+q*ε^2 < 0 := by
    have h1 : -2*p+q*ε < 0 := by linarith
    nlinarith [mul_neg_of_neg_of_pos h1 hε]
  exact hneg.not_ge (he ▸ sub_nonneg.mpr hfe)

def lrMax (c : LV m) (C : ℝ) := (∀ j, |c j| ≤ C) ∧ ∃ j, |c j| = C
noncomputable def lrSign (x : ℝ) : ℝ := if x > 0 then 1 else if x < 0 then -1 else 0

lemma lrExtremal {X : LX n m} {y : LV n} {t C : ℝ} {b : LV m}
    (h : lrLasso X y t b) (hm : lrMax (lrC X y (lrFit X b)) C) :
    C*t ≤ lrDot (lrC X y (lrFit X b)) b := by
  obtain ⟨j,hj⟩ := hm.2
  have ht := (lrTnonneg b).trans h.1
  let r := lrC X y (lrFit X b) j
  let z : LV m := fun i => if i = j then (if 0 ≤ r then t else -t) else 0
  have hz : lrT z ≤ t := by
    unfold lrT
    rw [sum_eq_single_of_mem j (mem_univ j)]
    · by_cases hh : 0 ≤ r <;> simp [z,hh,abs_of_nonneg ht]
    · intro i _ hne
      simp [z,hne]
  apply le_trans _ (lrDual h hz)
  rw [← hj]
  change |r| * t ≤ _
  by_cases hh : 0 ≤ r
  · rw [abs_of_nonneg hh];simp [lrDot,z,hh];rfl
  · rw [abs_of_neg (not_le.mp hh)]
    simp [lrDot,z,hh];rfl

lemma lrKKT {X : LX n m} {y : LV n} {t C : ℝ} {b : LV m}
    (h : lrLasso X y t b) (hm : lrMax (lrC X y (lrFit X b)) C) (j : Fin m) :
    lrC X y (lrFit X b) j*b j = C*|b j| := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hm.1 j)
  have hi (i : Fin m) : 0 ≤ C*|b i| - lrC X y (lrFit X b) i*b i := by
    apply sub_nonneg.mpr
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hm.1 i) (abs_nonneg _)
  have ht := single_le_sum (s:=univ)
     (f:=fun i => C*|b i| - lrC X y (lrFit X b) i*b i)
     (fun i _ => hi i) (mem_univ j)
  rw [sum_sub_distrib,← mul_sum] at ht
  have h1 := (mul_le_mul_of_nonneg_left h.1 hc).trans (lrExtremal h hm)
  exact le_antisymm (sub_nonneg.mp (hi j)) (sub_nonpos.mp (ht.trans (sub_nonpos.mpr h1)))

def lrInterior12 : Prop :=
  ∀ (n m : ℕ) (X : LX n m) (y : LV n) (b : LV m) (t C : ℝ),
    lrDesign X → lrCentered y → lrLasso X y t b → lrMax (lrC X y (lrFit X b)) C →
    (∀ j, b j ≠ 0 → lrC X y (lrFit X b) j = C * lrSign (b j)) ∧
    (0 < C → ∀ j, b j ≠ 0 → lrSign (b j) = lrSign (lrC X y (lrFit X b) j))

theorem prove_lrInterior12 : lrInterior12 := by
  intro n m X y b t C _ _ h hm
  have he (j : Fin m) (hj : b j ≠ 0) : lrC X y (lrFit X b) j = C * lrSign (b j) := by
    apply mul_right_cancel₀ hj
    rw [lrKKT h hm,mul_assoc]
    rcases lt_or_gt_of_ne hj with hl|hl
    · simp [lrSign,hl,not_lt.mpr hl.le,abs_of_neg hl]
    · simp [lrSign,hl,abs_of_pos hl]
  refine ⟨he,?_⟩
  intro hc j hj
  rw [he j hj]
  rcases lt_or_gt_of_ne hj with hl|hl
  · simp [lrSign,hl,not_lt.mpr hl.le,hc,show ¬ C<0 by linarith]
  · simp [lrSign,hl,hc]

lemma lrMaxExists (c : LV m) (j : Fin m) : ∃ C, lrMax c C := by
  obtain ⟨k,hk,h⟩ := exists_max_image univ (fun i => |c i|) (show (univ : Finset (Fin m)).Nonempty from ⟨j,mem_univ j⟩)
  exact ⟨|c k|,fun i => h i (mem_univ _), k,rfl⟩

lemma lrCompat {X : LX n m} {y : LV n} {t : ℝ} {b : LV m}
    (h : lrLasso X y t b) (j : Fin m) : 0 ≤ lrC X y (lrFit X b) j * b j := by
  obtain ⟨C,hm⟩ := lrMaxExists (lrC X y (lrFit X b)) j
  rw [lrKKT h hm]
  exact mul_nonneg ((abs_nonneg _).trans (hm.1 j)) (abs_nonneg _)

def claim_37 : Prop :=
  ∀ (n m : ℕ) (X : LX n m) (y : LV n) (I : Finset (Fin m)) (s z b : LV m)
    (C a t u g : ℝ), lrDesign X → lrCentered y →
    lrCurrent X y (lrFit X b) I s z C a → lrLasso X y t b →
    lrAdvance X y (lrFit X b) (lrDir X s z a) I C a g →
    let d : LV m := fun j => s j*(a*z j)
    IsLeast {r | 0 < r ∧ ∃ j ∈ I, d j ≠ 0 ∧ r = -(b j)/d j} u →
    u < g → ∀ r, u < r → r < g →
      (∀ j ∈ I, d j ≠ 0 → u = -(b j)/d j →
        lrC X y (lrFit X (lrPlus b r d)) j * lrPlus b r d j < 0) ∧
      ∀ T, ¬ lrLasso X y T (lrPlus b r d)

theorem prove_claim_37 : claim_37 := by
  intro n m X y I s z b C a t u g hx hy h hl hs d hu _ r hur hrg
  have hab := (prove_claim_36 n m X y I s z b C a t hx hy h hl).2.1 r
  have hp : 0 < u := hu.1.1
  have ha : 0 < C-r*a := sub_pos.mpr ((lt_div_iff₀ h.pos).mp (hrg.trans_le (lrStepBound h hs)))
  have hh (j : Fin m) (hj : j ∈ I) (hd : d j ≠ 0) (he : u = -(b j)/d j) :
      lrC X y (lrFit X (lrPlus b r d)) j * lrPlus b r d j < 0 := by
    have hb : b j = -(u*d j) := by linarith [(eq_div_iff hd).mp he]
    have ho := lrCompat hl j
    rw [h.inside j hj,hb] at ho
    have hn : s j * d j ≠ 0 := by
      apply mul_ne_zero _ hd
      rcases h.signs j hj with h1|h1 <;> rw [h1] <;> norm_num
    have hneg : s j * d j < 0 := by
      by_contra! hnn
      have hpos := mul_pos (mul_pos h.cpos hp) (lt_of_le_of_ne hnn (Ne.symm hn))
      linarith
    rw [show lrFit X (lrPlus b r d) = _ from hab.symm,lrActiveC h hj,lrPlus,hb]
    have hneg' := mul_neg_of_neg_of_pos hneg (mul_pos ha (sub_pos.mpr hur))
    linarith
  refine ⟨hh,?_⟩
  intro T hT
  obtain ⟨j,hj,hd,he⟩ := hu.1.2
  exact (hh j hj hd he).not_ge (lrCompat hT j)

lemma lrFitSub (X : LX n m) (b w : LV m) :
    lrFit X (b-w) = lrFit X b - lrFit X w := by
  funext i
  simp [lrFit,sub_mul,sum_sub_distrib]

lemma lrUniqOLS {X : LX n m} {b w : LV m} {y : LV n} (hx : lrDesign X)
    (hb : lrOLS X y univ b) (hw : lrOLS X y univ w) : b = w := by
  have hzero (j) (_ : j ∈ (univ : Finset (Fin m))) : lrDot (X j) (lrFit X (b-w)) = 0 := by
    have h1 := hb.2 j (mem_univ _)
    have h2 := hw.2 j (mem_univ _)
    unfold lrC at h1 h2
    rw [lrDotSub] at h1 h2
    rw [lrFitSub,lrDotSub]
    linarith
  have ho : lrOn X univ (lrFit X (b-w)) := ⟨_,by simp,rfl⟩
  exact sub_eq_zero.mp (hx.2 _ (lrVanish _ (lrDotPerp ho hzero)))

lemma lrBelowOLS {X : LX n m} {b w : LV m} {y : LV n} {t C : ℝ} (hx : lrDesign X)
    (hb : lrLasso X y t b) (hw : lrOLS X y univ w) (ht : t < lrT w)
    (hm : lrMax (lrC X y (lrFit X b)) C) : 0 < C := by
  by_contra! he
  have hu : lrOLS X y univ b := by
    refine ⟨by simp,?_⟩
    intro j _
    exact abs_nonpos_iff.mp ((hm.1 j).trans he)
  exact ht.not_ge ((lrUniqOLS hx hu hw) ▸ hb.1)

lemma lrSquareCauchy {x : LV n} (hx : lrSq x = 1) (w : LV n) :
    lrDot x w ^ 2 ≤ lrSq w := by
  have h := lrExpand w 0 x (lrDot x w)
  rw [sub_zero,hx] at h
  have hn : 0 ≤ lrLoss w (lrPlus 0 (lrDot x w) x) := lrNonneg _
  rw [show lrLoss w 0 = lrSq w by simp [lrLoss]] at h
  linarith

lemma lrBudget {c b : LV m} {C t : ℝ} (hm : lrMax c C) (hb : lrT b ≤ t) :
    lrDot c b ≤ C*t := by
  obtain ⟨j,hj⟩ := hm.2
  have hc : 0 ≤ C := hj ▸ abs_nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_left hb hc)
  unfold lrDot lrT
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hm.1 i) (abs_nonneg _)

lemma lrPredictionBound {X : LX n m} {y : LV n} {t T C : ℝ} {b w : LV m}
    (h : lrLasso X y t b) (hw : lrLasso X y T w) (ht : t ≤ T)
    (hm : lrMax (lrC X y (lrFit X b)) C) :
    lrSq (lrFit X w - lrFit X b) ≤ 2*C*(T-t) := by
  have hh := hw.2 b (h.1.trans ht)
  have he := lrExpand y (lrFit X b) (lrFit X (w-b)) 1
  have e : lrPlus (lrFit X b) 1 (lrFit X (w-b)) = lrFit X w := by
    rw [lrFitSub]
    funext i
    simp [lrPlus]
  have eq : lrDot (lrFit X (w-b)) (y-lrFit X b) =
      lrDot (lrC X y (lrFit X b)) (w-b) := by
    rw [lrAdj,lrDotComm (lrC _ _ _)]
    rfl
  rw [e,eq,lrDotSub,lrFitSub] at he
  linarith [lrBudget hm hw.1,lrExtremal h hm]

lemma lrCorBound {X : LX n m} {y : LV n} {t T C : ℝ} {b w : LV m}
    (hx : lrDesign X) (h : lrLasso X y t b) (hw : lrLasso X y T w) (ht : t ≤ T)
    (hm : lrMax (lrC X y (lrFit X b)) C) (j : Fin m) :
    (|lrC X y (lrFit X w) j| - |lrC X y (lrFit X b) j|)^2 ≤ 2*C*(T-t) := by
  have hh := (lrSquareCauchy (hx.1 j).2 (lrFit X w-lrFit X b)).trans
    (lrPredictionBound h hw ht hm)
  rw [show lrDot (X j) (lrFit X w-lrFit X b) =
       lrC X y (lrFit X b) j - lrC X y (lrFit X w) j by
        unfold lrC;rw [lrDotSub,lrDotSub,lrDotSub];ring] at hh
  apply le_trans _ hh
  rw [sq_le_sq]
  rw [abs_sub_comm]
  exact abs_abs_sub_abs_le_abs_sub _ _

lemma lrSaturated {X : LX n m} {y : LV n} {t C : ℝ} {b : LV m}
    (h : lrLasso X y t b) (hm : lrMax (lrC X y (lrFit X b)) C)
    {j : Fin m} (hj : b j ≠ 0) : |lrC X y (lrFit X b) j| = C := by
  have hc := (abs_nonneg _).trans (hm.1 j)
  have hh := congrArg abs (lrKKT h hm j)
  rw [abs_mul,abs_mul,abs_abs,abs_of_nonneg hc] at hh
  exact mul_right_cancel₀ (abs_pos.mpr hj).ne' hh

def claim_13 : Prop :=
  ∀ (n m : ℕ) (X : LX n m) (y : LV n) (L R : ℝ)
    (b : ℝ → LV m) (I : Finset (Fin m)), lrDesign X → lrCentered y → L < R →
    (∀ t ∈ Set.Ico L R, lrLasso X y t (b t)) →
    (∀ t ∈ Set.Ioo L R, ∀ j, j ∈ I ↔ b t j ≠ 0) →
    ∀ t ∈ Set.Ico L R, ∀ C, lrMax (lrC X y (lrFit X (b t))) C →
      (∀ j ∈ I, |lrC X y (lrFit X (b t)) j| = C) ∧
      (∀ j, j ∉ I → |lrC X y (lrFit X (b t)) j| ≤ C)

theorem prove_claim_13 : claim_13 := by
  intro n m X y L R b I hx _ hl hb hi t ht C hm
  refine ⟨?_,fun j _ => hm.1 j⟩
  intro j hj
  by_cases hlt : L < t
  · exact lrSaturated (hb t ht) hm ((hi t ⟨hlt,ht.2⟩ j).mp hj)
  have hLt : L = t := le_antisymm ht.1 (not_lt.mp hlt)
  subst t
  obtain ⟨i,hmax⟩ := hm.2
  by_contra hn
  have hgap := lt_of_le_of_ne (hm.1 j) hn
  have hc : 0 < C := (abs_nonneg _).trans_lt hgap
  let c := fun (t : ℝ) (k : Fin m) => |lrC X y (lrFit X (b t)) k|
  let δ := (C-c L j)/3
  have hd : 0 < δ := div_pos (sub_pos.mpr hgap) (by norm_num)
  let u := min ((R-L)/2) (δ^2/(2*C))
  have hp : 0 < u := lt_min (by linarith) (by positivity)
  have hu : L+u ∈ Set.Ioo L R := by
    constructor
    · linarith
    · have hq : u ≤ (R-L)/2 := min_le_left _ _
      linarith
  have hq : u ≤ δ^2/(2*C) := min_le_right _ _
  have he := (le_div_iff₀ (by positivity : 0 < 2*C)).mp hq
  have hw := hb _ ⟨hu.1.le,hu.2⟩
  have hdist (k) : |c (L+u) k-c L k| ≤ δ := by
    have h1 := lrCorBound hx (hb _ ht) hw hu.1.le hm k
    have h2 : (c (L+u) k-c L k)^2 ≤ δ^2 := h1.trans (by linarith)
    exact (sq_le_sq.mp h2).trans_eq (abs_of_pos hd)
  obtain ⟨D,hm'⟩ := lrMaxExists (lrC X y (lrFit X (b (L+u)))) j
  have heq : c (L+u) j = D := lrSaturated hw hm' ((hi _ hu j).mp hj)
  have hii : c (L+u) i ≤ D := hm'.1 _
  have hci : c L i = C := hmax
  have h1 := (abs_le.mp (hdist i)).1
  have h2 := (abs_le.mp (hdist j)).2
  have h3 : 3*δ = C-c L j := by unfold δ;ring
  linarith

lemma lrCorSqBound {X : LX n m} {y : LV n} {t : ℝ} {b : LV m}
    (hx : lrDesign X) (h : lrLasso X y t b) (j : Fin m) :
    |lrC X y (lrFit X b) j| ≤ lrSq y + 1 := by
  have hfe : lrT (0:LV m) ≤ t := by
    have h1 := (lrTnonneg b).trans h.1
    simpa [lrT] using h1
  have h0 : lrFit X 0 = 0 := by funext i; simp [lrFit]
  have h2 := h.2 0 hfe
  rw [h0,lrLoss,lrLoss,sub_zero] at h2
  have hsq := (lrSquareCauchy (hx.1 j).2 (y-lrFit X b)).trans h2
  unfold lrC
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (lrDot (X j) (y-lrFit X b) - 1),
    sq_nonneg (lrDot (X j) (y-lrFit X b) + 1),lrNonneg y]

lemma lrFitDistance {X : LX n m} {y : LV n} {t u : ℝ} {b w : LV m}
    (hx : lrDesign X) (h : lrLasso X y t b) (hw : lrLasso X y u w) (j : Fin m) :
    lrSq (lrFit X w - lrFit X b) ≤ 2*(lrSq y + 1)*|u-t| := by
  have aux {t u : ℝ} {b w : LV m} (h : lrLasso X y t b) (hw : lrLasso X y u w)
      (ht : t ≤ u) : lrSq (lrFit X w - lrFit X b) ≤ 2*(lrSq y + 1)*(u-t) := by
    obtain ⟨C,hm⟩ := lrMaxExists (lrC X y (lrFit X b)) j
    obtain ⟨i,hi⟩ := hm.2
    apply (lrPredictionBound h hw ht hm).trans
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ht)
    rw [← hi]
    exact mul_le_mul_of_nonneg_left (lrCorSqBound hx h i) (by norm_num)
  rcases le_total t u with ht|ht
  · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    exact aux h hw ht
  · have hsym (v z : LV n) : lrSq (v-z) = lrSq (z-v) := by
      unfold lrSq lrDot
      exact sum_congr rfl (fun i _ => by simp only [Pi.sub_apply];ring)
    rw [hsym,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht)]
    exact aux hw h ht

lemma lrHolder {S : Set ℝ} {f : ℝ → ℝ} {K : ℝ} (hk : 0 < K)
    (hf : ∀ t ∈ S, ∀ u ∈ S, (f u - f t)^2 ≤ K*|u-t|) :
    ContinuousOn f S := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε he
  refine ⟨ε^2/K,by positivity,?_⟩
  intro u hu hh
  rw [Real.dist_eq] at hh ⊢
  have hb := (hf t ht u hu).trans_lt (show K*|u-t| < ε^2 by
    linarith [(lt_div_iff₀ hk).mp hh])
  exact (sq_lt_sq.mp hb).trans_eq (abs_of_pos he)

lemma lrPathCont {X : LX n m} {y : LV n} {S : Set ℝ} {b : ℝ → LV m}
    (hx : lrDesign X) (hb : ∀ t ∈ S, lrLasso X y t (b t)) (j : Fin m) :
    (∀ i, ContinuousOn (fun t => lrFit X (b t) i) S) ∧
    ContinuousOn (fun t => lrC X y (lrFit X (b t)) j) S := by
  have hp : 0 < 2*(lrSq y + 1) := by linarith [lrNonneg y]
  constructor
  · intro i
    apply lrHolder hp
    intro t ht u hu
    rw [sq]
    apply le_trans _ (lrFitDistance hx (hb _ ht) (hb _ hu) j)
    unfold lrSq lrDot
    exact single_le_sum (f:=fun k => (lrFit X (b u)-lrFit X (b t)) k *
      (lrFit X (b u)-lrFit X (b t)) k) (fun k _ => mul_self_nonneg _) (mem_univ i)
  · apply lrHolder hp
    intro t ht u hu
    have he := (lrSquareCauchy (hx.1 j).2 _).trans (lrFitDistance hx (hb _ ht) (hb _ hu) j)
    unfold lrC
    rw [lrDotSub,lrDotSub]
    rw [lrDotSub] at he
    linarith

open Filter Topology

lemma lrLimitEq {L R : ℝ} (hl : L < R) {f q : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ico L R)) (hq : ContinuousOn q (Set.Ico L R))
    (he : ∀ t ∈ Set.Ioo L R, f t = q t) : f L = q L := by
  have hL : L ∈ Set.Ico L R := ⟨le_rfl,hl⟩
  have h1 : L ∈ closure (Set.Ioo L R) := by
    rw [closure_Ioo hl.ne]
    exact ⟨le_rfl,hl.le⟩
  haveI : (𝓝[Set.Ioo L R] L).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h1
  have hft := (hf L hL).mono Set.Ioo_subset_Ico_self
  have hqt := (hq L hL).mono Set.Ioo_subset_Ico_self
  have heq : f =ᶠ[𝓝[Set.Ioo L R] L] q := eventuallyEq_of_mem self_mem_nhdsWithin he
  exact tendsto_nhds_unique (hft.tendsto.congr' heq) hqt.tendsto

structure lrFace (X : LX n m) (y : LV n) (b : ℝ → LV m)
    (I : Finset (Fin m)) (L R : ℝ) : Prop where
  design : lrDesign X
  cy : lrCentered y
  start : 0 ≤ L
  span : L < R
  effective : ∃ w, lrOLS X y univ w ∧ R ≤ lrT w
  feasible : ∀ t ∈ Set.Ico L R, lrLasso X y t (b t)
  support : ∀ t ∈ Set.Ioo L R, ∀ j, j ∈ I ↔ b t j ≠ 0

lemma lrFacePos {X : LX n m} {y : LV n} {b : ℝ → LV m}
    {I : Finset (Fin m)} {L R : ℝ} (h : lrFace X y b I L R) {t C : ℝ}
    (ht : t ∈ Set.Ico L R) (hm : lrMax (lrC X y (lrFit X (b t))) C) : 0 < C := by
  obtain ⟨w,hw,hr⟩ := h.effective
  exact lrBelowOLS h.design (h.feasible t ht) hw (ht.2.trans_le hr) hm

lemma lrFaceExtreme {X : LX n m} {y : LV n} {b : ℝ → LV m}
    {I : Finset (Fin m)} {L R : ℝ} (h : lrFace X y b I L R) {t C : ℝ}
    (ht : t ∈ Set.Ico L R) (hm : lrMax (lrC X y (lrFit X (b t))) C) {j} (hj : j ∈ I) :
    |lrC X y (lrFit X (b t)) j| = C :=
  (prove_claim_13 n m X y L R b I h.design h.cy h.span h.feasible h.support _ ht _ hm).1 j hj

lemma lrFaceSame {X : LX n m} {y : LV n} {b : ℝ → LV m}
    {I : Finset (Fin m)} {L R : ℝ} (h : lrFace X y b I L R) {t u : ℝ}
    (ht : t ∈ Set.Ico L R) (hu : u ∈ Set.Ico L R) {j} (hj : j ∈ I) :
    lrSign (lrC X y (lrFit X (b t)) j) = lrSign (lrC X y (lrFit X (b u)) j) := by
  let f := fun r => lrC X y (lrFit X (b r)) j
  have hf : ContinuousOn f (Set.Ico L R) := (lrPathCont h.design h.feasible j).2
  have hn : 0 ∉ f '' Set.Ico L R := by
    rintro ⟨r,hr,he⟩
    obtain ⟨D,hd⟩ := lrMaxExists (lrC X y (lrFit X (b r))) j
    have h0 : |f r| = D := lrFaceExtreme h hr hd hj
    rw [he,abs_zero] at h0
    exact (lrFacePos h hr hd).ne h0
  have neq (r) (hr : r ∈ Set.Ico L R) : f r ≠ 0 := fun he => hn ⟨r,hr,he⟩
  change lrSign (f t) = lrSign (f u)
  rcases lt_or_gt_of_ne (neq t ht) with ht'|ht' <;> rcases lt_or_gt_of_ne (neq u hu) with hu'|hu'
  · simp [lrSign,ht',hu',not_lt.mpr ht'.le,not_lt.mpr hu'.le]
  · exact (hn (isPreconnected_Ico.intermediate_value ht hu hf ⟨ht'.le,hu'.le⟩)).elim
  · exact (hn (isPreconnected_Ico.intermediate_value hu ht hf ⟨hu'.le,ht'.le⟩)).elim
  · simp [lrSign,ht',hu']

lemma lrFaceFull {X : LX n m} {y : LV n} {b : ℝ → LV m}
    {I : Finset (Fin m)} {L R : ℝ} (h : lrFace X y b I L R) {t : ℝ}
    (ht : t ∈ Set.Ico L R) (j : Fin m) : lrT (b t) = t := by
  obtain ⟨D,hd⟩ := lrMaxExists (lrC X y (lrFit X (b t))) j
  have hp := lrFacePos h ht hd
  have hh := h.feasible _ ht
  exact le_antisymm hh.1 (le_of_mul_le_mul_left
    ((lrExtremal hh hd).trans (lrBudget hd le_rfl)) hp)

def lrOrient (X : LX n m) (y : LV n) (b : LV m) (I : Finset (Fin m)) (s : LV m) :=
  ∀ j ∈ I, s j = lrSign (lrC X y (lrFit X b) j)

lemma lrOrientSame {X : LX n m} {y : LV n} {b : ℝ → LV m}
    {I : Finset (Fin m)} {L R : ℝ} (h : lrFace X y b I L R) {t u : ℝ}
    (ht : t ∈ Set.Ico L R) (hu : u ∈ Set.Ico L R) {s : LV m}
    (hs : lrOrient X y (b t) I s) : lrOrient X y (b u) I s :=
  fun j hj => (hs j hj).trans (lrFaceSame h ht hu hj)

lemma lrFaceC {X : LX n m} {y : LV n} {b : ℝ → LV m}
    {I : Finset (Fin m)} {L R : ℝ} (h : lrFace X y b I L R) {t C : ℝ}
    (ht : t ∈ Set.Ico L R) {s : LV m} (hs : lrOrient X y (b t) I s)
    (hm : lrMax (lrC X y (lrFit X (b t))) C) {j} (hj : j ∈ I) :
    lrC X y (lrFit X (b t)) j = s j*C := by
  rw [hs j hj,← lrFaceExtreme h ht hm hj]
  generalize lrC X y (lrFit X (b t)) j = c
  rcases lt_trichotomy c 0 with hl|hl|hl
  · simp [lrSign,hl,not_lt.mpr hl.le,abs_of_neg hl]
  · simp [hl]
  · simp [lrSign,hl,abs_of_pos hl]

lemma lrFaceOn {X : LX n m} {y : LV n} {b : ℝ → LV m}
    {I : Finset (Fin m)} {L R : ℝ} (h : lrFace X y b I L R) {t : ℝ}
    (ht : t ∈ Set.Ioo L R) : lrOn X I (lrFit X (b t)) :=
  ⟨b t,fun j hj => not_ne_iff.mp (fun he => hj ((h.support t ht j).mpr he)),rfl⟩

lemma lrFaceAlong {X : LX n m} {y : LV n} {b : ℝ → LV m}
    {I : Finset (Fin m)} {L R : ℝ} (h : lrFace X y b I L R) {t a : ℝ}
    (ht : t ∈ Set.Ioo L R) {s z : LV m} (hs : lrOrient X y (b t) I s)
    (ha : lrAngle X I s z a) : lrDot (lrFit X (b t)) (lrDir X s z a) = a*t := by
  obtain ⟨i,hi⟩ := ha.nonempty
  obtain ⟨C,hm⟩ := lrMaxExists (lrC X y (lrFit X (b t))) i
  have ht' : t ∈ Set.Ico L R := ⟨ht.1.le,ht.2⟩
  have hp := lrFacePos h ht' hm
  have hT := lrFaceFull h ht' i
  rw [lrAdj]
  apply Eq.trans _ (congrArg (fun q => a*q) hT)
  change _ = a*lrT (b t)
  unfold lrT
  rw [mul_sum]
  exact sum_congr rfl (fun j _ => by
    by_cases hj : j ∈ I
    · have he := lrKKT (h.feasible _ ht') hm j
      rw [lrFaceC h ht' hs hm hj] at he
      have heq : b t j*s j = |b t j| := mul_left_cancel₀ hp.ne' (by linarith)
      rw [lrActiveDot ha hj,← mul_assoc,heq,mul_comm]
    · have hz := not_ne_iff.mp (fun he => hj ((h.support t ht j).mpr he))
      simp [hz])

lemma lrFaceDiff {X : LX n m} {y : LV n} {b : ℝ → LV m}
    {I : Finset (Fin m)} {L R : ℝ} (h : lrFace X y b I L R) {t u a : ℝ}
    (ht : t ∈ Set.Ioo L R) (hu : u ∈ Set.Ioo L R) {s z : LV m}
    (hst : lrOrient X y (b t) I s) (ha : lrAngle X I s z a) :
    lrFit X (b u) = lrPlus (lrFit X (b t)) (a*(u-t)) (lrDir X s z a) := by
  have ht' : t ∈ Set.Ico L R := ⟨ht.1.le,ht.2⟩
  have hu' : u ∈ Set.Ico L R := ⟨hu.1.le,hu.2⟩
  obtain ⟨j,hj⟩ := ha.nonempty
  obtain ⟨C,hc⟩ := lrMaxExists (lrC X y (lrFit X (b t))) j
  obtain ⟨D,hd⟩ := lrMaxExists (lrC X y (lrFit X (b u))) j
  have hsu := lrOrientSame h ht' hu' hst
  let g := (C-D)/a
  let ν := lrPlus (lrFit X (b t)) g (lrDir X s z a)
  have hperp (i) (hi : i ∈ I) : lrDot (X i) (lrFit X (b u)-ν) = 0 := by
    have h1 := lrFaceC h ht' hst hc hi
    have h2 := lrFaceC h hu' hsu hd hi
    unfold lrC at h1 h2
    rw [lrDotSub] at h1 h2
    unfold ν
    rw [lrDotSub,lrDotPlus,lrActiveDot ha hi]
    have hg : g*a = C-D := div_mul_cancel₀ _ ha.pos.ne'
    linarith [congrArg (fun r => r*s i) hg]
  have h1 := lrDotPerp (lrFaceOn h hu) hperp
  have h2 := lrDotPerp (lrCombine (lrFaceOn h ht) (lrOfDir ha) g) hperp
  have he : lrFit X (b u) = ν := by
    apply sub_eq_zero.mp
    apply lrVanish
    rw [lrSq,lrDotComm,lrDotSub,lrDotComm _ (lrFit X (b u)),lrDotComm _ ν,h1,h2,sub_zero]
  have hf := lrFaceAlong h hu hsu ha
  have hf' := lrFaceAlong h ht hst ha
  rw [he,lrDotComm] at hf
  unfold ν at hf
  rw [lrDotPlus,lrDotComm _ (lrFit X (b t)),hf',
     show lrDot (lrDir X s z a) (lrDir X s z a) = 1 from lrAngleUnit ha] at hf
  exact he.trans (congrArg (fun r => lrPlus (lrFit X (b t)) r (lrDir X s z a))
    (show g=a*(u-t) by linarith))

def claim_11 : Prop :=
  ∀ (n m : ℕ) (X : LX n m) (y : LV n) (b : ℝ → LV m) (I : Finset (Fin m))
    (L R : ℝ), lrFace X y b I L R → ∀ t ∈ Set.Ioo L R, ∀ (s z : LV m) (a : ℝ),
    lrOrient X y (b t) I s → lrAngle X I s z a →
    lrFit X (b t) = lrPlus (lrFit X (b L)) (a*(t-L)) (lrDir X s z a)

theorem prove_claim_11 : claim_11 := by
  intro n m X y b I L R h t ht s z a hs ha
  obtain ⟨j,hj⟩ := ha.nonempty
  funext i
  have hq : ContinuousOn (fun u => lrFit X (b t) i + a*(u-t)*(lrDir X s z a) i)
      (Set.Ico L R) :=
    continuousOn_const.add ((continuousOn_const.mul
      (continuousOn_id.sub continuousOn_const)).mul continuousOn_const)
  have he := lrLimitEq h.span ((lrPathCont h.design h.feasible j).1 i) hq
    (fun u hu => congrFun (lrFaceDiff h ht hu hs ha) i)
  change lrFit X (b t) i = lrFit X (b L) i + a*(t-L)*(lrDir X s z a) i
  linarith

lemma lrFaceDrop {X : LX n m} {y : LV n} {b : ℝ → LV m}
    {I : Finset (Fin m)} {L R : ℝ} (h : lrFace X y b I L R) {t a C D : ℝ}
    (ht : t ∈ Set.Ioo L R) {s z : LV m} (hs : lrOrient X y (b t) I s)
    (ha : lrAngle X I s z a) (hc : lrMax (lrC X y (lrFit X (b L))) C)
    (hd : lrMax (lrC X y (lrFit X (b t))) D) : D = C - a^2*(t-L) := by
  have ht' : t ∈ Set.Ico L R := ⟨ht.1.le,ht.2⟩
  have hl : L ∈ Set.Ico L R := ⟨le_rfl,h.span⟩
  have hs' := lrOrientSame h ht' hl hs
  obtain ⟨j,hj⟩ := ha.nonempty
  have he := lrFaceC h ht' hs hd hj
  rw [prove_claim_11 n m X y b I L R h t ht s z a hs ha,lrLineC,lrActiveDot ha hj,
    lrFaceC h hl hs' hc hj] at he
  have hn : s j ≠ 0 := by rcases ha.signs j hj with h1|h1 <;> rw [h1] <;> norm_num
  apply mul_left_cancel₀ hn
  linarith

noncomputable def lrSlope (s z : LV m) (a : ℝ) : LV m := fun j => s j * (a*z j)
lemma lrSlopeFit (X : LX n m) (s z : LV m) (a : ℝ) :
    lrFit X (lrSlope s z a) = lrDir X s z a := by
  funext i
  simp only [lrSlope,lrFit,lrDir,lrSigned,lrMul]
  exact sum_congr rfl (fun j _ => by ring)
lemma lrCoefficientLine {X : LX n m} {y : LV n} {b : ℝ → LV m}
    {I : Finset (Fin m)} {L R : ℝ} (h : lrFace X y b I L R) {t a : ℝ}
    (ht : t ∈ Set.Ioo L R) {s z : LV m} (hs : lrOrient X y (b t) I s)
    (ha : lrAngle X I s z a) :
    b t = lrPlus (b L) (a*(t-L)) (lrSlope s z a) := by
  apply sub_eq_zero.mp
  apply h.design.2
  rw [lrFitSub,lrFitAdd,lrSlopeFit, prove_claim_11 n m X y b I L R h t ht s z a hs ha,
    sub_self]
lemma lrInitialSupport {X : LX n m} {y : LV n} {b : ℝ → LV m}
    {I : Finset (Fin m)} {L R : ℝ} (h : lrFace X y b I L R) {t a : ℝ}
    (ht : t ∈ Set.Ioo L R) {s z : LV m} (hs : lrOrient X y (b t) I s)
    (ha : lrAngle X I s z a) {j} (hj : b L j ≠ 0) : j ∈ I := by
  by_contra hn
  have he := congrFun (lrCoefficientLine h ht hs ha) j
  have hz : b t j = 0 := not_ne_iff.mp (fun he => hn ((h.support t ht j).mpr he))
  simp [hz,lrPlus,lrSlope,ha.off j hn,Ne.symm hj] at he

def claim_71 : Prop :=
  ∀ (n m : ℕ) (X : LX n m) (y : LV n) (b : ℝ → LV m) (I : Finset (Fin m))
    (L R : ℝ), lrFace X y b I L R →
    ∀ t ∈ Set.Ioo L R, ∀ (s z : LV m) (a C D : ℝ),
    lrOrient X y (b t) I s → lrAngle X I s z a →
    lrMax (lrC X y (lrFit X (b L))) C → lrMax (lrC X y (lrFit X (b t))) D →
    D = C - a^2*(t-L) ∧ D < C ∧ lrT (b t) = t ∧
    (∀ v : LV m, lrT v ≤ L → lrT v ≤ t) ∧ (∀ j, j ∉ I → b t j = 0) ∧
    b t = lrPlus (b L) (a*(t-L)) (lrSlope s z a) ∧
    lrFit X (b t) = lrPlus (lrFit X (b L)) (a*(t-L)) (lrDir X s z a)

theorem prove_claim_71 : claim_71 := by
  intro n m X y b I L R h t ht s z a C D hs ha hc hd
  obtain ⟨j,hj⟩ := ha.nonempty
  have he := lrFaceDrop h ht hs ha hc hd
  refine ⟨he,he.trans_lt (sub_lt_self _ (mul_pos (pow_pos ha.pos 2) (sub_pos.mpr ht.1))),
    lrFaceFull h ⟨ht.1.le,ht.2⟩ j,fun _ hv => hv.trans ht.1.le,?_,
    lrCoefficientLine h ht hs ha,prove_claim_11 n m X y b I L R h t ht s z a hs ha⟩
  intro i hi
  exact not_ne_iff.mp (fun h0 => hi ((h.support _ ht _).mpr h0))

def claim_75 : Prop :=
  ∀ (n m : ℕ) (X : LX n m) (y : LV n) (b : ℝ → LV m) (I : Finset (Fin m))
    (L R : ℝ), lrFace X y b I L R → ∀ t ∈ Set.Ioo L R, ∀ (s z : LV m) (a : ℝ),
    lrOrient X y (b t) I s → lrAngle X I s z a →
    {j | b L j ≠ 0} ⊆ (↑I : Set (Fin m)) ∧
    b t = lrPlus (b L) (a*(t-L)) (lrSlope s z a) ∧ ∀ j, b L j ≠ 0 → b t j ≠ 0

theorem prove_claim_75 : claim_75 := by
  intro n m X y b I L R h t ht s z a hs ha
  exact ⟨fun _ hj => lrInitialSupport h ht hs ha hj,lrCoefficientLine h ht hs ha,
    fun j hj => (h.support _ ht j).mp (lrInitialSupport h ht hs ha hj)⟩

noncomputable def lrTen (c b : LV m) (C : ℝ) : Finset (Fin m) :=
  univ.filter fun j => b j ≠ 0 ∨ (b j = 0 ∧ |c j| = C)

def claim_76 : Prop :=
  ∀ (n m : ℕ) (X : LX n m) (y : LV n) (b : ℝ → LV m) (I : Finset (Fin m))
    (L R : ℝ), lrFace X y b I L R → ∀ C,
    lrMax (lrC X y (lrFit X (b L))) C →
    let J := lrTen (lrC X y (lrFit X (b L))) (b L) C
    I ⊆ J ∧ ∀ (s z : LV m) (a : ℝ), lrAngle X I s z a →
        (∀ j, lrSlope s z a j ≠ 0 → j ∈ J) ∧ lrOn X J (lrDir X s z a)

theorem prove_claim_76 : claim_76 := by
  intro n m X y b I L R h C hc J
  have hi : I ⊆ J := by
    intro j hj
    have he := lrFaceExtreme h (show L ∈ Set.Ico L R from ⟨le_rfl,h.span⟩) hc hj
    by_cases hh : b L j = 0 <;> simp [J,lrTen,hh,he]
  refine ⟨hi,?_⟩
  intro s z a ha
  have he (j) (hj : j ∉ J) : lrSlope s z a j = 0 := by
    have hn : j ∉ I := fun hh => hj (hi hh)
    simp [lrSlope,ha.off j hn]
  exact ⟨fun j hj => Classical.byContradiction (fun hn => hj (he j hn)),lrSlope s z a,he,lrSlopeFit X s z a⟩

lemma lrMixT (b w : LV m) {theta : ℝ} (hp : 0 ≤ theta) (hu : theta ≤ 1) :
    lrT (lrPlus b theta (w-b)) ≤ (1-theta)*lrT b + theta*lrT w := by
  unfold lrT
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [show lrPlus b theta (w-b) j = (1-theta)*b j + theta*w j by simp [lrPlus];ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu),abs_of_nonneg hp]

lemma lrMixSq (y v w : LV n) (r : ℝ) :
    lrLoss y (lrPlus v r (w-v)) =
      (1-r)*lrLoss y v + r*lrLoss y w - r*(1-r)*lrSq (w-v) := by
  simp only [lrLoss,lrSq,lrDot,lrPlus,Pi.sub_apply,mul_sum,←sum_add_distrib,
    ←sum_sub_distrib]
  exact sum_congr rfl (fun i _ => by ring)

lemma lrMixLoss (X : LX n m) (y : LV n) {s t r : ℝ} {b w v : LV m}
    (hb : lrLasso X y s b) (hw : lrLasso X y t w)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hv : lrLasso X y ((1-r)*s+r*t) v) :
    lrLoss y (lrFit X v) ≤ (1-r)*lrLoss y (lrFit X b)+r*lrLoss y (lrFit X w) := by
  have hu := sub_nonneg.mpr hr.2
  have h := (lrMixT b w hr.1 hr.2).trans
    (add_le_add (mul_le_mul_of_nonneg_left hb.1 hu) (mul_le_mul_of_nonneg_left hw.1 hr.1))
  have hh := hv.2 _ h
  rw [lrFitAdd,lrFitSub,lrMixSq] at hh
  exact hh.trans (sub_le_self _ (mul_nonneg (mul_nonneg hr.1 hu) (lrNonneg _)))

lemma lrResidualSigned {X : LX n m} {y μ : LV n} {I : Finset (Fin m)} {s z : LV m}
    {a C : ℝ} (ha : lrAngle X I s z a) (hc : ∀ j ∈ I, lrC X y μ j = s j*C) :
    lrDot (lrDir X s z a) (y-μ) = C/a := by
  have he (j : Fin m) (hj : j ∈ I) : lrDot (lrSigned X s j) (y-μ) = C := by
    have hv := hc j hj
    unfold lrC at hv
    rw [lrSigned,lrMulDot,hv]
    rcases ha.signs j hj with h1|h1 <;> simp [h1]
  rw [lrDir,lrAdj]
  calc
    _ = ∑ j, a * z j * C := by
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∈ I
      · rw [he _ hj];rfl
      · simp [lrMul,ha.off _ hj]
    _ = C/a := by
      rw [← sum_mul,← mul_sum,eq_div_iff ha.pos.ne']
      linarith [congrArg (fun v => v*C) ha.scale]

lemma lrFaceQuad {X : LX n m} {y : LV n} {b : ℝ → LV m}
    {I : Finset (Fin m)} {L R : ℝ} (h : lrFace X y b I L R) {t u a C : ℝ}
    (ht : t ∈ Set.Ioo L R) (hu : u ∈ Set.Ioo L R) {s z : LV m}
    (hs : lrOrient X y (b t) I s) (ha : lrAngle X I s z a)
    (hm : lrMax (lrC X y (lrFit X (b t))) C) :
    lrLoss y (lrFit X (b u)) = lrLoss y (lrFit X (b t)) - 2*C*(u-t)+a^2*(u-t)^2 := by
  have hp := ha.pos
  have hh : ∀ j ∈ I, lrC X y (lrFit X (b t)) j = s j*C :=
    fun _ hj => lrFaceC h ⟨ht.1.le,ht.2⟩ hs hm hj
  rw [lrFaceDiff h ht hu hs ha]
  have he := lrExpand y (lrFit X (b t)) (lrDir X s z a) (a*(u-t))
  rw [lrResidualSigned ha hh,lrAngleUnit ha] at he
  rw [sub_eq_iff_eq_add.mp he]
  <;> field_simp
  <;> ring

def auxDisplay73 : Prop := ∀ (n m : ℕ) (X : LX n m) (y : LV n), lrDesign X → lrCentered y →
  (∀ (s t r : ℝ) (b w v : LV m), lrLasso X y s b → lrLasso X y t w →
    r ∈ Set.Icc (0:ℝ) 1 → lrLasso X y ((1-r)*s + r*t) v →
    lrLoss y (lrFit X v) ≤ (1-r)*lrLoss y (lrFit X b) + r*lrLoss y (lrFit X w)) ∧
  ∀ (b : ℝ → LV m) (I : Finset (Fin m)) (L R : ℝ), lrFace X y b I L R →
    ∀ t ∈ Set.Ioo L R, ∀ (s z : LV m) (a C : ℝ), lrOrient X y (b t) I s →
    lrAngle X I s z a → lrMax (lrC X y (lrFit X (b t))) C →
    let S := fun u => lrLoss y (lrFit X (b u))
    (∀ u ∈ Set.Ioo L R, S u = S t - 2*C*(u-t)+a^2*(u-t)^2) ∧
    HasDerivAt S (-2*C) t ∧ HasDerivAt (deriv S) (2*a^2) t

lemma lrPolyDeriv {L R t a C : ℝ} {S : ℝ → ℝ}
    (ht : t ∈ Set.Ioo L R)
    (he : ∀ u ∈ Set.Ioo L R, S u = S t - 2*C*(u-t)+a^2*(u-t)^2) :
    HasDerivAt S (-2*C) t ∧ HasDerivAt (deriv S) (2*a^2) t := by
  have h1 (u) (hu : u ∈ Set.Ioo L R) : HasDerivAt S (-2*C+2*a^2*(u-t)) u := by
    have hf := (hasDerivAt_id' u).sub_const t
    have hpoly := ((hasDerivAt_const u (S t)).sub (hf.const_mul (2*C))).add
      ((hf.pow 2).const_mul (a^2))
    have heq : S =ᶠ[𝓝 u] (fun v => S t - 2*C*(v-t)+a^2*(v-t)^2) :=
      eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu) he
    convert hpoly.congr_of_eventuallyEq heq using 1
    <;> norm_num <;> ring
  have h2 : deriv S =ᶠ[𝓝 t] (fun u => -2*C+2*a^2*(u-t)) :=
    eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) (fun u hu => (h1 u hu).deriv)
  constructor
  · simpa using h1 t ht
  · have hd := (((hasDerivAt_id' t).sub_const t).const_mul (2*a^2)).const_add (-2*C)
    simpa using hd.congr_of_eventuallyEq h2

theorem auxprove_Display73 : auxDisplay73 := by
  intro n m X y _ _
  refine ⟨fun s t r b w v hb hw hr hv => lrMixLoss X y hb hw hr hv,?_⟩
  intro b I L R h t ht s z a C hs ha hm S
  have he (u) (hu : u ∈ Set.Ioo L R) :
      S u = S t - 2*C*(u-t) + a^2*(u-t)^2 := lrFaceQuad h ht hu hs ha hm
  exact ⟨he,lrPolyDeriv ht he⟩

noncomputable def lrLinear (X : LX n m) : LV m →ₗ[ℝ] LV n where
  toFun := lrFit X
  map_add' := by
    intro v w
    funext i
    simp [lrFit,add_mul,sum_add_distrib]
  map_smul' := by
    intro a v
    funext i
    simp [lrFit,mul_assoc,mul_sum]

lemma lrFitInj {X : LX n m} (h : lrDesign X) : Function.Injective (lrFit X) := by
  intro b w hb
  apply sub_eq_zero.mp
  apply h.2
  rw [lrFitSub,hb,sub_self]

lemma lrCompact {t : ℝ} : IsCompact {b : LV m | lrT b ≤ t} := by
  have ht : Continuous (lrT (m:=m)) := by
    unfold lrT
    exact continuous_finsetSum _ (fun j _ => (continuous_apply j).abs)
  apply (isCompact_Icc (a:=fun _ : Fin m => -t) (b:=fun _ => t)).of_isClosed_subset
    (isClosed_le ht continuous_const)
  intro b hb
  have aux (j : Fin m) : |b j| ≤ t := by
    apply le_trans _ (show lrT b ≤ t from hb)
    exact single_le_sum (f:=fun i => |b i|) (fun _ _ => abs_nonneg _) (mem_univ j)
  exact ⟨fun j => (abs_le.mp (aux j)).1,fun j => (abs_le.mp (aux j)).2⟩

lemma lrExists (X : LX n m) (y : LV n) (t : ℝ) (ht : 0 ≤ t) :
    ∃ b, lrLasso X y t b := by
  have h0 : ({b : LV m | lrT b ≤ t}).Nonempty := by
    refine ⟨0,?_⟩
    simp [lrT,ht]
  have h1 : Continuous (lrFit X) := (lrLinear X).continuous_of_finiteDimensional
  have h2 : Continuous (fun b => lrLoss y (lrFit X b)) := by
    unfold lrLoss lrSq lrDot
    apply continuous_finsetSum
    intro j _
    exact ((continuous_apply j).comp (continuous_const.sub h1)).mul
      ((continuous_apply j).comp (continuous_const.sub h1))
  obtain ⟨b,hb,hmin⟩ := lrCompact.exists_isMinOn h0 h2.continuousOn
  exact ⟨b,hb,fun z hz => hmin hz⟩

lemma lrUnique {X : LX n m} {y : LV n} {t : ℝ} {b w : LV m} (hx : lrDesign X)
    (h : lrLasso X y t b) (hw : lrLasso X y t w) : b = w := by
  by_cases hm : Nonempty (Fin m)
  · obtain ⟨j⟩ := hm
    have hg := lrFitDistance hx h hw j
    rw [sub_self,abs_zero,mul_zero] at hg
    exact (lrFitInj hx (sub_eq_zero.mp (lrVanish _ (le_antisymm hg (lrNonneg _))))).symm
  · exact funext (fun i => (hm ⟨i⟩).elim)

def claim_70 : Prop := ∀ (n m : ℕ) (X : LX n m) (y : LV n), lrDesign X → lrCentered y →
    (∀ (b w : LV m) (r : ℝ), r ∈ Set.Icc (0:ℝ) 1 →
      lrT (lrPlus b r (w-b)) ≤ (1-r)*lrT b+r*lrT w ∧
      lrLoss y (lrFit X (lrPlus b r (w-b))) ≤
        (1-r)*lrLoss y (lrFit X b) + r*lrLoss y (lrFit X w) ∧
      (b ≠ w → 0 < r → r < 1 → lrLoss y (lrFit X (lrPlus b r (w-b))) <
        (1-r)*lrLoss y (lrFit X b) + r*lrLoss y (lrFit X w))) ∧
    (∀ t : ℝ, 0 ≤ t → ∃! b, lrLasso X y t b) ∧
    ∀ b : ℝ → LV m, (∀ t ∈ Set.Ici (0:ℝ), lrLasso X y t (b t)) →
      ContinuousOn b (Set.Ici 0) ∧ ContinuousOn (fun t => lrFit X (b t)) (Set.Ici 0)

theorem prove_claim_70 : claim_70 := by
  intro n m X y hx _
  refine ⟨?_,?_,?_⟩
  · intro b w r hr
    rw [lrFitAdd,lrFitSub,lrMixSq]
    refine ⟨lrMixT _ _ hr.1 hr.2,sub_le_self _
      (mul_nonneg (mul_nonneg hr.1 (sub_nonneg.mpr hr.2)) (lrNonneg _)),?_⟩
    intro hbw hp hu
    apply sub_lt_self
    apply mul_pos (mul_pos hp (sub_pos.mpr hu))
    exact lt_of_le_of_ne (lrNonneg _) fun he =>
      hbw ((lrFitInj hx (sub_eq_zero.mp (lrVanish _ he.symm))).symm)
  · intro t ht
    obtain ⟨b,hb⟩ := lrExists X y t ht
    exact ⟨b,hb,fun w hw => lrUnique hx hw hb⟩
  · intro b hb
    have hc : ContinuousOn (fun t => lrFit X (b t)) (Set.Ici 0) := by
      by_cases hm : Nonempty (Fin m)
      · obtain ⟨j⟩ := hm
        exact continuousOn_pi.mpr (lrPathCont hx hb j).1
      · have he : (fun t => lrFit X (b t)) = fun _ => 0 := by
          funext t
          rw [show b t = 0 from funext (fun j => (hm ⟨j⟩).elim)]
          funext i
          simp [lrFit]
        rw [he]
        exact continuousOn_const
    refine ⟨?_,hc⟩
    obtain ⟨g,hg⟩ := (lrLinear X).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (lrFitInj hx))
    have hgc := g.continuous_of_finiteDimensional.comp_continuousOn hc
    have he : (fun t => g (lrFit X (b t))) = b := by
      funext t
      exact DFunLike.congr_fun hg (b t)
    rw [← he]
    exact hgc

structure lrSteps (X : LX n m) (y : LV n) (N : ℕ) (ε : ℝ)
    (μ : ℕ → LV n) (J : ℕ → Fin m) : Prop where
  best : ∀ k < N, ∀ j, |lrC X y (μ k) j| ≤ |lrC X y (μ k) (J k)|
  move : ∀ k < N, μ (k+1) = lrPlus (μ k) ε
    (lrMul (lrSign (lrC X y (μ k) (J k))) (X (J k)))

noncomputable def lrFreq (J : ℕ → Fin m) (N : ℕ) (j : Fin m) : ℝ :=
  (((range N).filter (fun k => J k = j)).card : ℝ)/N

lemma lrShift {X : LX n m} {y : LV n} {N : ℕ} {ε : ℝ}
    {μ : ℕ → LV n} {J : ℕ → Fin m} (h : lrSteps X y N ε μ J)
    (hx : lrDesign X) (he : 0 < ε) (j : Fin m) (k : ℕ) (hk : k ≤ N) :
    |lrC X y (μ k) j - lrC X y (μ 0) j| ≤ k*ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := ih (Nat.le_of_succ_le hk)
    have hu := lrSquareCauchy (hx.1 j).2 (X (J k))
    rw [(hx.1 (J k)).2] at hu
    have hb : |lrDot (X j) (X (J k))| ≤ 1 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
    have hs (x : ℝ) : |lrSign x| ≤ 1 := by unfold lrSign; split_ifs <;> norm_num
    rw [h.move k hk,lrLineC,lrDotMul,sub_right_comm,Nat.cast_succ,add_mul,one_mul]
    apply (abs_sub _ _).trans
    apply add_le_add ht
    rw [abs_mul,abs_of_pos he,abs_mul]
    exact mul_le_of_le_one_right he.le (mul_le_one₀ (hs _) (abs_nonneg _) hb)

lemma lrGap {m : ℕ} (c : LV m) {C : ℝ} (hm : lrMax c C) :
    ∃ δ : ℝ, 0 < δ ∧ (0 < C → δ ≤ C) ∧ ∀ j, |c j| ≠ C → δ ≤ C - |c j| := by
  classical
  let s := insert (if 0 < C then C else 1) ((univ.filter (fun j => |c j| ≠ C)).image
    (fun j => C - |c j|))
  have hs : s.Nonempty := insert_nonempty _ _
  refine ⟨s.min' hs,?_,?_,?_⟩
  · have hi := min'_mem s hs
    rcases mem_insert.mp hi with e|e
    · rw [e]; split_ifs <;> first | assumption | norm_num
    · obtain ⟨j,hj,ej⟩ := mem_image.mp e
      rw [←ej]
      exact sub_pos.mpr (lt_of_le_of_ne (hm.1 j) (mem_filter.mp hj).2)
  · intro hc
    apply min'_le
    simp [s,hc]
  · intro j hj
    apply min'_le
    exact mem_insert_of_mem (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩)

lemma lrSignStays {x z : ℝ} (h : |z-x| < |x|) : lrSign z = lrSign x := by
  rcases lt_trichotomy 0 x with t|t|t
  · rw [abs_of_pos t] at h
    have hz : 0 < z := by linarith [(abs_lt.mp h).1]
    simp [lrSign,t,hz]
  · rw [←t,abs_zero] at h; exact (not_lt_of_ge (abs_nonneg _) h).elim
  · rw [abs_of_neg t] at h
    have hz : z < 0 := by linarith [(abs_lt.mp h).2]
    simp [lrSign,t,hz,not_lt.mpr hz.le,not_lt.mpr t.le]

lemma lrStable (X : LX n m) (y u : LV n) (C : ℝ) (N : ℕ)
    (hx : lrDesign X) (hm : lrMax (lrC X y u) C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ (μ : ℕ → LV n) (J : ℕ → Fin m), μ 0 = u → lrSteps X y N ε μ J →
      ∀ k < N, |lrC X y u (J k)| = C ∧
        lrSign (lrC X y (μ k) (J k)) = lrSign (lrC X y u (J k)) := by
  obtain ⟨d,hd,hdc,hg⟩ := lrGap _ hm
  refine ⟨d/(2*((N:ℝ)+1)),by positivity,?_⟩
  intro ε he he' μ J h0 h k hk
  by_cases hp : 0 < C
  · have ht : 2*((k:ℝ)*ε) < d := by
      have h1 := (lt_div_iff₀ (show (0:ℝ) < 2*((N:ℝ)+1) by positivity)).mp he'
      have h2 : (k:ℝ) ≤ N := by exact_mod_cast hk.le
      nlinarith
    have sh (j : Fin m) : |lrC X y (μ k) j - lrC X y u j| ≤ k*ε := by
      rw [←h0]; exact lrShift h hx he j k hk.le
    have st (j : Fin m) := (abs_abs_sub_abs_le_abs_sub _ _).trans (sh j)
    have ha : |lrC X y u (J k)| = C := by
      by_contra hn
      obtain ⟨i,hi⟩ := hm.2
      linarith [hg (J k) hn,(abs_le.mp (st i)).1,(abs_le.mp (st (J k))).2,h.best k hk i]
    refine ⟨ha,lrSignStays ?_⟩
    rw [ha]; exact (sh _).trans_lt (by linarith [hdc hp])
  · have hzero (i : Fin m) : lrC X y u i = 0 :=
      abs_nonpos_iff.mp ((hm.1 i).trans (le_of_not_gt hp))
    have hz : μ k = u := by
      induction k with
      | zero => exact h0
      | succ k ih =>
        rw [h.move k (Nat.lt_of_succ_lt hk),ih (Nat.lt_of_succ_lt hk),hzero]
        funext i; simp [lrPlus,lrMul,lrSign]
    exact ⟨le_antisymm (hm.1 _) ((le_of_not_gt hp).trans (abs_nonneg _)), by rw [hz]⟩

def claim_15 : Prop := ∀ (n m : ℕ) (X : LX n m) (y u : LV n) (C : ℝ) (N : ℕ),
    lrDesign X → lrCentered y → lrMax (lrC X y u) C → 0 < N →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
    ∀ (μ : ℕ → LV n) (J : ℕ → Fin m), μ 0 = u → lrSteps X y N ε μ J →
    ∀ j, 0 < lrFreq J N j → |lrC X y u j| = C

theorem prove_claim_15 : claim_15 := by
  intro n m X y u C N hx _ hm _
  obtain ⟨d,hd,h⟩ := lrStable X y u C N hx hm
  refine ⟨d,hd,?_⟩
  intro ε he he' μ J h0 hs j hj
  by_contra hn
  have heq : (range N).filter (fun k => J k = j) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨hk,hj⟩ := mem_filter.mp hk
    apply hn
    rw [←hj]; exact (h ε he he' μ J h0 hs k (mem_range.mp hk)).1
  simp [lrFreq,heq] at hj

def lrMeet (X : LX n m) (y μ u : LV n) (C a t : ℝ) (j : Fin m) :=
  t * (a - lrDot (X j) u) = C - lrC X y μ j ∨
  t * (a + lrDot (X j) u) = C + lrC X y μ j

def claim_31 : Prop := ∀ (n m k : ℕ) (X : LX n m) (y μ : LV n)
    (I : Finset (Fin m)) (s z : LV m) (C a g : ℝ),
    lrDesign X → lrCentered y → lrAt X y k μ → lrCurrent X y μ I s z C a →
    I ≠ univ → lrAdvance X y μ (lrDir X s z a) I C a g →
    let u := lrDir X s z a
    let q := fun t => lrC X y (lrPlus μ t u)
    (∀ j, j ∉ I → ∀ σ : ℝ, |σ| = 1 → a - σ * lrDot (X j) u ≠ 0 →
      let t := (C - σ * lrC X y μ j)/(a - σ * lrDot (X j) u)
      σ * q t j = C - t*a) ∧
    IsLeast {t : ℝ | 0 < t ∧ ∃ j, j ∉ I ∧ ∃ M, lrMax (q t) M ∧ |q t j| = M} g ∧
    lrMax (q g) (C-g*a) ∧
    ∀ j, j ∉ I → lrMeet X y μ u C a g j →
      ∀ i, (|q g i| = C-g*a ↔ i ∈ insert j I)

noncomputable def tieX : LX 4 3 :=
  ![![(1:ℝ)/2,1/2,-1/2,-1/2], ![(1:ℝ)/2,-1/2,1/2,-1/2], ![(1:ℝ)/2,-1/2,-1/2,1/2]]
noncomputable def tieY : LV 4 := ![2,0,-1,-1]
noncomputable def tieZ : LV 3 := ![1,0,0]
noncomputable def tieS : LV 3 := ![1,1,1]

lemma tieXDesign : lrDesign tieX := by
  constructor
  · intro j
    fin_cases j <;> norm_num [tieX,lrSq,lrDot,lrCentered,Fin.sum_univ_succ]
  · intro b hb
    have ha := congrFun hb 0
    have hc := congrFun hb 1
    have hd := congrFun hb 2
    norm_num [lrFit,tieX,Fin.sum_univ_succ] at ha hc hd
    funext i
    fin_cases i <;> norm_num <;> linarith
lemma tieYcenter : lrCentered tieY := by
  norm_num [lrCentered,tieY,Fin.sum_univ_succ]
lemma tieYne : tieY ≠ 0 := by
  intro h
  have := congrFun h 0
  norm_num [tieY] at this
lemma tieXCurrent : lrCurrent tieX tieY 0 {0} tieS tieZ 2 1 := by
  refine ⟨⟨singleton_nonempty _,?_,?_,?_,by norm_num,?_⟩,by norm_num,?_,?_⟩
  · simp [tieS]
  · intro j
    fin_cases j <;> norm_num [tieZ]
  · simp only [mem_singleton,forall_eq]
    norm_num [lrSigned,tieX,tieS,lrMul,lrDot,lrFit,tieZ,Fin.sum_univ_succ]
  · norm_num [tieZ,Fin.sum_univ_succ]
  · simp only [mem_singleton,forall_eq]
    norm_num [lrC,lrDot,tieX,tieY,tieS,Fin.sum_univ_succ]
  · intro j
    fin_cases j <;> norm_num [lrC,lrDot,tieX,tieY,tieS,Fin.sum_univ_succ]
lemma tieXDir : lrDir tieX tieS tieZ 1 = tieX 0 := by
  funext i
  fin_cases i <;> norm_num [lrDir,lrSigned,tieX,tieS,tieZ,lrMul,lrFit,Fin.sum_univ_succ]
lemma tieXStep : lrAdvance tieX tieY 0 (lrDir tieX tieS tieZ 1) {0} 2 1 1 := by
  rw [tieXDir]
  right
  constructor
  · intro h
    have : (1 : Fin 3) ∈ ({0} : Finset (Fin 3)) := h.symm ▸ mem_univ _
    simp at this
  · constructor
    · refine ⟨by norm_num,1,by decide,Or.inl ?_⟩
      norm_num [lrC,lrDot,tieX,tieY,Fin.sum_univ_succ]
    · intro t ht
      obtain ⟨_,j,hj,he⟩ := ht
      fin_cases j
      · simp at hj
      all_goals
        norm_num [lrC,lrDot,tieX,tieY,Fin.sum_univ_succ] at he
        rcases he with h|h <;> linarith

-- Two distinct predictors attain the first positive minimum together.
theorem refute_claim_31 : ¬ claim_31 := by
  intro h
  have he : ({0} : Finset (Fin 3)) ≠ univ := by decide
  have hm : lrMeet tieX tieY 0 (lrDir tieX tieS tieZ 1) 2 1 1 1 := by
    rw [tieXDir]; left
    norm_num [lrC,lrDot,tieX,tieY,Fin.sum_univ_succ]
  have eq := (h 4 3 0 tieX tieY 0 {0} tieS tieZ 2 1 1 tieXDesign tieYcenter
    lrAt.start tieXCurrent he tieXStep).2.2.2 1 (by decide) hm 2
  have ht : (2 : Fin 3) ∈ insert 1 ({0} : Finset (Fin 3)) := by
    apply eq.mp
    rw [tieXDir]
    norm_num [lrC,lrPlus,lrDot,tieX,tieY,Fin.sum_univ_succ]
  exact (by decide : (2 : Fin 3) ∉ insert 1 ({0} : Finset (Fin 3))) ht

-- At t=1 a genuine knot in the full-rank two-predictor example.
noncomputable def lrArcX (t : ℝ) : LV 2 := ![(t+1)/2,(t-1)/2]

lemma lrLossX (b : LV 2) : lrLoss lrY (lrFit lrX b) =
    (2-b 0)^2 + (1-b 1)^2 := by
  norm_num [lrLoss,lrSq,lrDot,lrY,lrFit,lrX,Fin.sum_univ_succ]
  ring

lemma lrFaceX : lrFace lrX lrY lrArcX univ 1 3 := by
  refine ⟨lrXDesign,lrYcenter,by norm_num,by norm_num,?_,?_,?_⟩
  · refine ⟨![2,1],⟨by simp,?_⟩,by norm_num [lrT,Fin.sum_univ_succ]⟩
    intro j _
    fin_cases j <;> norm_num [lrC,lrFit,lrDot,lrY,lrX,Fin.sum_univ_succ]
  · intro t ht
    obtain ⟨hl,hr⟩ := ht
    constructor
    · norm_num [lrArcX,lrT,Fin.sum_univ_succ,abs_of_nonneg (show 0 ≤ (t+1)/2 by linarith),
        abs_of_nonneg (show 0 ≤ (t-1)/2 by linarith)]
      linarith
    · intro z hz
      norm_num [lrT,Fin.sum_univ_succ] at hz
      have ha : z 0 + z 1 ≤ t := by linarith [le_abs_self (z 0),le_abs_self (z 1)]
      rw [lrLossX,lrLossX]
      norm_num [lrArcX]
      nlinarith [sq_nonneg (z 0-(t+1)/2),sq_nonneg (z 1-(t-1)/2),
        mul_nonneg (show 0 ≤ 3-t by linarith) (sub_nonneg.mpr ha)]
  · intro t ht j
    fin_cases j <;> norm_num [lrArcX] <;> linarith [ht.1]

def lrKnot (X : LX n m) (y : LV n) (b : ℝ → LV m) (I : Finset (Fin m))
    (L R : ℝ) := lrFace X y b I L R ∧ (L = 0 ∨
      ¬ ∃ r : ℝ, r < L ∧ ∃ v, lrFace X y v I r R)

lemma lrKnotX : lrKnot lrX lrY lrArcX univ 1 3 := by
  refine ⟨lrFaceX,Or.inr ?_⟩
  rintro ⟨r,hr,v,h⟩
  have he := lrUnique lrXDesign (h.feasible 1 ⟨hr.le,by norm_num⟩)
    (lrFaceX.feasible 1 ⟨le_rfl,by norm_num⟩)
  have hn := (h.support 1 ⟨hr,by norm_num⟩ 1).mp (mem_univ 1)
  norm_num [he,lrArcX] at hn

lemma lrMaxX : lrMax (lrC lrX lrY (lrFit lrX (lrArcX 1))) 1 := by
  constructor
  · intro j
    fin_cases j <;> norm_num [lrC,lrFit,lrArcX,lrDot,lrX,lrY,Fin.sum_univ_succ]
  · exact ⟨0,by norm_num [lrC,lrFit,lrArcX,lrDot,lrX,lrY,Fin.sum_univ_succ]⟩

-- One-sided derivative of the l1 cost in (5.37), signs in original coordinates.
noncomputable def lrDT (b d : LV m) : ℝ :=
  ∑ j, if b j = 0 then |d j| else lrSign (b j) * d j
noncomputable def lrDS (X : LX n m) (y : LV n) (b d : LV m) :=
  -2 * lrDot (lrC X y (lrFit X b)) d

def lrUnrestrictedSlope : Prop := ∀ (n m : ℕ) (X : LX n m) (y : LV n)
    (b : ℝ → LV m) (I : Finset (Fin m)) (L R C : ℝ) (d : LV m),
    lrKnot X y b I L R → lrMax (lrC X y (lrFit X (b L))) C →
    let D := lrDT (b L) d
    let v := -lrDS X y (b L) d / D
    D ≠ 0 → v ≤ 2*C ∧ (v = 2*C →
      (∀ j, b L j = 0 → |lrC X y (lrFit X (b L)) j| ≠ C → d j = 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Set.Ioo (0:ℝ) δ,
        let w := lrPlus (b L) γ d
        let ΔT := lrT w - lrT (b L)
        lrLoss y (lrFit X w) - lrLoss y (lrFit X (b L)) =
          -2*C*ΔT + lrSq (lrMul D⁻¹ (lrFit X d))*ΔT^2)

theorem lrUnrestrictedSlope_refutation : ¬ lrUnrestrictedSlope := by
  intro h
  have hi := h 4 2 lrX lrY lrArcX univ 1 3 1 ![-2,-1] lrKnotX lrMaxX
  norm_num [lrDT,lrDS,lrSign,lrC,lrFit,lrArcX,lrDot,lrX,lrY,Fin.sum_univ_succ] at hi

lemma lrLocalT (b d : LV m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g ∈ Set.Ioo (0:ℝ) δ,
      lrT (lrPlus b g d) - lrT b = g * lrDT b d := by
  classical
  let p := fun j => |b j| / (|d j| + 1)
  let s := insert 1 ((univ.filter (fun j => b j ≠ 0)).image p)
  have hs : s.Nonempty := insert_nonempty _ _
  refine ⟨s.min' hs,?_,?_⟩
  · rcases mem_insert.mp (min'_mem s hs) with e|e
    · rw [e]; norm_num
    · obtain ⟨j,hj,ej⟩ := mem_image.mp e
      rw [←ej]
      exact div_pos (abs_pos.mpr (mem_filter.mp hj).2) (by positivity)
  intro g hg
  unfold lrT lrDT
  rw [←sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [lrPlus]
  split_ifs with hz
  · simp [hz,abs_mul,abs_of_pos hg.1]
  · have hp : g < p j := hg.2.trans_le (min'_le _ _ (mem_insert_of_mem
        (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩)))
    have hu := (lt_div_iff₀ (by positivity : 0 < |d j| + 1)).mp hp
    have ht : |g*d j| < |b j| := by rw [abs_mul,abs_of_pos hg.1]; linarith [hg.1]
    rcases lt_or_gt_of_ne hz with h|h
    · rw [abs_of_neg h] at ht
      rw [abs_of_neg (show b j+g*d j < 0 by linarith [(abs_lt.mp ht).2]),abs_of_neg h]
      simp [lrSign,h,not_lt.mpr h.le] <;> ring
    · rw [abs_of_pos h] at ht
      rw [abs_of_pos (show 0 < b j+g*d j by linarith [(abs_lt.mp ht).1]),abs_of_pos h]
      simp [lrSign,h]

lemma lrLossSlope (X : LX n m) (y : LV n) (b d : LV m) (g : ℝ) :
    lrLoss y (lrFit X (lrPlus b g d)) - lrLoss y (lrFit X b) =
    lrDS X y b d * g + lrSq (lrFit X d)*g^2 := by
  rw [lrFitAdd,lrExpand,lrAdj]
  unfold lrDS
  rw [lrDotComm (lrC X y (lrFit X b))]
  rfl

-- Forward budget formulation, with the direction of increasing T explicit.
lemma lrForward14 {X : LX n m} {y : LV n} {b : ℝ → LV m}
    {I : Finset (Fin m)} {L R C : ℝ} (d : LV m)
    (h : lrKnot X y b I L R) (hm : lrMax (lrC X y (lrFit X (b L))) C)
    (hD : 0 < lrDT (b L) d) :
    let D := lrDT (b L) d
    let v := -lrDS X y (b L) d / D
    v ≤ 2*C ∧ (v = 2*C →
      (∀ j, b L j = 0 → |lrC X y (lrFit X (b L)) j| ≠ C → d j = 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Set.Ioo (0:ℝ) δ,
        let w := lrPlus (b L) γ d
        let ΔT := lrT w - lrT (b L)
        lrLoss y (lrFit X w) - lrLoss y (lrFit X (b L)) =
          -2*C*ΔT + lrSq (lrMul D⁻¹ (lrFit X d))*ΔT^2) := by
  let c := lrC X y (lrFit X (b L))
  let dt := fun j => if b L j = 0 then |d j| else lrSign (b L j)*d j
  have hi (j : Fin m) : 0 ≤ C*dt j - c j*d j := by
    dsimp [dt]
    split_ifs with hj
    · apply sub_nonneg.mpr
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hm.1 j) (abs_nonneg _)
    · have he : c j = C*lrSign (b L j) :=
        (prove_lrInterior12 n m X y (b L) L C h.1.design h.1.cy
           (h.1.feasible _ ⟨le_rfl,h.1.span⟩) hm).1 j hj
      rw [he,mul_assoc,sub_self]
  have hsum : ∑ j, (C*dt j-c j*d j) = C*lrDT (b L) d - lrDot c d := by
    rw [sum_sub_distrib,←mul_sum]; rfl
  dsimp only
  constructor
  · apply (div_le_iff₀ hD).mpr
    unfold lrDS
    have hi' := sum_nonneg (s:=univ) (fun j _ => hi j)
    rw [hsum] at hi'
    change -(-2*lrDot c d) ≤ _
    linarith
  intro he
  have hv := (div_eq_iff hD.ne').mp he
  constructor
  · intro j hj hn
    by_contra hd
    have hlt : c j*d j < C*dt j := by
      apply (le_abs_self _).trans_lt
      simp only [abs_mul,dt,if_pos hj]
      exact mul_lt_mul_of_pos_right (lt_of_le_of_ne (hm.1 j) hn) (abs_pos.mpr hd)
    have hs := single_le_sum (f:=fun i => C*dt i-c i*d i) (fun i _ => hi i) (mem_univ j)
    rw [hsum] at hs
    change -(-2*lrDot c d) = _ at hv
    linarith
  · obtain ⟨δ,hδ,hg⟩ := lrLocalT (b L) d
    refine ⟨δ,hδ,?_⟩
    intro g hγ
    rw [lrLossSlope,hg g hγ,lrMulSq,show lrDS X y (b L) d = -2*C*lrDT (b L) d by linarith]
    field_simp
    <;> ring

lemma lrStartSign {X : LX n m} {y : LV n} {b : ℝ → LV m}
    {I : Finset (Fin m)} {L R a : ℝ} (h : lrFace X y b I L R)
    {s z : LV m} (hs : lrOrient X y (b L) I s) (ha : lrAngle X I s z a)
    {j : Fin m} (hj : j ∈ I) (he : b L j = 0) :
    0 < a*z j ∧ lrSign (lrSlope s z a j) = s j := by
  obtain ⟨t,htl,htr⟩ := exists_between h.span
  have ht : t ∈ Set.Ioo L R := ⟨htl,htr⟩
  have ht' : t ∈ Set.Ico L R := ⟨htl.le,htr⟩
  have ho := lrOrientSame h ⟨le_rfl,h.span⟩ ht' hs
  obtain ⟨C,hc⟩ := lrMaxExists (lrC X y (lrFit X (b t))) j
  have hp := lrFacePos h ht' hc
  have hn := (h.support _ ht j).mp hj
  have hg := (prove_lrInterior12 n m X y (b t) t C h.design h.cy (h.feasible _ ht') hc).2 hp j hn
  rw [←ho j hj] at hg
  have hb := congrFun (lrCoefficientLine h ht ho ha) j
  simp only [lrPlus,he,zero_add,lrSlope] at hb
  rw [hb] at hg
  have hw : 0 < a*z j := by
    by_contra! hneg
    rcases ha.signs j hj with es|es
    · rw [es,one_mul] at hg
      have ht0 := mul_nonpos_of_nonneg_of_nonpos (mul_pos ha.pos (sub_pos.mpr htl)).le hneg
      unfold lrSign at hg
      split_ifs at hg <;> linarith
    · rw [es,neg_one_mul] at hg
      have ht0 := mul_nonneg (mul_pos ha.pos (sub_pos.mpr htl)).le (neg_nonneg.mpr hneg)
      unfold lrSign at hg
      split_ifs at hg <;> linarith
  refine ⟨hw,?_⟩
  rcases ha.signs j hj with es|es <;> simp [lrSlope,lrSign,es,hw,not_lt.mpr hw.le]

lemma lrSupportDot {X : LX n m} {y : LV n} {b : ℝ → LV m}
    {I : Finset (Fin m)} {L R a C : ℝ} (h : lrFace X y b I L R)
    {s z : LV m} (hs : lrOrient X y (b L) I s) (ha : lrAngle X I s z a)
    (hm : lrMax (lrC X y (lrFit X (b L))) C)
    (j : Fin m) (hj : lrC X y (lrFit X (b L)) j = s j*C) (hj' : s j = 1 ∨ s j = -1) :
    a ≤ lrDot (lrSigned X s j) (lrDir X s z a) := by
  obtain ⟨t,htl,htr⟩ := exists_between h.span
  have ht : t ∈ Set.Ioo L R := ⟨htl,htr⟩
  have ht' : t ∈ Set.Ico L R := ⟨htl.le,htr⟩
  have ho := lrOrientSame h ⟨le_rfl,h.span⟩ ht' hs
  obtain ⟨D,hd⟩ := lrMaxExists (lrC X y (lrFit X (b t))) j
  have h0 := abs_le.mp (hd.1 j)
  rw [lrFaceDrop h ht ho ha hm hd,prove_claim_11 n m X y b I L R h t ht s z a ho ha,
    lrLineC,hj] at h0
  unfold lrSigned
  rw [lrMulDot]
  apply le_of_mul_le_mul_left _ (mul_pos ha.pos (sub_pos.mpr htl))
  rcases hj' with es|es <;> rw [es] at h0 ⊢ <;> linarith [h0.1,h0.2]

def auxDisplay78 : Prop := ∀ (n m : ℕ) (X : LX n m) (y : LV n)
    (b : ℝ → LV m) (L R C : ℝ) (I J : Finset (Fin m)) (s z w : LV m) (a e : ℝ),
    lrKnot X y b I L R → lrMax (lrC X y (lrFit X (b L))) C →
    lrOrient X y (b L) I s → lrAngle X I s z a →
    lrOrient X y (b L) J s → lrAngle X J s w e →
    (∀ j, b L j ≠ 0 → j ∈ J) →
    (∀ j ∈ J, b L j = 0 → |lrC X y (lrFit X (b L)) j| = C) →
    (∀ j ∈ J, b L j = 0 → 0 < e*w j) → a ≤ e

theorem auxprove_Display78 : auxDisplay78 := by
  intro n m X y b L R C I J s z w a e hk hm ho ha hp hb _ h2 h3
  have h := hk.1
  obtain ⟨t,htl,htr⟩ := exists_between h.span
  have hti : t ∈ Set.Ioo L R := ⟨htl,htr⟩
  have hs := lrOrientSame h ⟨le_rfl,h.span⟩ ⟨htl.le,htr⟩ ho
  let u := lrDir X s z a
  have point (j : Fin m) : e*w j*a ≤ e*w j*lrDot (lrSigned X s j) u := by
    by_cases hj : j ∈ I
    · rw [show lrDot (lrSigned X s j) u = a from lrAngleEq ha hj]
    by_cases hj' : j ∈ J
    · have hz : b L j = 0 := by
        by_contra hn
        exact hj (lrInitialSupport h hti hs ha hn)
      have hc : lrC X y (lrFit X (b L)) j = s j*C := by
        have hc' := h2 j hj' hz
        rw [hp j hj',←hc']
        generalize lrC X y (lrFit X (b L)) j = x
        rcases lt_trichotomy x 0 with hl|hl|hl
        · simp [lrSign,hl,not_lt.mpr hl.le,abs_of_neg hl]
        · simp [hl]
        · simp [lrSign,hl,abs_of_pos hl]
      exact mul_le_mul_of_nonneg_left (lrSupportDot h ho ha hm j hc (hb.signs j hj')) (h3 j hj' hz).le
    · simp [hb.off j hj']
  have dot : lrDot (lrDir X s w e) u ≤ 1 := by
    have hu := lrSquareCauchy (lrAngleUnit hb) u
    have hu' : lrSq u = 1 := lrAngleUnit ha
    nlinarith
  have agg := sum_le_sum (s:=univ) (fun j _ => point j)
  rw [←sum_mul,←mul_sum] at agg
  have hh : e*(∑ j,w j)*a ≤ 1 := by
    apply agg.trans
    unfold lrDir at dot
    rw [lrAdj] at dot
    exact dot
  calc
    a = e*(e*(∑ j,w j)*a) := by
      rw [show e*(e*(∑ j,w j)*a) = (e^2*(∑ j,w j))*a by ring,hb.scale,one_mul]
    _ ≤ e := mul_le_of_le_one_right hb.pos.le hh

open Finset
open scoped Classical
abbrev lsrV (n : ℕ) := Fin n → ℝ
abbrev lsrX (n m : ℕ) := Fin m → lsrV n
abbrev lsrA (m : ℕ) := Finset (Fin m)
variable {n m : ℕ}

noncomputable def lsrDot (a b : lsrV n) := ∑ i, a i * b i
noncomputable def lsrMix (X : lsrX n m) (A : lsrA m) (p : lsrV m) : lsrV n :=
  fun i => ∑ j ∈ A, p j * X j i
noncomputable def lsrFit (X : lsrX n m) (p : lsrV m) := lsrMix X univ p
noncomputable def lsrScale (a : ℝ) (x : lsrV n) : lsrV n := fun i => a*x i
noncomputable def lsrRay (x : lsrV n) (t : ℝ) (v : lsrV n) : lsrV n := x + lsrScale t v
noncomputable def lsrLoss (r : lsrV n) := lsrDot r r
noncomputable def lsrL (p : lsrV m) := ∑ j, |p j|
noncomputable def lsrSign (a : ℝ) : ℝ := if a < 0 then -1 else if 0 < a then 1 else 0
noncomputable def lsrSigns (c : lsrV m) : lsrV m := fun j => lsrSign (c j)
noncomputable def lsrFlip (X : lsrX n m) (s : lsrV m) : lsrX n m :=
  fun j => lsrScale (s j) (X j)
noncomputable def lsrCorr (X : lsrX n m) (r : lsrV n) : lsrV m := fun j => lsrDot (X j) r
def lsrSup (c : lsrV m) (C : ℝ) := (∀ j, |c j| ≤ C) ∧ ∃ j, |c j| = C
def lsrSpans (X : lsrX n m) (A : lsrA m) (v : lsrV n) := ∃ p, v = lsrMix X A p
def lsrProj (X : lsrX n m) (A : lsrA m) (y q : lsrV n) :=
  lsrSpans X A q ∧ ∀ j ∈ A, lsrDot (X j) (y-q) = 0
def lsrCen (v : lsrV n) := ∑ i, v i = 0
def lsrFull (X : lsrX n m) := ∀ (A : lsrA m) (p q : lsrV m),
  lsrMix X A p = lsrMix X A q → ∀ j ∈ A, p j = q j
def lsrDesign (X : lsrX n m) :=
  0 < m ∧ (∀ j, lsrCen (X j) ∧ lsrLoss (X j) = 1) ∧ lsrFull X
def lsrOrth (X : lsrX n m) := ∀ i j, i ≠ j → lsrDot (X i) (X j) = 0
noncomputable def lsrSupport (p : lsrV m) : lsrA m := univ.filter fun j => p j ≠ 0
noncomputable def lsrActive (c : lsrV m) (C : ℝ) : lsrA m := univ.filter fun j => |c j| = C
def lsrSignedOn (s : lsrV m) (A : lsrA m) := ∀ j ∈ A, |s j| = 1

-- g is the unique solution on A of the Gram equations G_A g = 1_A.
-- Outside A its coordinates are unused.
structure lsrFace (X : lsrX n m) (A : lsrA m) (g : lsrV m) : Prop where
  ne : A.Nonempty
  gram : ∀ j ∈ A, lsrDot (X j) (lsrMix X A g) = 1
noncomputable def lsrGauge (A : lsrA m) (g : lsrV m) : ℝ := (Real.sqrt (∑ j ∈ A, g j))⁻¹
noncomputable def lsrW (A : lsrA m) (g : lsrV m) := lsrScale (lsrGauge A g) g
noncomputable def lsrDir (X : lsrX n m) (A : lsrA m) (g : lsrV m) :=
  lsrMix X A (lsrW A g)
noncomputable def lsrNear (X : lsrX n m) (A : lsrA m) (g : lsrV m) :=
  lsrScale (lsrGauge A g) (lsrDir X A g)
def lsrAffine (X : lsrX n m) (A : lsrA m) (v : lsrV n) :=
  ∃ p, ∑ j ∈ A, p j = 1 ∧ v = lsrMix X A p
def lsrCone (X : lsrX n m) (A : lsrA m) (v : lsrV n) :=
  ∃ p, (∀ j ∈ A, 0 ≤ p j) ∧ v = lsrMix X A p
def lsrSimplex (X : lsrX n m) (A : lsrA m) (v : lsrV n) :=
  ∃ p, (∀ j ∈ A, 0 ≤ p j) ∧ ∑ j ∈ A, p j = 1 ∧ v = lsrMix X A p
def lsrPC (X : lsrX n m) := ∀ (A : lsrA m) (s g : lsrV m),
  lsrSignedOn s A → lsrFace (lsrFlip X s) A g → ∀ j ∈ A, 0 < g j
def lsrLasso (X : lsrX n m) (y : lsrV n) (t : ℝ) (b : lsrV m) :=
  lsrL b ≤ t ∧ ∀ p, lsrL p ≤ t → lsrLoss (y-lsrFit X b) ≤ lsrLoss (y-lsrFit X p)

lemma lsrDotComm (x y : lsrV n) : lsrDot x y = lsrDot y x := by
  unfold lsrDot
  simp_rw [mul_comm]
lemma lsrDotMix (X : lsrX n m) (A : lsrA m) (p : lsrV m) (y : lsrV n) :
    lsrDot (lsrMix X A p) y = ∑ j ∈ A, p j * lsrDot (X j) y := by
  unfold lsrDot lsrMix
  simp_rw [sum_mul, mul_sum,mul_assoc]
  rw [sum_comm]
lemma lsrDotScale (x y : lsrV n) (a : ℝ) :
    lsrDot (lsrScale a x) y = a * lsrDot x y := by
  simp [lsrDot,lsrScale,mul_sum,mul_assoc]
lemma lsrMixScale (X : lsrX n m) (A : lsrA m) (p : lsrV m) (t : ℝ) :
    lsrMix X A (lsrScale t p) = lsrScale t (lsrMix X A p) := by
  ext i
  simp [lsrMix,lsrScale,mul_sum,mul_assoc]
lemma lsrDotSub (x y z : lsrV n) : lsrDot x (y-z) = lsrDot x y - lsrDot x z := by
  simp [lsrDot,mul_sub,sum_sub_distrib]
lemma lsrZero (x : lsrV n) : 0 ≤ lsrLoss x := by
  unfold lsrLoss lsrDot
  exact sum_nonneg (s:=univ) (fun i _ => mul_self_nonneg (x i))
lemma lsrLossEq (x y : lsrV n) :
    lsrLoss (x-y) = lsrLoss x - 2 * lsrDot x y + lsrLoss y := by
  unfold lsrLoss lsrDot
  rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

lemma lsrLossZero (x : lsrV n) (h : lsrLoss x = 0) : x = 0 := by
  funext i
  have he : x i * x i ≤ lsrLoss x :=
    single_le_sum (f:=fun j => x j * x j) (fun j _ => mul_self_nonneg _) (mem_univ i)
  change x i = 0
  nlinarith
lemma lsrScaleLoss (x : lsrV n) (a : ℝ) : lsrLoss (lsrScale a x) = a^2 * lsrLoss x := by
  unfold lsrLoss lsrDot lsrScale
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring
lemma lsrFacePos {X : lsrX n m} {A : lsrA m} {g : lsrV m} (h : lsrFace X A g) :
    0 < ∑ j ∈ A, g j := by
  have hs : lsrLoss (lsrMix X A g) = ∑ j ∈ A, g j := by
    rw [lsrLoss,lsrDotMix]
    apply sum_congr rfl
    intro i hi
    rw [h.gram i hi,mul_one]
  rw [←hs]
  apply lt_of_le_of_ne (lsrZero _)
  intro he
  obtain ⟨j,hj⟩ := h.ne
  have h1 := h.gram j hj
  rw [lsrLossZero _ he.symm] at h1
  simp [lsrDot] at h1
lemma lsrGaugePos {X : lsrX n m} {A : lsrA m} {g : lsrV m} (h : lsrFace X A g) :
    0 < lsrGauge A g := inv_pos.mpr (Real.sqrt_pos.2 (lsrFacePos h))
lemma lsrFactor {X : lsrX n m} {A : lsrA m} {g : lsrV m} (h : lsrFace X A g) :
    lsrGauge A g ^ 2 * (∑ j ∈ A, g j) = 1 := by
  rw [lsrGauge,inv_pow,Real.sq_sqrt (lsrFacePos h).le,inv_mul_cancel₀ (lsrFacePos h).ne']
lemma lsrEqual {X : lsrX n m} {A : lsrA m} {g : lsrV m} (h : lsrFace X A g)
    {j : Fin m} (hj : j ∈ A) :
    lsrDot (X j) (lsrDir X A g) = lsrGauge A g := by
  rw [lsrDir,lsrW,lsrMixScale,lsrDotComm,lsrDotScale,lsrDotComm,h.gram j hj,mul_one]
lemma lsrUnit {X : lsrX n m} {A : lsrA m} {g : lsrV m} (h : lsrFace X A g) :
    lsrLoss (lsrDir X A g) = 1 := by
  unfold lsrDir lsrW
  rw [lsrMixScale,lsrScaleLoss,lsrLoss,lsrDotMix,← lsrFactor h]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [h.gram j hj,mul_one]
def auxCheck29 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (A : lsrA m) (s g : lsrV m),
  lsrDesign X → lsrSignedOn s A → lsrFace (lsrFlip X s) A g →
  0 < lsrGauge A g ∧ (∀ j ∈ A, lsrDot (lsrFlip X s j) (lsrDir (lsrFlip X s) A g) = lsrGauge A g)
  ∧ lsrLoss (lsrDir (lsrFlip X s) A g) = 1
theorem auxprove_Check29 : auxCheck29 := by
  intro n m X A s g _ _ h
  exact ⟨lsrGaugePos h,fun j hj => lsrEqual h hj,lsrUnit h⟩

def auxCheck28 : Prop := ∀ (n : ℕ) (X : lsrX n 2) (y p v : lsrV n), lsrDesign X → lsrCen y →
  lsrProj X univ y p → lsrCorr X (y-v) = lsrCorr X (p-v)
theorem auxprove_Check28 : auxCheck28 := by
  intro n X y p v _ _ h
  funext j
  have hz := h.2 j (mem_univ j)
  rw [lsrDotSub] at hz
  change lsrDot (X j) (y-v) = lsrDot (X j) (p-v)
  rw [lsrDotSub,lsrDotSub,sub_eq_zero.mp hz]

lemma lsrFitRay (X : lsrX n m) (b d : lsrV m) (t : ℝ) :
    lsrFit X (lsrRay b t d) = lsrRay (lsrFit X b) t (lsrFit X d) := by
  ext i
  simp [lsrFit,lsrMix,lsrRay,lsrScale,add_mul,sum_add_distrib,mul_sum,mul_assoc]
lemma lsrDiff (r v : lsrV n) (t : ℝ) :
    lsrLoss (r - lsrScale t v) - lsrLoss r = -2 * lsrDot v r * t + lsrLoss v * t^2 := by
  rw [lsrLossEq,lsrScaleLoss,lsrDotComm,lsrDotScale]
  ring
def auxCheck10 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (y : lsrV n) (b d : lsrV m) (t : ℝ),
  lsrDesign X → lsrCen y →
  let S := fun a => lsrLoss (y-lsrFit X (lsrRay b a d))
  let c := lsrCorr X (y-lsrFit X b)
  S t - S 0 = -2 * lsrDot c d * t + lsrLoss (lsrFit X d) * t^2
theorem auxprove_Check10 : auxCheck10 := by
  intro n m X y b d t _ _
  dsimp only
  have ht : lsrRay b 0 d = b := by ext i; simp [lsrRay,lsrScale]
  rw [ht,lsrFitRay]
  change lsrLoss (y - (lsrFit X b + lsrScale t (lsrFit X d))) - _ = _
  rw [←sub_sub,lsrDiff,lsrDotComm (lsrCorr _ _) d]
  have he : lsrDot (lsrFit X d) (y-lsrFit X b) = lsrDot d (lsrCorr X (y-lsrFit X b)) :=
    lsrDotMix X univ d _
  rw [he]

lemma lsrDotScaleR (x y : lsrV n) (a : ℝ) :
    lsrDot x (lsrScale a y) = a * lsrDot x y := by
  rw [lsrDotComm,lsrDotScale,lsrDotComm]
lemma lsrScaleMul (a b : ℝ) (x : lsrV n) :
    lsrScale a (lsrScale b x) = lsrScale (a*b) x := by
  ext i; simp [lsrScale,mul_assoc]
lemma lsrNearRep (X : lsrX n m) (A : lsrA m) (g : lsrV m) :
    lsrNear X A g = lsrMix X A (lsrScale (lsrGauge A g ^ 2) g) := by
  rw [lsrNear,lsrDir,lsrW,lsrMixScale,lsrScaleMul,lsrMixScale,pow_two]
lemma lsrNearAffine {X : lsrX n m} {A : lsrA m} {g : lsrV m} (h : lsrFace X A g) :
    lsrAffine X A (lsrNear X A g) := by
  refine ⟨lsrScale (lsrGauge A g ^ 2) g,?_,lsrNearRep X A g⟩
  simp only [lsrScale, ←mul_sum,lsrFactor h]
lemma lsrNearLoss {X : lsrX n m} {A : lsrA m} {g : lsrV m} (h : lsrFace X A g) :
    lsrLoss (lsrNear X A g) = lsrGauge A g ^ 2 := by
  rw [lsrNear,lsrScaleLoss,lsrUnit h,mul_one]
lemma lsrAffDot {X : lsrX n m} {A B : lsrA m} {g : lsrV m} (h : lsrFace X B g)
    (hab : A ⊆ B) {v : lsrV n} (hv : lsrAffine X A v) :
    lsrDot v (lsrNear X B g) = lsrGauge B g ^ 2 := by
  obtain ⟨p,hp,rfl⟩ := hv
  rw [lsrDotMix]
  calc
    _ = ∑ j ∈ A, p j * lsrGauge B g ^ 2 := by
      apply sum_congr rfl
      intro j hj
      rw [lsrNear,lsrDotScaleR,lsrEqual h (hab hj),pow_two]
    _ = _ := by rw [← sum_mul,hp,one_mul]
lemma lsrNearMin {X : lsrX n m} {A B : lsrA m} {g : lsrV m} (h : lsrFace X B g)
    (hab : A ⊆ B) {v : lsrV n} (hv : lsrAffine X A v) :
    lsrLoss (lsrNear X B g) ≤ lsrLoss v ∧ (lsrLoss (lsrNear X B g) = lsrLoss v → v = lsrNear X B g) := by
  have hs : lsrLoss (v-lsrNear X B g) = lsrLoss v - lsrLoss (lsrNear X B g) := by
    rw [lsrLossEq,lsrAffDot h hab hv,lsrNearLoss h]
    ring
  constructor
  · exact sub_nonneg.mp (hs ▸ lsrZero (v-lsrNear X B g))
  · intro he
    exact sub_eq_zero.mp (lsrLossZero _ (by rw [hs,he,sub_self]))
def claim_9 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (A : lsrA m) (g : lsrV m),
  lsrDesign X → lsrFace X A g →
  lsrAffine X A (lsrNear X A g) ∧ lsrLoss (lsrNear X A g) = lsrGauge A g ^ 2 ∧ 0 < lsrGauge A g ∧
  (∀ v, lsrAffine X A v →
      lsrLoss (lsrNear X A g) ≤ lsrLoss v ∧ (lsrLoss (lsrNear X A g) = lsrLoss v → v = lsrNear X A g)) ∧
  (∀ (B : lsrA m) (p : lsrV m), A ⊆ B → lsrFace X B p → lsrGauge B p ≤ lsrGauge A g) ∧
  lsrGauge A g ≤ 1 ∧ (A.card = 1 → lsrGauge A g = 1)
theorem prove_claim_9 : claim_9 := by
  intro n m X A g hx h
  have hga := lsrGaugePos h
  refine ⟨lsrNearAffine h,lsrNearLoss h,hga,fun _ hv => lsrNearMin h (Subset.rfl) hv,?_,?_,?_⟩
  · intro B p hab hb
    have hs := (lsrNearMin hb hab (lsrNearAffine h)).1
    rw [lsrNearLoss h,lsrNearLoss hb] at hs
    nlinarith [lsrGaugePos hb]
  · obtain ⟨j,hj⟩ := h.ne
    have hj' : lsrAffine X {j} (X j) := by
      refine ⟨fun _ => 1,by simp,?_⟩
      funext i
      simp [lsrMix]
    have hs := (lsrNearMin h (singleton_subset_iff.mpr hj) hj').1
    rw [lsrNearLoss h,(hx.2.1 j).2] at hs
    nlinarith
  · intro ha
    obtain ⟨j,hj⟩ := card_eq_one.mp ha
    obtain ⟨p,hp,he⟩ := lsrNearAffine h
    have ht : lsrNear X A g = X j := by
      rw [he,hj]
      rw [hj,sum_singleton] at hp
      funext i
      simp [lsrMix,hp]
    have hu := lsrNearLoss h
    rw [ht,(hx.2.1 j).2] at hu
    nlinarith

lemma lsrOrthDot {X : lsrX n m} {A : lsrA m} {v u : lsrV n}
    (hv : lsrSpans X A v) (h : ∀ j ∈ A, lsrDot (X j) u = 0) : lsrDot v u = 0 := by
  obtain ⟨p,rfl⟩ := hv
  rw [lsrDotMix]
  exact sum_eq_zero (fun j hj => by rw [h j hj,mul_zero])
lemma lsrDotSubL (x y z : lsrV n) : lsrDot (x-y) z = lsrDot x z - lsrDot y z := by
  rw [lsrDotComm,lsrDotSub, lsrDotComm z x, lsrDotComm z y]
lemma lsrSpanSub {X : lsrX n m} {A : lsrA m} {u v : lsrV n}
    (hu : lsrSpans X A u) (hv : lsrSpans X A v) : lsrSpans X A (u-v) := by
  obtain ⟨p,rfl⟩ := hu
  obtain ⟨q,rfl⟩ := hv
  refine ⟨p-q,?_⟩
  funext i; simp [lsrMix, sub_mul,sum_sub_distrib]
lemma lsrSpanScale {X : lsrX n m} {A : lsrA m} {v : lsrV n}
    (hv : lsrSpans X A v) (c : ℝ) : lsrSpans X A (lsrScale c v) := by
  obtain ⟨p,rfl⟩ := hv
  exact ⟨lsrScale c p,(lsrMixScale _ _ _ _).symm⟩
lemma lsrSpanUnique {X : lsrX n m} {A : lsrA m} {u v : lsrV n}
    (hu : lsrSpans X A u) (hv : lsrSpans X A v)
    (he : ∀ j ∈ A, lsrDot (X j) u = lsrDot (X j) v) : u = v := by
  apply sub_eq_zero.mp
  apply lsrLossZero
  exact lsrOrthDot (lsrSpanSub hu hv) (fun j hj => by rw [lsrDotSub,he j hj,sub_self])
lemma lsrNotInSpan {X : lsrX n m} {A : lsrA m} {j : Fin m} (full : lsrFull X) (hj : j ∉ A) :
    ¬lsrSpans X A (X j) := by
  rintro ⟨p,hp⟩
  let q : lsrV m := fun i => if i = j then 1 else -p i
  have hq : lsrMix X (insert j A) q = lsrMix X (insert j A) 0 := by
    funext i
    have ht : ∑ k ∈ A, q k * X k i = - ∑ k ∈ A, p k * X k i := by
      rw [←sum_neg_distrib]
      apply sum_congr rfl
      intro k hk
      have hn : k ≠ j := fun e => hj (e ▸ hk)
      simp [q,hn]
    rw [lsrMix,sum_insert hj,ht]
    have hv : X j i = ∑ k ∈ A, p k * X k i := congrFun hp i
    rw [hv]
    simp [lsrMix,q]
  have h := full _ _ _ hq j (mem_insert_self _ _)
  simp [q] at h
lemma lsrPCpos {X : lsrX n m} {A : lsrA m} {g : lsrV m}
    (h : lsrFace X A g) (hpc : lsrPC X) {j : Fin m} (hj : j ∈ A) : 0 < g j := by
  apply hpc A (fun _ => 1) g (by intro k _;simp) _ j hj
  have e : lsrFlip X (fun _ => 1) = X := by ext; simp [lsrFlip,lsrScale]
  rw [e]
  exact h
def claim_19 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (A : lsrA m) (j : Fin m)
    (g q : lsrV m) (p : lsrV n), lsrDesign X → j ∉ A →
    lsrFace X A g → lsrFace X (insert j A) q → lsrProj X A (X j) p →
    let a := lsrDot (X j) p
    a < 1 ∧ q j = (1-a)⁻¹ * (1-lsrDot (X j) (lsrDir X A g) / lsrGauge A g) ∧
    (lsrPC X → lsrDot (X j) (lsrDir X A g) < lsrGauge A g)
theorem prove_claim_19 : claim_19 := by
  intro n m X A j g q p hx hj h hq hp
  dsimp only
  have h1 : lsrDot (X j) (X j) = 1 := (hx.2.1 j).2
  have ho := lsrOrthDot hp.1 hp.2
  rw [lsrDotSub,lsrDotComm p (X j)] at ho
  have ha : lsrDot (X j) p < 1 := by
    have hpos : 0 < lsrLoss (X j-p) := by
      apply lt_of_le_of_ne (lsrZero _)
      intro hz
      exact lsrNotInSpan hx.2.2 hj ((sub_eq_zero.mp (lsrLossZero _ hz.symm)).symm ▸ hp.1)
    rw [lsrLossEq,lsrLoss,lsrLoss,h1] at hpos
    linarith
  let f := lsrMix X A g
  let u := lsrMix X (insert j A) q
  have hres : lsrDot p u = lsrDot (X j) f := by
    have he := lsrOrthDot (u:=u-f) hp.1 (by
      intro k hk
      rw [lsrDotSub,show lsrDot (X k) u = 1 from hq.gram k (mem_insert_of_mem hk),
        show lsrDot (X k) f = 1 from h.gram k hk,sub_self])
    have hh := lsrOrthDot (v:=f) (show lsrSpans X A f from ⟨g,rfl⟩) hp.2
    rw [lsrDotSub] at he hh
    rw [lsrDotComm f (X j),lsrDotComm f p] at hh
    linarith
  have hv : lsrDot u (X j-p) = q j * (1-lsrDot (X j) p) := by
    unfold u
    rw [lsrDotMix,sum_insert hj,lsrDotSub,h1]
    have hz : ∑ i ∈ A, q i * lsrDot (X i) (X j-p) = 0 :=
      sum_eq_zero fun i hi => by rw [hp.2 i hi,mul_zero]
    rw [hz,add_zero]
  rw [lsrDotComm,lsrDotSubL,hres,show lsrDot (X j) u = 1 from hq.gram j (mem_insert_self _ _)] at hv
  have hg := lsrGaugePos h
  have hh : lsrDot (X j) (lsrDir X A g) = lsrGauge A g * lsrDot (X j) f := by
    rw [lsrDir,lsrW,lsrMixScale,lsrDotScaleR]
  refine ⟨ha,?_,?_⟩
  · rw [hh,mul_div_cancel_left₀ _ hg.ne',hv]
    field_simp [sub_ne_zero.mpr ha.ne']
  · intro hpc
    have hpos := mul_pos (lsrPCpos hq hpc (mem_insert_self _ _)) (sub_pos.mpr ha)
    rw [hh]
    exact mul_lt_of_lt_one_right hg (by linarith)

def auxCheck34 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (A : lsrA m) (g p : lsrV m)
    (y b z : lsrV n) (C : ℝ), lsrDesign X → lsrCen y → lsrFace X A g →
    lsrSpans X A b → lsrProj X A y z → 0 ≤ C →
    (∀ j ∈ A, lsrDot (X j) (y-b) = C) →
    (∀ j ∈ A, lsrDot (X j) (lsrMix X A p) = lsrDot (X j) (y-b)) →
    z = b + lsrMix X A p ∧ z = lsrRay b (C / lsrGauge A g) (lsrDir X A g) ∧
    Real.sqrt (lsrLoss (z-b)) = C / lsrGauge A g
theorem auxprove_Check34 : auxCheck34 := by
  intro n m X A g p y b z C _ _ h hb hz hc he hp
  have hd : ∀ j ∈ A, lsrDot (X j) (z-b) = lsrDot (X j) (y-b) := by
    intro j hj
    have hn := hz.2 j hj
    rw [lsrDotSub] at hn
    rw [lsrDotSub,lsrDotSub,sub_eq_zero.mp hn]
  have h1 : z-b = lsrMix X A p :=
    lsrSpanUnique (lsrSpanSub hz.1 hb) ⟨p,rfl⟩ (fun j hj => (hd j hj).trans (hp j hj).symm)
  have h2 : z-b = lsrScale (C / lsrGauge A g) (lsrDir X A g) := by
    refine lsrSpanUnique (lsrSpanSub hz.1 hb) (lsrSpanScale ⟨lsrW A g,rfl⟩ _) ?_
    intro j hj
    rw [hd j hj,he j hj,lsrDotScaleR,lsrEqual h hj,div_mul_cancel₀ _ (lsrGaugePos h).ne']
  refine ⟨sub_eq_iff_eq_add'.mp h1,sub_eq_iff_eq_add'.mp h2,?_⟩
  rw [h2,lsrScaleLoss,lsrUnit h,mul_one,Real.sqrt_sq (div_nonneg hc (lsrGaugePos h).le)]

def lsrConeMin (X : lsrX n m) (A : lsrA m) (u w : lsrV n) : Prop :=
  lsrCone X A w ∧ ∀ z, lsrCone X A z → lsrLoss (u-w) ≤ lsrLoss (u-z)
def lsrHat (X : lsrX n m) (A B : lsrA m) (g p : lsrV m) : Prop :=
  (∀ j ∈ A, 0 ≤ p j) ∧ B = A.filter (fun j => 0 < p j) ∧
    lsrConeMin X A (lsrDir X A g) (lsrMix X A p)
def lsrThird (X : lsrX n m) (A B : lsrA m) (g : lsrV m) :=
  ∀ j ∈ A, j ∉ B → lsrGauge B g ^ 2 ≤ lsrDot (X j) (lsrNear X B g)
def lsrConstraints (X : lsrX n m) (A : lsrA m) (v : lsrV n) :=
  lsrSimplex X A v ∧ ∃ (B : lsrA m) (q : lsrV m), B ⊆ A ∧ lsrFace X B q ∧
    v = lsrNear X B q ∧ lsrThird X A B q
lemma lsrONear {X : lsrX n m} {A : lsrA m} {g : lsrV m} (h : lsrFace X A g)
    {j : Fin m} (hj : j ∈ A) :
    lsrDot (X j) (lsrNear X A g) = lsrGauge A g ^ 2 := by
  rw [lsrNear,lsrDotScaleR,lsrEqual h hj,pow_two]
lemma lsrDown {X : lsrX n m} {A B : lsrA m} {g q : lsrV m}
    (ha : lsrFace X A g) (hb : lsrFace X B q) (sub : B ⊆ A) :
    lsrProj X B (lsrDir X A g) (lsrScale (lsrGauge A g/lsrGauge B q) (lsrDir X B q)) ∧
    lsrProj X B (lsrNear X A g) (lsrScale ((lsrGauge A g/lsrGauge B q)^2) (lsrNear X B q)) := by
  have hu : lsrSpans X B (lsrDir X B q) := ⟨lsrW B q,rfl⟩
  refine ⟨⟨lsrSpanScale hu _,?_⟩,⟨lsrSpanScale (lsrSpanScale hu _) _,?_⟩⟩
  · intro j hj
    rw [lsrDotSub,lsrDotScaleR,lsrEqual ha (sub hj),lsrEqual hb hj,
      div_mul_cancel₀ _ (lsrGaugePos hb).ne',sub_self]
  · intro j hj
    rw [lsrDotSub,lsrDotScaleR,lsrONear ha (sub hj),lsrONear hb hj,div_pow,
      div_mul_cancel₀ _ (pow_ne_zero _ (lsrGaugePos hb).ne'),sub_self]
lemma lsrLiftCone {X : lsrX n m} {A : lsrA m} {p : lsrV m}
    (hp : ∀ i ∈ A, 0 ≤ p i) {j : Fin m} (hj : j ∈ A) {t : ℝ} (ht : 0 ≤ p j + t) :
    lsrCone X A (lsrRay (lsrMix X A p) t (X j)) := by
  refine ⟨fun i => p i + if i = j then t else 0,?_,?_⟩
  · intro i hi
    by_cases e : i = j
    · subst i;simpa using ht
    · simpa [e] using hp i hi
  · funext i
    simp [lsrRay,lsrMix,lsrScale,add_mul,sum_add_distrib,ite_mul,hj]
lemma lsrConeTangent {X : lsrX n m} {A : lsrA m} {p : lsrV m} {u : lsrV n}
    (hx : lsrDesign X) (hp : ∀ i ∈ A, 0 ≤ p i) (hm : lsrConeMin X A u (lsrMix X A p))
    {j : Fin m} (hj : j ∈ A) :
    lsrDot (X j) (u-lsrMix X A p) ≤ 0 ∧
    (0 < p j → lsrDot (X j) (u-lsrMix X A p) = 0) := by
  let d := lsrDot (X j) (u-lsrMix X A p)
  have hh (t : ℝ) (h : 0 ≤ p j+t) : 0 ≤ -2*d*t + t^2 := by
    have hz := hm.2 _ (lsrLiftCone hp hj h)
    unfold lsrRay at hz
    rw [← sub_sub] at hz
    have hd := lsrDiff (u-lsrMix X A p) (X j) t
    rw [(hx.2.1 j).2,one_mul] at hd
    exact hd ▸ sub_nonneg.mpr hz
  have hn : d ≤ 0 := by
    by_contra! h
    nlinarith [hh d (add_nonneg (hp j hj) h.le)]
  refine ⟨hn,fun h => le_antisymm hn ?_⟩
  change 0 ≤ d
  by_contra! hd
  let a := min (p j) (-d)
  have h1 : 0 < a := lt_min h (neg_pos.mpr hd)
  have h2 : a ≤ -d := min_le_right _ _
  have h3 : a ≤ p j := min_le_left _ _
  nlinarith [hh (-a) (by linarith),mul_le_mul_of_nonneg_left h2 h1.le]
lemma lsrHatProj {X : lsrX n m} {A B : lsrA m} {p g q : lsrV m}
    (hx : lsrDesign X) (ha : lsrFace X A g) (hb : lsrFace X B q) (hh : lsrHat X A B g p) :
    B ⊆ A ∧ lsrProj X B (lsrDir X A g) (lsrMix X A p) ∧
    lsrMix X A p = lsrScale (lsrGauge A g / lsrGauge B q) (lsrDir X B q) := by
  have sub : B ⊆ A := by rw [hh.2.1];exact filter_subset _ _
  have sp : lsrSpans X B (lsrMix X A p) := by
    refine ⟨p,?_⟩
    funext i
    symm
    apply sum_subset sub
    intro j hj hn
    have he : ¬0 < p j := fun e => hn (by rw [hh.2.1];exact mem_filter.mpr ⟨hj,e⟩)
    rw [le_antisymm (not_lt.mp he) (hh.1 j hj),zero_mul]
  have ort : lsrProj X B (lsrDir X A g) (lsrMix X A p) := by
    refine ⟨sp,?_⟩
    intro j hj
    rw [hh.2.1] at hj
    exact (lsrConeTangent hx hh.1 hh.2.2 (mem_filter.mp hj).1).2 (mem_filter.mp hj).2
  have hw := (lsrDown ha hb sub).1
  refine ⟨sub,ort,lsrSpanUnique sp hw.1 ?_⟩
  intro j hj
  have h1 := ort.2 j hj
  have h2 := hw.2 j hj
  rw [lsrDotSub] at h1 h2
  exact (sub_eq_zero.mp h1).symm.trans (sub_eq_zero.mp h2)

lemma lsrConeScale {X : lsrX n m} {A : lsrA m} {v : lsrV n} {t : ℝ}
    (h : lsrCone X A v) (ht : 0 ≤ t) : lsrCone X A (lsrScale t v) := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨lsrScale t p,fun i hi => mul_nonneg ht (hp i hi),(lsrMixScale _ _ _ _).symm⟩
lemma lsrSimple {X : lsrX n m} {A B : lsrA m} {g : lsrV m} {v : lsrV n}
    (ha : lsrFace X A g) (sub : B ⊆ A) (hc : lsrCone X A v) (hv : lsrAffine X B v) :
    lsrSimplex X A v := by
  obtain ⟨p,hp,rfl⟩ := hc
  refine ⟨p,hp,?_,rfl⟩
  have hd := lsrAffDot ha sub hv
  rw [lsrDotMix] at hd
  have he : (∑ j ∈ A, p j) * lsrGauge A g ^ 2 = 1 * lsrGauge A g ^ 2 := by
    rw [one_mul,sum_mul]
    refine Eq.trans ?_ hd
    apply sum_congr rfl
    intro j hj
    rw [lsrONear ha hj]
  exact mul_right_cancel₀ (pow_ne_zero 2 (lsrGaugePos ha).ne') he
lemma lsrHatConstr {X : lsrX n m} {A B : lsrA m} {p g q : lsrV m}
    (hx : lsrDesign X) (ha : lsrFace X A g) (hb : lsrFace X B q) (hh : lsrHat X A B g p) :
    lsrConstraints X A (lsrNear X B q) := by
  obtain ⟨sub,_,hrep⟩ := lsrHatProj hx ha hb hh
  have hga := lsrGaugePos ha
  have hgb := lsrGaugePos hb
  have hc : lsrCone X A (lsrNear X B q) := by
    have hv := lsrConeScale hh.2.2.1 (show 0 ≤ lsrGauge B q ^ 2 / lsrGauge A g by positivity)
    rw [hrep,lsrScaleMul,show lsrGauge B q ^ 2 / lsrGauge A g * (lsrGauge A g/lsrGauge B q)
      = lsrGauge B q by field_simp] at hv
    exact hv
  refine ⟨lsrSimple ha sub hc (lsrNearAffine hb),B,q,sub,hb,rfl,?_⟩
  intro j hj _
  have hz := (lsrConeTangent hx hh.1 hh.2.2 hj).1
  rw [lsrDotSub,hrep,lsrDotScaleR,lsrEqual ha hj] at hz
  have hu : lsrGauge B q ≤ lsrDot (X j) (lsrDir X B q) := by
    replace hz := sub_nonpos.mp hz
    field_simp at hz
    exact hz
  rw [lsrNear,lsrDotScaleR,pow_two]
  exact mul_le_mul_of_nonneg_left hu hgb.le
lemma lsrConstMin {X : lsrX n m} {A : lsrA m} {v w : lsrV n}
    (hv : lsrConstraints X A v) (hw : lsrSimplex X A w) :
    lsrLoss v ≤ lsrLoss w ∧ (lsrLoss v = lsrLoss w → w = v) := by
  obtain ⟨_,B,q,_,hb,rfl,ht⟩ := hv
  obtain ⟨p,hp,hs,rfl⟩ := hw
  have hd : lsrLoss (lsrNear X B q) ≤ lsrDot (lsrMix X A p) (lsrNear X B q) := by
    rw [lsrNearLoss hb,lsrDotMix]
    calc
      _ = ∑ j ∈ A, p j * lsrGauge B q ^ 2 := by rw [←sum_mul,hs,one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        refine mul_le_mul_of_nonneg_left ?_ (hp j hj)
        by_cases h : j ∈ B
        · rw [lsrONear hb h]
        · exact ht j hj h
  have hn := lsrZero (lsrMix X A p-lsrNear X B q)
  rw [lsrLossEq] at hn
  refine ⟨by linarith,fun he => sub_eq_zero.mp (lsrLossZero _ ?_)⟩
  rw [lsrLossEq]
  linarith
def claim_16 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (A B : lsrA m) (g q p : lsrV m),
  lsrDesign X → lsrFace X A g → lsrHat X A B g p → lsrFace X B q →
  lsrConstraints X A (lsrNear X B q) ∧
  ∀ v, lsrConstraints X A v → v = lsrNear X B q
theorem prove_claim_16 : claim_16 := by
  intro n m X A B g q p hx ha hh hb
  have hw := lsrHatConstr hx ha hb hh
  refine ⟨hw,fun v hv => (lsrConstMin hw hv.1).2 ?_⟩
  exact le_antisymm (lsrConstMin hw hv.1).1 (lsrConstMin hv hw.1).1

def claim_43 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (A : lsrA m) (g p : lsrV m),
  lsrDesign X → lsrFace X A g → (∀ j ∈ A, 0 ≤ p j) → (∑ j ∈ A, p j) = 1 →
  lsrCone X A (lsrMix X A p) ∧ ((∃ j ∈ A, lsrW A g j < 0) →
    ∀ a b : ℝ, 0 < a → 0 < b → lsrScale a (lsrDir X A g) ≠ lsrScale b (lsrMix X A p))
theorem prove_claim_43 : claim_43 := by
  intro n m X A g p hx _ hp _
  refine ⟨⟨p,hp,rfl⟩,?_⟩
  rintro ⟨j,hj,hn⟩ a b ha hb he
  rw [lsrDir,← lsrMixScale,← lsrMixScale] at he
  have hf := hx.2.2 _ _ _ he j hj
  change a * lsrW A g j = b * p j at hf
  exact (mul_neg_of_pos_of_neg ha hn).not_ge (hf.symm ▸ mul_nonneg hb.le (hp j hj))

def claim_85 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (A : lsrA m) (g : lsrV m),
  lsrDesign X → lsrFace X A g →
  (lsrCone X A (lsrDir X A g) → lsrConstraints X A (lsrNear X A g)) ∧
  (¬lsrCone X A (lsrDir X A g) → ∀ (B : lsrA m) (q : lsrV m), B ⊂ A → lsrFace X B q →
    (∀ j ∈ B, lsrDot (X j) (lsrDir X A g) = lsrGauge A g) ∧
    lsrProj X B (lsrDir X A g) (lsrScale (lsrGauge A g/lsrGauge B q) (lsrDir X B q)) ∧
    lsrProj X B (lsrNear X A g) (lsrScale ((lsrGauge A g/lsrGauge B q)^2) (lsrNear X B q)))
theorem prove_claim_85 : claim_85 := by
  intro n m X A g _ ha
  refine ⟨fun hc => ?_,fun _ B q h hb =>
    ⟨fun j hj => lsrEqual ha (h.1 hj), lsrDown ha hb h.1⟩⟩
  exact ⟨lsrSimple ha (Subset.rfl) (lsrConeScale hc (lsrGaugePos ha).le) (lsrNearAffine ha),
    A,g,Subset.rfl,ha,rfl,fun j hj hn => (hn hj).elim⟩

def claim_86 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (A : lsrA m) (g p : lsrV m),
  lsrDesign X → lsrFace X A g → ¬lsrCone X A (lsrDir X A g) →
  (∀ j ∈ A, 0 ≤ p j) → lsrConeMin X A (lsrDir X A g) (lsrMix X A p) →
  let B := A.filter fun j => 0 < p j
  B.Nonempty ∧ (∀ j ∈ B, 0 < p j) ∧ ∀ q, lsrFace X B q →
  lsrProj X B (lsrDir X A g) (lsrMix X A p) ∧
  lsrMix X A p = lsrScale (lsrGauge A g/lsrGauge B q) (lsrDir X B q) ∧
  lsrMix X A p = lsrScale (lsrGauge A g/lsrGauge B q^2) (lsrNear X B q) ∧
  lsrSimplex X A (lsrNear X B q)
theorem prove_claim_86 : claim_86 := by
  intro n m X A g p hx ha _ hp hm
  let B := A.filter fun j => 0 < p j
  have hh : lsrHat X A B g p := ⟨hp,rfl,hm⟩
  refine ⟨?_,fun j hj => (mem_filter.mp hj).2,?_⟩
  · by_contra h
    have hz : lsrMix X A p = 0 := by
      funext i
      apply sum_eq_zero
      intro j hj
      have hn : ¬0 < p j := fun e => h ⟨j,mem_filter.mpr ⟨hj,e⟩⟩
      rw [le_antisymm (not_lt.mp hn) (hp j hj),zero_mul]
    obtain ⟨j,hj⟩ := ha.ne
    have h1 := (lsrConeTangent hx hp hm hj).1
    rw [hz,sub_zero,lsrEqual ha hj] at h1
    exact (lsrGaugePos ha).not_ge h1
  · intro q hb
    obtain ⟨_,hs,he⟩ := lsrHatProj hx ha hb hh
    refine ⟨hs,he,?_,(lsrHatConstr hx ha hb hh).1⟩
    have hgb := lsrGaugePos hb
    rw [he,lsrNear,lsrScaleMul,show lsrGauge A g/lsrGauge B q^2 * lsrGauge B q =
      lsrGauge A g/lsrGauge B q by field_simp]

noncomputable def lsrD (s : lsrV m) (A : lsrA m) (g : lsrV m) : lsrV m :=
  fun j => if j ∈ A then s j * lsrW A g j else 0
noncomputable def lsrStepDir (X : lsrX n m) (c : lsrV m) (A : lsrA m) (g : lsrV m) :=
  lsrDir (lsrFlip X (lsrSigns c)) A g
def lsrHit (X : lsrX n m) (c : lsrV m) (A : lsrA m) (C : ℝ) (g : lsrV m) (i : Fin m) (t : ℝ) :=
  i ∉ A ∧ 0 < t ∧ ∃ s : ℝ, |s| = 1 ∧
  let den := lsrGauge A g - s * lsrDot (X i) (lsrStepDir X c A g)
  den ≠ 0 ∧ t = (C-s*c i)/den
def lsrNext (X : lsrX n m) (c : lsrV m) (A : lsrA m) (C : ℝ) (g : lsrV m) (t : ℝ) :=
  ((∃ i, lsrHit X c A C g i t) ∧ ∀ j z, lsrHit X c A C g j z → t ≤ z) ∨
  ((∀ i z, ¬lsrHit X c A C g i z) ∧ t = C/lsrGauge A g)
noncomputable def lsrBreak (b d : lsrV m) (j : Fin m) : ℝ := -b j / d j
def lsrCross (b d : lsrV m) (j : Fin m) (u : ℝ) :=
  d j ≠ 0 ∧ u = lsrBreak b d j ∧ 0 < u
def lsrFirst (b d : lsrV m) (j : Fin m) (u : ℝ) :=
  lsrCross b d j u ∧ ∀ i t, lsrCross b d i t → u ≤ t
def lsrInitial (c : lsrV m) (C : ℝ) (A : lsrA m) :=
  0 < C ∧ lsrSup c C ∧ A = lsrActive c C
def lsrAt (X : lsrX n m) (y : lsrV n) (b : lsrV m) (A : lsrA m) (C : ℝ) (g : lsrV m) :=
  let c := lsrCorr X (y-lsrFit X b)
  lsrInitial c C A ∧ lsrFace (lsrFlip X (lsrSigns c)) A g
def lsrOLS (X : lsrX n m) (y : lsrV n) (b : lsrV m) :=
  ∀ j, lsrCorr X (y-lsrFit X b) j = 0
inductive lsrMode
  | ordinary
  | lasso
  | stage
deriving DecidableEq
structure lsrTrack (n m : ℕ) where
  L : ℕ
  b : ℕ → lsrV m
  A : ℕ → lsrA m
  B : ℕ → lsrA m
  C : ℕ → ℝ
  g : ℕ → lsrV m
  t : ℕ → ℝ
noncomputable def lsrCC (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) (k : ℕ) :=
  lsrCorr X (y-lsrFit X (P.b k))
noncomputable def lsrDrift (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) (k : ℕ) :=
  lsrD (lsrSigns (lsrCC X y P k)) (P.B k) (P.g k)
def lsrChoose (mode : lsrMode) (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) (k : ℕ) :=
  let c := lsrCC X y P k
  let Y := lsrFlip X (lsrSigns c)
  0 < P.C k ∧ lsrSup c (P.C k) ∧ P.A k ⊆ lsrActive c (P.C k) ∧
  lsrFace Y (P.B k) (P.g k) ∧
  (if mode = lsrMode.stage then
     ∃ g p, lsrFace Y (P.A k) g ∧ lsrHat Y (P.A k) (P.B k) g p
   else P.B k = P.A k)
def lsrTransition (mode : lsrMode) (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) (k : ℕ) :=
  let c := lsrCC X y P k
  let d := lsrDrift X y P k
  let t := P.t k
  0 < t ∧ P.b (k+1) = lsrRay (P.b k) t d ∧
  ∃ γ, lsrNext X c (P.B k) (P.C k) (P.g k) γ ∧
  ((t = γ ∧ (mode = lsrMode.lasso → ∀ j u, lsrCross (P.b k) d j u → γ ≤ u) ∧
      ∃ M, lsrSup (lsrCC X y P (k+1)) M ∧ P.A (k+1) = lsrActive (lsrCC X y P (k+1)) M) ∨
   (mode = lsrMode.lasso ∧ t < γ ∧ ∃ j, lsrFirst (P.b k) d j t ∧ P.A (k+1) = (P.A k).erase j))
def lsrPrefix (mode : lsrMode) (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) :=
  P.b 0 = 0 ∧ (∃ M, lsrSup (lsrCC X y P 0) M ∧ P.A 0 = lsrActive (lsrCC X y P 0) M) ∧
  ∀ k, k < P.L → lsrChoose mode X y P k ∧ lsrTransition mode X y P k
def lsrRun (mode : lsrMode) (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) :=
  lsrPrefix mode X y P ∧ lsrOLS X y (P.b P.L)
def lsrOneAtTime (P : lsrTrack n m) :=
  (P.A 0).card ≤ 1 ∧ ∀ k, k+1 < P.L →
    ((P.A k \ P.A (k+1)) ∪ (P.A (k+1) \ P.A k)).card = 1
def lsrAlong (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) (b : lsrV m) :=
  b = P.b P.L ∨ ∃ k, k < P.L ∧ ∃ t, t ∈ Set.Icc (0:ℝ) (P.t k) ∧
    b = lsrRay (P.b k) t (lsrDrift X y P k)
def lsrIndex (P : lsrTrack n m) (k l : ℕ) :=
  l = ((range P.L).filter (fun i => (P.A i).card ≤ k)).card
def lsrOutput (X : lsrX n m) (y : lsrV n) (k : ℕ) (v : lsrV n) :=
  ∃ P, lsrRun lsrMode.ordinary X y P ∧ ∃ l, lsrIndex P k l ∧ v = lsrFit X (P.b l)
def lsrEstimator (X : lsrX n m) (k : ℕ) (f : lsrV n → lsrV n) :=
  ∀ y, lsrOutput X y k (f y)
def rqSingle (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) : Prop :=
  (∀ k, k < P.L →
    (lsrActive (lsrCC X y P k) (P.C k) \ lsrSupport (P.b k)).card = 1) ∧
  (∀ k, k < P.L →
    (univ.filter (fun j => lsrCross (P.b k) (lsrDrift X y P k) j (P.t k))).card ≤ 1) ∧
  (∀ k, k+1 < P.L →
    let E := (P.A (k+1) \ P.A k) ∪
       univ.filter (fun j => lsrCross (P.b k) (lsrDrift X y P k) j (P.t k))
    E.card = 1 ∧ ((P.A k \ P.A (k+1)) ∪ (P.A (k+1) \ P.A k)).card = 1)
def rqRun (mode : lsrMode) (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) : Prop :=
  lsrRun mode X y P ∧
  ∀ k, k < P.L →
    (mode ≠ lsrMode.lasso → P.A k = lsrActive (lsrCC X y P k) (P.C k)) ∧
    (mode = lsrMode.stage → ∀ j ∈ P.B k, 0 < lsrW (P.B k) (P.g k) j) ∧
    P.t k * lsrGauge (P.B k) (P.g k) ≤ P.C k
def rqPath (mode : lsrMode) (X : lsrX n m) (y : lsrV n) (f : lsrTrack n m → Prop) :=
  (∃ P, rqRun mode X y P) ∧ ∀ P, rqRun mode X y P → f P
def claim_1 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m),
  lsrDesign X → lsrCen y → lsrRun lsrMode.lasso X y P → rqSingle X y P →
  (∀ t : ℝ, 0 ≤ t → ∀ b, lsrLasso X y t b → lsrAlong X y P b) ∧
  ∀ b, lsrAlong X y P b → lsrLasso X y (lsrL b) b

def auxCheck30 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (y : lsrV n) (b : lsrV m)
    (A : lsrA m) (C : ℝ) (g : lsrV m), lsrDesign X → lsrCen y → lsrAt X y b A C g →
  let c := lsrCorr X (y-lsrFit X b)
  let u := lsrStepDir X c A g
  ∀ γ : ℝ, 0 < γ →
    let c' := lsrCorr X (y-lsrRay (lsrFit X b) γ u)
    (∀ j, c' j = c j - γ * lsrDot (X j) u) ∧ (∀ j ∈ A, |c' j| = C - γ * lsrGauge A g)

def claim_38 : Prop := ∀ (n m : ℕ) (X : lsrX n m), lsrDesign X →
  (∀ y P, lsrCen y → rqRun lsrMode.ordinary X y P → ∀ k, k < P.L → P.A k ⊆ P.A (k+1)) ∧
  ∀ y, lsrCen y → ∀ U ∈ 𝓝 y, ∃ z ∈ U, lsrCen z ∧ ∃ P, rqRun lsrMode.lasso X z P ∧ rqSingle X z P
def claim_41 : Prop := ∀ (n : ℕ) (X : lsrX n 2) (y : lsrV n),
  lsrDesign X → lsrCen y → ∀ P Q, rqRun lsrMode.ordinary X y P → rqRun lsrMode.stage X y Q →
  ∀ b, lsrAlong X y P b ↔ lsrAlong X y Q b

def lsrMicro (X : lsrX n m) (y : lsrV n) (N : ℕ) (ε : ℝ)
    (I : ℕ → Fin m) (M : ℕ → lsrV n) :=
  ∀ k, k < N →
    let c := lsrCorr X (y - M k)
    (∀ j, |c j| ≤ |c (I k)|) ∧
    M (k+1) = lsrRay (M k) ε (lsrScale (lsrSign (c (I k))) (X (I k)))
def lsrNj (I : ℕ → Fin m) (N : ℕ) (j : Fin m) := ((range N).filter fun k => I k = j).card
noncomputable def lsrFreq (I : ℕ → Fin m) (N : ℕ) : lsrV m := fun j => (lsrNj I N j:ℝ)/N
def auxCheck15 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (y v : lsrV n) (A : lsrA m) (C : ℝ)
    (N : ℕ), lsrDesign X → lsrCen y → lsrInitial (lsrCorr X (y-v)) C A → 0 < N →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0:ℝ) δ, ∀ I M,
      M 0 = v → lsrMicro X y N ε I M → ∀ j, 0 < lsrFreq I N j → j ∈ A
def claim_42 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (y v : lsrV n) (A : lsrA m) (C : ℝ)
    (N : ℕ), lsrDesign X → lsrCen y → lsrInitial (lsrCorr X (y-v)) C A → 0 < N →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0:ℝ) δ, ∀ I M,
      M 0 = v → lsrMicro X y N ε I M →
      (∀ j, j ∉ A → lsrNj I N j = 0) ∧
      M N = lsrRay v (N * ε) (lsrMix (lsrFlip X (lsrSigns (lsrCorr X (y-v)))) A (lsrFreq I N))
lemma lsrChg (x y b v : lsrV n) (t : ℝ) :
    lsrDot x (y-lsrRay b t v) = lsrDot x (y-b) - t*lsrDot x v := by
  rw [lsrRay,←sub_sub,lsrDotSub,lsrDotScaleR]
lemma lsrBound {X : lsrX n m} (hx : lsrDesign X) (i j : Fin m) :
    |lsrDot (X i) (X j)| ≤ 1 := by
  have h1 := lsrZero (X i-X j)
  have h2 := lsrZero (X i-lsrScale (-1) (X j))
  rw [lsrLossEq,(hx.2.1 i).2,(hx.2.1 j).2] at h1
  rw [lsrLossEq,lsrDotScaleR,lsrScaleLoss,(hx.2.1 i).2,(hx.2.1 j).2] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma lsrMicroDrift {X : lsrX n m} {y : lsrV n} {N : ℕ} {ε : ℝ}
    {I : ℕ → Fin m} {M : ℕ → lsrV n} (hx : lsrDesign X)
    (he : 0 < ε) (hm : lsrMicro X y N ε I M) (k : ℕ) (hk : k ≤ N) (j : Fin m) :
    |lsrCorr X (y-M k) j - lsrCorr X (y-M 0) j| ≤ (k:ℝ)*ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (by omega)
    rw [(hm k hk).2]
    unfold lsrCorr at *
    rw [lsrChg,lsrDotScaleR]
    let d := lsrDot (X j) (X (I k))
    have hs : |lsrSign (lsrDot (X (I k)) (y-M k))| ≤ 1 := by
      unfold lsrSign; split_ifs <;> norm_num
    have h1 : |ε * (lsrSign (lsrDot (X (I k)) (y-M k))*d)| ≤ ε := by
      rw [abs_mul,abs_of_pos he,abs_mul]
      apply mul_le_of_le_one_right he.le
      exact mul_le_one₀ hs (abs_nonneg _) (lsrBound hx _ _)
    rw [abs_le] at h h1
    unfold d at h1
    push_cast
    exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma lsrGap {c : lsrV m} {C : ℝ} {A : lsrA m} (ha : lsrInitial c C A) :
    ∃ b : ℝ, 0 < b ∧ b ≤ C ∧ ∀ j, j ∉ A → 2*b ≤ C - |c j| := by
  let u : Fin m → ℝ := fun j => if j ∈ A then C else (C - |c j|)/2
  let S := insert C (univ.image u)
  have hs : S.Nonempty := ⟨C,mem_insert_self _ _⟩
  obtain ⟨b,hb,hmin⟩ := exists_min_image S id hs
  change ∀ a ∈ S, b ≤ a at hmin
  refine ⟨b,?_,hmin C (mem_insert_self _ _),?_⟩
  · rcases mem_insert.mp hb with e|e
    · exact e.symm ▸ ha.1
    · obtain ⟨j,_,rfl⟩ := mem_image.mp e
      unfold u
      split
      · exact ha.1
      · rename_i hj
        have hne : |c j| ≠ C := fun h => hj (by rw [ha.2.2];exact mem_filter.mpr ⟨mem_univ _,h⟩)
        exact half_pos (sub_pos.mpr (lt_of_le_of_ne (ha.2.1.1 j) hne))
  · intro j hj
    have h := hmin (u j) (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
    simp [u,hj] at h
    linarith
lemma lsrStable {X : lsrX n m} {y v : lsrV n} {C : ℝ} {A : lsrA m} {N : ℕ} (hx : lsrDesign X)
    (ha : lsrInitial (lsrCorr X (y-v)) C A) (hn : 0 < N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0:ℝ) δ, ∀ I M,
      M 0 = v → lsrMicro X y N ε I M → ∀ k, k < N →
        I k ∈ A ∧ lsrSign (lsrCorr X (y-M k) (I k)) = lsrSign (lsrCorr X (y-v) (I k)) := by
  obtain ⟨b,hb,hbc,hgap⟩ := lsrGap ha
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  refine ⟨b/N,by positivity,?_⟩
  intro ε he I M h0 hm k hk
  have hu : (k:ℝ)*ε < b := calc
    _ ≤ (N:ℝ)*ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) he.1.le
    _ < b := by rw [mul_comm];exact (lt_div_iff₀ hn').mp he.2
  have h (j : Fin m) : |lsrCorr X (y-M k) j - lsrCorr X (y-v) j| < b := by
    have ht := lsrMicroDrift hx he.1 hm k hk.le j
    rw [h0] at ht
    exact ht.trans_lt hu
  have hi : I k ∈ A := by
    by_contra he'
    obtain ⟨j,hj⟩ := ha.2.1.2
    have h1 := abs_lt.mp (lt_of_le_of_lt (abs_abs_sub_abs_le _ _) (h j))
    have h2 := abs_lt.mp (lt_of_le_of_lt (abs_abs_sub_abs_le _ _) (h (I k)))
    linarith [hgap (I k) he',(hm k hk).1 j]
  refine ⟨hi,?_⟩
  rw [ha.2.2] at hi
  have hv := (mem_filter.mp hi).2
  have hd := abs_lt.mp (h (I k))
  unfold lsrSign
  rcases le_total 0 (lsrCorr X (y-v) (I k)) with hp|hp
  · rw [abs_of_nonneg hp] at hv
    split_ifs <;> linarith
  · rw [abs_of_nonpos hp] at hv
    split_ifs <;> linarith
lemma lsrNjZero {I : ℕ → Fin m} {N : ℕ} {A : lsrA m}
    (h : ∀ k, k < N → I k ∈ A) (j : Fin m) (hj : j ∉ A) : lsrNj I N j = 0 := by
  rw [lsrNj,card_eq_zero,eq_empty_iff_forall_notMem]
  intro k hk
  exact hj ((mem_filter.mp hk).2 ▸ h k (mem_range.mp (mem_filter.mp hk).1))
theorem auxprove_Check15 : auxCheck15 := by
  intro n m X y v A C N hx _ ha hn
  obtain ⟨δ,hδ,h⟩ := lsrStable hx ha hn
  refine ⟨δ,hδ,?_⟩
  intro ε he I M h0 hm j hj
  by_contra hno
  have hz := lsrNjZero (fun k hk => (h ε he I M h0 hm k hk).1) j hno
  simp [lsrFreq,hz] at hj

theorem prove_claim_42 : claim_42 := by
  intro n m X y v A C N hx _ ha hn
  obtain ⟨δ,hδ,h⟩ := lsrStable hx ha hn
  refine ⟨δ,hδ,?_⟩
  intro ε he I M h0 hm
  specialize h ε he I M h0 hm
  refine ⟨lsrNjZero (fun k hk => (h k hk).1),?_⟩
  have hn' : (N:ℝ) ≠ 0 := by positivity
  let Z := lsrFlip X (lsrSigns (lsrCorr X (y-v)))
  funext i
  have hz : (∑ k ∈ range N, (M (k+1) i - M k i)) =
      ∑ k ∈ range N, ∑ j ∈ A, if I k = j then ε * Z j i else 0 := by
    apply sum_congr rfl
    intro k hk
    have lt := mem_range.mp hk
    rw [(hm k lt).2,(h k lt).2]
    simp [lsrRay,lsrScale,Z,lsrFlip,lsrSigns,(h k lt).1]
  rw [sum_range_sub (fun k => M k i),h0,sum_comm] at hz
  apply sub_eq_iff_eq_add'.mp
  rw [hz]
  change _ = (N:ℝ)*ε * ∑ j ∈ A, lsrFreq I N j * Z j i
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [←sum_filter,sum_const,nsmul_eq_mul,lsrFreq,lsrNj]
  field_simp
lemma lsrUnitDistinct {X : lsrX n m} (hx : lsrDesign X) {j k : Fin m} (hne : j ≠ k) :
    lsrDot (X k) (X j) < 1 := by
  have hz : 0 < lsrLoss (X k-X j) := by
    apply lt_of_le_of_ne (lsrZero _)
    intro he
    apply lsrNotInSpan hx.2.2 (A:={j}) (j:=k) (by simp [Ne.symm hne])
    refine ⟨fun _ => 1,?_⟩
    rw [sub_eq_zero.mp (lsrLossZero _ he.symm)]
    funext i; simp [lsrMix]
  rw [lsrLossEq,(hx.2.1 k).2,(hx.2.1 j).2] at hz
  linarith
def auxCheck40 : Prop := ∀ (n : ℕ) (X : lsrX n 2) (y b : lsrV n),
  lsrDesign X → lsrCen y →
  ∀ ε : ℝ, 0 < ε → ε < lsrDot (X 0) (y-b) →
  lsrDot (X 0) (y-b) = lsrDot (X 1) (y-b) →
  let c := lsrCorr X (y-lsrRay b ε (X 0))
  c 1 > c 0 ∧ |c 1| > |c 0|
theorem auxprove_Check40 : auxCheck40 := by
  intro n X y b hx _ ε he hsmall h
  dsimp only [lsrCorr]
  have h1 : lsrDot (X 0) (X 0) = 1 := (hx.2.1 0).2
  have hc := mul_lt_mul_of_pos_left (lsrUnitDistinct hx (j:=0) (k:=1) (by decide)) he
  rw [lsrChg,lsrChg,h1]
  have ha : 0 < lsrDot (X 1) (y-b) - ε * lsrDot (X 1) (X 0) := by linarith
  rw [abs_of_pos ha,abs_of_pos (show 0 < lsrDot (X 0) (y-b)-ε*1 by linarith)]
  constructor <;> linarith
noncomputable def lsrPE (u v : lsrV n) : ℝ := 1 - lsrLoss (v-u) / lsrLoss u
def auxCheck47 : Prop := ∀ (n : ℕ) (u : lsrV n), u ≠ 0 → lsrPE u 0 = 0 ∧ lsrPE u u = 1
theorem auxprove_Check47 : auxCheck47 := by
  intro n u hu
  have h : lsrLoss u ≠ 0 := fun e => hu (lsrLossZero _ e)
  have hn : lsrLoss (-u) = lsrLoss u := by simp [lsrLoss,lsrDot]
  have hz : lsrLoss (0 : lsrV n) = 0 := by simp [lsrLoss,lsrDot]
  simp [lsrPE,hn,h,hz]

def lsrLassoArc (X : lsrX n m) (y : lsrV n) (t₀ t₁ : ℝ) (b : ℝ → lsrV m) (A : lsrA m) :=
  0 ≤ t₀ ∧ t₀ < t₁ ∧ (∃ z, lsrOLS X y z ∧ t₁ ≤ lsrL z) ∧
  (∀ t ∈ Set.Icc t₀ t₁, lsrLasso X y t (b t)) ∧
  ∀ t ∈ Set.Ioo t₀ t₁, lsrSupport (b t) = A

def auxCheck12 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (y : lsrV n) (b : lsrV m) (t C : ℝ),
  lsrDesign X → lsrCen y → lsrLasso X y t b →
  let c := lsrCorr X (y-lsrFit X b)
  lsrSup c C → ∀ j ∈ lsrSupport b, c j = C * lsrSign (b j) ∧ lsrSign (b j) = lsrSign (c j)

noncomputable def lsrTder (b d : lsrV m) : ℝ :=
  ∑ j, if b j = 0 then |d j| else lsrSign (b j) * d j
noncomputable def lsrSder (X : lsrX n m) (y : lsrV n) (b d : lsrV m) : ℝ :=
  -2 * lsrDot (lsrCorr X (y-lsrFit X b)) d
def lsrA10 (b c : lsrV m) (C : ℝ) (j : Fin m) := b j ≠ 0 ∨ (b j = 0 ∧ |c j| = C)
def lsrKink (X : lsrX n m) (y : lsrV n) (b : lsrV m) (t C : ℝ) (A : lsrA m) :=
  lsrSup (lsrCorr X (y-lsrFit X b)) C ∧
  ∃ B : ℝ → lsrV m, ∃ t₁, lsrLassoArc X y t t₁ B A ∧ B t = b ∧
    (t = 0 ∨ ¬∃ r : ℝ, 0 ≤ r ∧ r < t ∧
      ∃ p, lsrLassoArc X y r t₁ p A)

def auxCheck36 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (y : lsrV n) (b : lsrV m)
    (A : lsrA m) (C : ℝ) (g : lsrV m), lsrDesign X → lsrCen y → lsrAt X y b A C g →
    (∃ t, lsrLasso X y t b) →
    let c := lsrCorr X (y-lsrFit X b)
    let d := lsrD (lsrSigns c) A g
    (∀ t : ℝ, 0 < t → lsrRay (lsrFit X b) t (lsrStepDir X c A g) = lsrFit X (lsrRay b t d)) ∧
    (∀ j ∈ A, d j ≠ 0 → ∀ t : ℝ, lsrRay b t d j = 0 ↔ t = lsrBreak b d j) ∧
    ((∃ j z, lsrFirst b d j z ∧ lsrRay b z d j = 0) ∨
     (∀ j t, ¬lsrCross b d j t))

def lsrAdmiss (b c : lsrV m) (C : ℝ) (A : lsrA m) (g : lsrV m) :=
    lsrSupport b ⊆ A ∧ (∀ j ∈ A, lsrA10 b c C j) ∧
    ∀ j ∈ A, b j = 0 → |c j| = C → lsrSign (lsrW A g j) = lsrSign (c j)

lemma lsrFitD (X : lsrX n m) (A : lsrA m) (g s : lsrV m) :
    lsrFit X (lsrD s A g) = lsrDir (lsrFlip X s) A g := by
  funext i
  change ∑ j, lsrD s A g j * X j i = ∑ j ∈ A, lsrW A g j * lsrFlip X s j i
  rw [←sum_subset (subset_univ A) (fun j _ hj => by simp [lsrD,hj])]
  apply sum_congr rfl
  intro j hj
  simp [lsrD,hj,lsrFlip,lsrScale,lsrW]
  <;> ring
lemma lsrRayBreak (b d : lsrV m) (j : Fin m) (h : d j ≠ 0) (t : ℝ) :
    lsrRay b t d j = 0 ↔ t = lsrBreak b d j := by
  change b j + t*d j = 0 ↔ t = -b j/d j
  rw [eq_div_iff h]
  constructor <;> intro hh <;> linarith
theorem auxprove_Check36 : auxCheck36 := by
  intro n m X y b A C g _ _ _ _
  dsimp only
  refine ⟨fun t _ => ?_,fun j _ => lsrRayBreak _ _ j,?_⟩
  · rw [lsrFitRay,lsrFitD];rfl
  · let d := lsrD (lsrSigns (lsrCorr X (y-lsrFit X b))) A g
    let s := univ.filter fun i => d i ≠ 0 ∧ 0 < lsrBreak b d i
    by_cases hs : s.Nonempty
    · obtain ⟨j,hj,hlo⟩ := exists_min_image s (lsrBreak b d) hs
      have ht := (mem_filter.mp hj).2
      left
      refine ⟨j,lsrBreak b d j,⟨⟨ht.1,rfl,ht.2⟩,?_⟩,(lsrRayBreak b d j ht.1 _).mpr rfl⟩
      rintro i t ⟨hi,rfl,hu⟩
      exact hlo i (mem_filter.mpr ⟨mem_univ _,hi,hu⟩)
    · right
      rintro j t ⟨hj,rfl,ht⟩
      exact hs ⟨j,mem_filter.mpr ⟨mem_univ _,hj,ht⟩⟩

open MeasureTheory Filter Topology
noncomputable def lsrCut (P : lsrTrack n m) (k : ℕ) :=
  ((range P.L).filter (fun i => (P.A i).card ≤ k)).card
noncomputable def lsrEntry (P : lsrV n → lsrTrack n m) (k : ℕ) (y : lsrV n) : lsrA m :=
  if k = 0 then ∅ else (P y).A (lsrCut (P y) (k-1))
noncomputable def lsrEst (X : lsrX n m) (P : lsrV n → lsrTrack n m) (k : ℕ) (y : lsrV n) :=
  lsrFit X ((P y).b (lsrCut (P y) k))
noncomputable def lsrGamma (P : lsrV n → lsrTrack n m) (k : ℕ) (y : lsrV n) :=
  if lsrCut (P y) (k-1) < lsrCut (P y) k then (P y).t (lsrCut (P y) (k-1)) else 0
noncomputable def lsrU (X : lsrX n m) (P : lsrV n → lsrTrack n m) (k : ℕ) (y : lsrV n) :=
  let i := lsrCut (P y) (k-1)
  lsrStepDir X (lsrCC X y (P y) i) ((P y).A i) ((P y).g i)
def lsrField (X : lsrX n m) (P : lsrV n → lsrTrack n m) := ∀ y, lsrRun lsrMode.ordinary X y (P y)
def lsrIdeal (X : lsrX n m) (y : lsrV n) (Z : ℝ) (w : ℝ → lsrV m) :=
  0 ≤ Z ∧ w 0 = 0 ∧ lsrOLS X y (w Z) ∧ ContinuousOn w (Set.Icc 0 Z) ∧
  ∀ z ∈ Set.Ico (0:ℝ) Z,
    let c := lsrCorr X (y-lsrFit X (w z))
    ∃ (C : ℝ) (A : lsrA m) (v : lsrV m) (t : ℝ),
      lsrInitial c C A ∧ HasDerivWithinAt w v (Set.Ici z) z ∧
      0 < t ∧ lsrConstraints (lsrFlip X (lsrSigns c)) A (lsrScale t (lsrFit X v))
def claim_2 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m),
  lsrDesign X → lsrCen y → lsrRun lsrMode.stage X y P →
  (∃ Z w, lsrIdeal X y Z w ∧ ∀ b, lsrAlong X y P b ↔ ∃ z ∈ Set.Icc (0:ℝ) Z, w z = b) ∧
  ∀ Z w, lsrIdeal X y Z w → ∀ b, lsrAlong X y P b ↔ ∃ z ∈ Set.Icc (0:ℝ) Z, w z = b
def lsrModel (μ : Measure (lsrV n)) (u : lsrV n) (v : ℝ) :=
  IsProbabilityMeasure μ ∧ 0 < v ∧
  (∀ j, Integrable (fun y => y j) μ ∧ (∫ y, y j ∂μ) = u j) ∧
  ∀ i j, Integrable (fun y => (y i-u i)*(y j-u j)) μ ∧
    (∫ y, (y i-u i)*(y j-u j) ∂μ) = if i=j then v else 0
noncomputable def lsrDf (μ : Measure (lsrV n)) (u : lsrV n) (v : ℝ) (f : lsrV n → lsrV n) :=
  (∑ i, ∫ y, f y i * (y i-u i) ∂μ)/v
def lsrGaussian (μ : Measure (lsrV n)) (u : lsrV n) (v : ℝ) :=
  ∀ t : lsrV n, Integrable (fun y => Real.exp (lsrDot t y)) μ ∧
    (∫ y, Real.exp (lsrDot t y) ∂μ) = Real.exp (lsrDot t u + v * lsrLoss t / 2)
def rqEstimator (X : lsrX n m) (k : ℕ) (μ : Measure (lsrV n)) (u : lsrV n)
    (f : lsrV n → lsrV n) : Prop :=
  AEStronglyMeasurable f μ ∧
  (∀ i, Integrable (fun y => f y i) μ ∧ Integrable (fun y => f y i * (y i-u i)) μ) ∧
  ∀ᵐ y ∂μ, (∃ P, rqRun lsrMode.ordinary X y P) ∧
    ∀ P, rqRun lsrMode.ordinary X y P → f y = lsrFit X (P.b (lsrCut P k))
def claim_3 : Prop := ∀ (n m : ℕ) (X : lsrX n m), lsrDesign X → lsrOrth X →
  ∀ (μ : Measure (lsrV n)) (u : lsrV n) (v : ℝ), lsrModel μ u v →
  lsrGaussian μ u v →
  ∀ k, k ≤ m → (∃ f, rqEstimator X k μ u f) ∧
    ∀ f, rqEstimator X k μ u f → lsrDf μ u v f = k
def claim_4 : Prop := ∀ (n m : ℕ) (X : lsrX n m), lsrDesign X → lsrPC X →
  ∀ (μ : Measure (lsrV n)) (u : lsrV n) (v : ℝ), lsrModel μ u v →
  lsrGaussian μ u v →
  ∀ k, k ≤ m → (∃ f, rqEstimator X k μ u f) ∧
    ∀ f, rqEstimator X k μ u f → lsrDf μ u v f = k
noncomputable def lsrBasis (n : ℕ) : lsrX n n := fun j i => if j = i then 1 else 0
noncomputable def lsrThresh (y : lsrV n) (π : Equiv.Perm (Fin n)) (k : ℕ) : ℝ :=
  if h : k < n then |y (π ⟨k,h⟩)| else 0
noncomputable def lsrSoft (y t : ℝ) : ℝ := if y > t then y-t else if y < -t then y+t else 0
def claim_5 : Prop := ∀ (n : ℕ) (y : lsrV n) (k : ℕ) (v : lsrV n) (π : Equiv.Perm (Fin n)),
  0 < n → k ≤ n → lsrOutput (lsrBasis n) y k v → Antitone (fun j => |y (π j)|) →
  ∀ i, v i = lsrSoft (y i) (lsrThresh y π k)
noncomputable def lsrDiag (f : lsrV n → ℝ) (i : Fin n) (y : lsrV n) :=
  deriv (fun t => f (lsrRay y t (lsrBasis n i))) 0
noncomputable def lsrDiv (f : lsrV n → lsrV n) (y : lsrV n) :=
  ∑ i, lsrDiag (fun w => f w i) i y
def lsrAcl (f : lsrV n → ℝ) :=
  ∀ i, (∀ᵐ y ∂(volume : Measure (lsrV n)), ∀ s t : ℝ,
    AbsolutelyContinuousOnInterval (fun z => f (lsrRay y z (lsrBasis n i))) s t) ∧
    LocallyIntegrable (lsrDiag f i) volume
def lsrLocalLinear (f : lsrV n → lsrV n) (y : lsrV n) :=
  ∃ L : lsrV n →ₗ[ℝ] lsrV n, ∀ᶠ t in 𝓝 y, f t = L t
def lsrFopen (G : Set (lsrV n)) :=
  IsOpen G ∧ (∀ᵐ y ∂(volume : Measure (lsrV n)), y ∈ G)
def claim_6 : Prop := ∀ (n m : ℕ) (X : lsrX n m), lsrDesign X →
  ∀ k, k ≤ m → ∀ f, lsrEstimator X k f →
  ∃ G, lsrFopen G ∧ ∀ y ∈ G, lsrLocalLinear f y ∧ lsrDiv f y = k
def claim_7 : Prop := ∀ (n m : ℕ) (X : lsrX n m), lsrDesign X → lsrPC X →
  ∀ k, k ≤ m → ∀ f, lsrEstimator X k f →
  Continuous f ∧ ∀ i, lsrAcl (fun y => f y i)
def lsrFixed (f : lsrV n → lsrA m) (y : lsrV n) := ∀ᶠ t in 𝓝 y, f t = f y
def claim_17 : Prop := ∀ (n m : ℕ) (X : lsrX n m), lsrDesign X →
  ∃ G : ℕ → Set (lsrV n), ∃ P : lsrV n → lsrTrack n m,
    ∀ k, k ≤ m → lsrFopen (G k) ∧ (∀ i, i ≤ k → G k ⊆ G i) ∧
    ∀ y ∈ G k, lsrRun lsrMode.ordinary X y (P y) ∧
      lsrFixed (lsrEntry P k) y ∧ lsrFixed (lsrEntry P (k+1)) y ∧
      ((lsrEntry P k y \ lsrEntry P (k+1) y) ∪
       (lsrEntry P (k+1) y \ lsrEntry P k y)).card = 1 ∧
      lsrLocalLinear (lsrEst X P k) y
def lsrLipAt {E : Type} [NormedAddCommGroup E] (f : lsrV n → E) (y : lsrV n) :=
  ∃ L : ℝ, 0 < L ∧ ∀ᶠ t in 𝓝 y, ‖f t-f y‖ ≤ L*‖t-y‖
def lsrLipNear {E : Type} [NormedAddCommGroup E] (f : lsrV n → E) (y : lsrV n) :=
  ∃ L : ℝ, 0 < L ∧ ∀ᶠ t in 𝓝 y, ∀ᶠ z in 𝓝 t, ‖f z-f t‖ ≤ L*‖z-t‖
def lsrRegular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lin : Bool) (f : lsrV n → E) (y : lsrV n) :=
  if lin then ∃ L : lsrV n →ₗ[ℝ] E, ∀ᶠ t in 𝓝 y, f t = L t else ∀ᶠ t in 𝓝 y, ContinuousAt f t
def claim_18 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (P : lsrV n → lsrTrack n m),
  lsrDesign X → lsrField X P → ∀ (k : ℕ) (y : lsrV n) (j : Fin m) (lin : Bool),
    1 ≤ k → k < m → lsrRegular lin (lsrEst X P (k-1)) y → lsrFixed (lsrEntry P k) y →
    j ∉ lsrEntry P k y → lsrEntry P (k+1) y = insert j (lsrEntry P k y) →
    (∀ᶠ t in 𝓝 y, lsrEntry P (k+1) t = insert j (lsrEntry P k y)) ∧
    lsrRegular lin (lsrGamma P k) y ∧ lsrRegular lin (lsrEst X P k) y ∧
    lsrLipNear (lsrGamma P k) y ∧ lsrLipNear (lsrEst X P k) y
def lsrDouble (P : lsrV n → lsrTrack n m) (k : ℕ) (y : lsrV n) (i j : Fin m) :=
  1 ≤ k ∧ k+2 ≤ m ∧ i ≠ j ∧ i ∉ lsrEntry P k y ∧ j ∉ lsrEntry P k y ∧
  lsrFixed (lsrEntry P k) y ∧ lsrEntry P (k+1) y = lsrEntry P k y ∪ {i,j}
def claim_20 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (P : lsrV n → lsrTrack n m),
  lsrDesign X → lsrField X P → ∀ k y i j, lsrDouble P k y i j →
  ∀ᶠ t in 𝓝 y,
    let B := lsrEntry P (k+1) t \ lsrEntry P k t
    (B = {i} ∨ B = {j} ∨ B = {i,j}) ∧
    lsrEst X P k t = lsrRay (lsrEst X P (k-1) t) (lsrGamma P k t) (lsrU X P k t) ∧
    ContinuousAt (lsrGamma P k) t ∧ lsrLipAt (lsrGamma P k) t ∧
    ContinuousAt (lsrEst X P k) t ∧ lsrLipAt (lsrEst X P k) t
def claim_21 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (P : lsrV n → lsrTrack n m),
  lsrDesign X → lsrField X P → lsrPC X → ∀ k y i j, lsrDouble P k y i j →
  ∀ᶠ t in 𝓝 y, ContinuousAt (lsrEst X P (k+1)) t ∧ lsrLipAt (lsrEst X P (k+1)) t

lemma lsrFullOrth {X : lsrX n m} (ho : lsrOrth X) (h : ∀ j, lsrLoss (X j) = 1) : lsrFull X := by
  intro A p q he j hj
  have hs (t : lsrV m) : lsrDot (lsrMix X A t) (X j) = t j := by
    rw [lsrDotMix,sum_eq_single_of_mem j hj]
    · rw [show lsrDot (X j) (X j) = 1 from h j,mul_one]
    · intro i _ hi
      rw [ho _ _ hi,mul_zero]
  exact (hs p).symm.trans ((congrArg (fun z => lsrDot z (X j)) he).trans (hs q))
noncomputable def lsrCol : lsrV 4 := fun i => if i.val < 2 then 1/2 else -1/2
noncomputable def lsrOne : lsrX 4 1 := fun _ => lsrCol
lemma lsrCentered : lsrCen lsrCol := by
  norm_num [lsrCen,lsrCol,Fin.sum_univ_succ]
lemma lsrSingle : lsrDesign lsrOne := by
  have hu (j : Fin 1) : lsrLoss (lsrOne j) = 1 := by
    norm_num [lsrLoss,lsrOne,lsrDot,lsrCol,Fin.sum_univ_succ]
  refine ⟨by decide,fun j => ⟨lsrCentered,hu j⟩,lsrFullOrth ?_ hu⟩
  intro i j hij
  exact (hij (Subsingleton.elim _ _)).elim
lemma lsrSingleFit (p : lsrV 1) : lsrFit lsrOne p = lsrScale (p 0) lsrCol := by
  ext i; simp [lsrFit,lsrMix,lsrScale,lsrOne,Fin.sum_univ_succ]
lemma lsrCorOne (r : lsrV 4) (i : Fin 1) : lsrCorr lsrOne r i = lsrDot lsrCol r := rfl
lemma lsrSingleUnit : lsrDot lsrCol lsrCol = 1 := (lsrSingle.2.1 0).2
lemma lsrSFzero : lsrFit lsrOne 0 = 0 := by
  rw [lsrSingleFit]
  ext i; simp [lsrScale]
lemma lsrSFone : lsrFit lsrOne (fun _ => 1) = lsrCol := by
  rw [lsrSingleFit]
  ext i; simp [lsrScale]
lemma lsrUnitAt : lsrAt lsrOne lsrCol 0 univ 1 (fun _ => 1) := by
  have hc : lsrCorr lsrOne (lsrCol-lsrFit lsrOne 0) = fun _ => 1 := by
    ext j;rw [lsrSFzero,sub_zero,lsrCorOne,lsrSingleUnit]
  unfold lsrAt
  rw [hc]
  have e : lsrFlip lsrOne (lsrSigns (fun _ => 1)) = lsrOne := by
    ext j i;norm_num [lsrFlip,lsrSigns,lsrSign,lsrScale]
  dsimp only
  rw [e]
  refine ⟨⟨zero_lt_one,⟨fun _ => by simp,0,by simp⟩,by simp [lsrActive]⟩,univ_nonempty,?_⟩
  intro i _
  change lsrDot lsrCol (lsrFit lsrOne (fun _ => 1)) = 1
  rw [lsrSFone,lsrSingleUnit]
theorem auxrefute_Check30 : ¬ auxCheck30 := by
  intro h
  have h1 := (h 4 1 lsrOne lsrCol 0 univ 1 (fun _ => 1) lsrSingle lsrCentered lsrUnitAt 2
    (by norm_num)).2 0 (mem_univ _)
  have hz : lsrGauge (univ : lsrA 1) (fun _ => 1) = 1 := by simp [lsrGauge]
  have h2 := le_trans (abs_nonneg _) h1.le
  rw [hz] at h2
  norm_num at h2
theorem auxrefute_Check12 : ¬ auxCheck12 := by
  intro h
  let b : lsrV 1 := fun _ => 1
  have hb : lsrLasso lsrOne lsrCol 1 b := by
    refine ⟨by simp [lsrL,b],fun p _ => ?_⟩
    rw [show lsrFit lsrOne b = lsrCol from lsrSFone,sub_self]
    have hz : lsrLoss (0 : lsrV 4) = 0 := by simp [lsrLoss,lsrDot]
    rw [hz];exact lsrZero _
  have he (j : Fin 1) : lsrCorr lsrOne (lsrCol-lsrFit lsrOne b) j = 0 := by
    rw [show lsrFit lsrOne b = lsrCol from lsrSFone,sub_self,lsrCorOne]
    simp [lsrDot]
  have hc : lsrSup (lsrCorr lsrOne (lsrCol-lsrFit lsrOne b)) 0 :=
    ⟨fun j => by rw [he,abs_zero],0,by rw [he,abs_zero]⟩
  have ht := (h 4 1 lsrOne lsrCol b 1 0 lsrSingle lsrCentered hb hc 0
    (by simp [lsrSupport,b])).2
  rw [he] at ht
  norm_num [lsrSign,b] at ht

-- Source D48. A row holds eleven base 10^7 digits, with AGE least significant.
-- Each cell is scaled by 10^4. The last cell is the one-year response.
def lsrArchive : List ℕ := [
  15100000870000004859800400000380000093200015700001010000032100000200000590000,
  7500000690000003891800300000700000103200018300000870000021600000100000480000,
  14100000850000004672800400000410000093600015600000930000030500000200000720000,
  20600000890000004890300500000400000131400019800000840000025300000100000240000,
  13500000800000004290500400000520000125400019200001010000023000000100000500000,
  9700000680000004189700200000610000064800013900000890000022600000100000230000,
  13800000820000003951200300000500000099600016000000900000022000000200000360000,
  6300000920000004248500455000560000185000025500001140000026200000200000660000,
  11000000940000004477300400000420000119400017900000830000032100000200000600000,
  31000000880000005384500400000430000093400018000000850000030000000100000290000,
  10100000830000003951200200000460000057600011400000970000018600000100000220000,
  6900000770000003583500600000320000144800018400000850000028000000200000560000,
  17900000810000004304100300000620000109200018600000920000023700000100000530000,
  18500000880000005062600400000490000105400018600000970000026200000200000500000,
  11800000730000004290500300000720000115400020200000910000024000000100000610000,
  17100000810000005037000700000390000184200025400001180000024700000200000340000,
  16600000980000005214900300000700000100200020700001090000030300000100000470000,
  14400000910000004941600500000390000147000021400001110000027500000200000680000,
  9700000870000004442700400000420000103000016200000840000025400000100000380000,
  16800000780000004543300300000600000108200018700000830000024700000100000410000,
  6800000950000004510900300000500000087800015600000820000021100000100000350000,
  4900000870000003850100300000540000098600016200000950000024300000200000250000,
  6800000880000003970300300000560000120400018700000920000026000000100000250000,
  24500001240000006107000600000350000085200021000001036700032000000200000610000,
  18400000780000004356700400000480000103400016700000880000029700000100000310000,
  20200000830000004852000500000340000118400017800000830000025200000200000300000,
  13700000900000004174400200000570000054000012400000870000019200000100000190000,
  8500001010000004465900300000530000087600015800000830000031900000100000420000,
  13100000780000004634700300000480000091400016000000730000024400000100000630000,
  28300001040000005293300200000640000054200015800001130000025800000200000670000,
  12900000890000004343800300000560000110600018200000890000030500000100000320000,
  5900000810000004234100200000660000081200016100000710000020300000100000420000,
  34100000980000004644400700000220000107200015000001030000038000000200000580000,
  8700000920000004442700200000820000058000015700000940000021700000100000570000,
  6500000750000003989000300000520000084200014700000780000020500000100000530000,
  10200000960000004875200262000860000112800022500000803300023500000200000620000,
  26500000850000005241700300000600000097200019500001100000028500000100000520000,
  27600000900000004828300300000580000088000017100000780000027400000100000460000,
  25200000970000005425000600000440000163600025300001230000033000000200000480000,
  9000000920000004852000400000460000119400019100000730000027700000200000480000,
  10000001140000004779100500000430000162200022900001010000025600000200000500000,
  5500000890000004094300300000540000069000013500000630000020100000100000210000,
  6100000830000004532600450000340000100400015300000903300025400000200000320000,
  9200001090000004174400200000820000109000020400000740000024200000100000540000,
  25900000870000004997200600000290000118400017700000970000032700000200000610000,
  5300000790000004477300400000470000116400018100001040000023100000200000560000,
  19000000700000004553900300000510000085000015500000850000025300000100000330000,
  14200000710000004442700300000430000068000012800000780000019600000100000270000,
  7500000860000003989000300000610000119200019100000980000022500000200000670000,
  14200000880000005030400600000300000119400018000000930000027700000200000370000,
  15500000930000004406700300000490000091600015700000990000025700000100000580000,
  22500000860000004615100400000420000096800015900001030000027900000200000650000,
  5900000880000004442700400000570000144000021800000930000025500000100000340000,
  10400001030000004276700400000540000129600019800001150000024900000100000460000,
  18200000930000004189700300000640000126800020400000970000028700000100000350000,
  12800000930000003912000300000730000101000018400000840000021800000100000370000,
  5200000870000005010600415000400000096000016600000870000030200000100000370000,
  3700000750000004025400200000640000048800012400000800000020500000100000410000,
  17000000790000004634700200000990000078400019800001050000020400000100000600000,
  17000000960000005062600400000580000146400023600000980000024000000200000660000,
  6100000830000004077500200000640000065200014100000830000026000000100000290000,
  14400000960000005043400600000280000098000015700000790000026800000200000370000,
  5200000850000003737700300000660000106600018100000830000025700000200000410000,
  12800000740000004304100400000460000143200020400000770000022900000100000390000,
  7100000940000004430800300000490000077200014300000830000024000000200000670000,
  16300000950000005105900600000350000125000019300001120000024100000200000360000,
  15000000960000004644400600000300000123200017400000850000024700000200000460000,
  9700000920000004510900402000460000120800018500000896700025000000200000600000,
  16000000920000004499800400000470000100000016500000830000023600000200000590000,
  17800000960000004077500300000460000076200013400000930000022100000100000530000,
  4800001010000003951200300000690000109600018900000910000019900000100000480000,
  27000001060000004934500400000470000132200020700001310000029500000100000480000,
  20200000870000005568300400000650000146600026400000910000026000000200000660000,
  11100000890000004585000500000480000149400021700000940000024500000200000520000,
  8500001090000004682100300000610000126400020900001110000026600000200000520000,
  4200000980000004709500400000440000114800018100000870000023500000200000460000,
  17000000950000004304100277000350000047200009700001150000029000000200000400000,
  20000000910000003828600300000540000097800016100000730000023000000100000220000,
  25200000710000005112000400000350000071800014000000880000021000000100000500000,
  11300000850000003891800400000530000128200019100000870000022900000100000200000,
  14300000900000004920000400000640000149600024100001070000027500000100000680000,
  5100000910000004574700500000440000133600019700000860000024300000200000520000,
  5200000720000003871200300000770000126400021300000870000023100000100000440000,
  21000000810000004465900300000470000081600014600000810000027300000100000380000,
  6500000600000003891800271000620000096200016800000653300022700000100000490000,
  14100000740000004189700300000540000114800018200000950000033000000100000610000,
  5500000830000003583500400000390000105800015200000830000019400000200000290000,
  13400000820000005112000300000760000125800023500000980000025800000100000610000,
  4200001080000004262700300000600000091800016600000750000022600000200000340000,
  11100000960000004369400300000680000105200018900000890000021900000100000360000,
  9800000940000003850100200000710000086600016700000830000024000000100000520000,
  16400000960000005049900500000470000156800023500000790000031200000100000610000,
  4800000940000004779100300000670000102200019300001230000026800000100000430000,
  9600000780000004276700279000670000105600018700000650000020400000100000350000,
  9000000690000004189700300000690000106800018900000910000024800000100000270000,
  16200000900000004654000400000380000097000015600000710000021000000100000290000,
  15000000990000005308300500000380000107600018600001090000027300000200000640000,
  27900001100000004672800500000410000142600020500000873300034600000100000410000,
  9200000750000004574700300000520000106600017800000910000025900000200000490000,
  8300000780000004770700500000460000139400020900000980000020400000100000480000,
  12800000910000005049900400000580000143800023300000880000028000000100000530000,
  10200001000000004304100300000670000115200019700001130000022200000200000530000,
  30200000910000004585000300000650000131400021600000900000029000000100000230000,
  19800000840000004521800500000400000160600021900000980000030200000200000650000,
  9500000760000003970300300000560000104400017100000940000032400000100000410000,
  5300000960000004521800400000460000101600016600000830000023400000200000550000,
  13400000710000003989000300000520000093200015600000820000019300000100000220000,
  14400000900000004060400550000340000141400018700000786700031000000100000560000,
  23200001010000005141700480000300000079800014400001033300030600000200000540000,
  8100001170000004356700543000350000139400019000000953300025500000200000590000,
  10400000950000003258100300000580000089800015300000880000023400000200000600000,
  5900000800000004382000300000680000122000020600000870000026800000100000540000,
  24600000920000004382000400000490000128000019300000870000028300000100000250000,
  29700001130000005153300500000370000128400020000001130000027700000200000540000,
  25800000970000005730100463000430000094400019900001130000036600000100000550000,
  22900000920000005560700700000370000147000023600000930000026500000200000400000,
  27500000980000004882800500000440000128600019900001150000031800000200000620000,
  28100001240000005509400600000370000135600022200001200000024400000100000650000,
  17900001050000004867500500000390000141000020600001020000025400000200000330000,
  20000000980000004941600300000590000088000017500000940000022000000100000530000,
  20000000860000004204700400000450000103600016200000980000026800000100000350000,
  17300000940000004859800500000400000129200019500001010000028000000100000660000,
  18000001030000004997200600000350000156400022100001010000033900000200000620000,
  8400001090000004812200909000330000242400030000000943300029600000200000500000,
  12100000880000004465900300000560000090600016400000970000028600000100000470000,
  16100000930000005525500400000400000074800016500000940000025600000200000470000,
  9900000780000003610900200000610000080600014900000870000020700000100000240000,
  10900000680000004691300300000710000124200021700000910000026200000200000580000,
  11500000740000004304100300000580000112200018500000870000020600000100000340000,
  26800001200000005068900500000420000122200019600000960000027900000100000510000,
  27400001090000004890300400000480000112400018700001250000035300000200000310000,
  15800000720000004127100300000540000108600017500000750000019900000100000220000,
  10700000970000004499800400000500000146000021400000920000024400000200000530000,
  8300000840000003850100300000490000069600012800000830000021400000200000370000,
  10300000800000004343800300000670000115600019800000850000030400000100000280000,
  27200001050000005198500510000300000088000015400000840000031600000100000470000,
  8500000860000003912000200000630000072000014500000780000018800000100000230000,
  28000000880000004828300400000480000105000017800001230000031000000100000500000,
  33600001090000004948800400000440000093800016600001170000036700000200000580000,
  28100000900000005241700400000420000084200016400001100000032100000100000550000,
  11800000950000004276700400000380000114600016700001070000027700000200000600000,
  31700001230000005135800760000280000152000021400000810000030800000100000410000,
  23500000910000005141700400000510000143800022900001060000027500000200000600000,
  6000000810000004189700300000700000119800020300000920000026900000100000400000,
  17400000930000004709500600000340000147800020400000900000030700000200000570000,
  25900000790000004465900300000530000094600016500001130000038300000100000370000,
  17800000930000004804000500000380000135600019800000950000031900000200000400000,
  12800001010000004927300476000420000130400020000000890000035000000100000330000,
  9600000910000004304100400000550000146200021600000890000027800000200000320000,
  12600000820000005313200600000310000102400017400000810000025900000200000350000,
  28800000890000004430800400000410000106200016400001020000032900000100000550000,
  8800000880000004543300300000640000100200018300000930000026000000100000490000,
  29200001090000004934500700000320000158200021800001150000026300000200000390000,
  7100000940000004262700400000460000125800018600001130000022300000200000600000,
  19700000920000004736200400000490000132200020400000930000028300000200000670000,
  18600001030000005056200500000490000170600025100001090000032000000200000410000,
  2500000830000004406700300000530000092600016200000950000025400000100000440000,
  8400000980000004753600461000460000142800021200000893300023300000200000480000,
  9600000790000004304100388000490000126200019000000743300020300000100000450000,
  19500000870000005105900400000460000120000019900001200000030400000100000470000,
  5300000800000004248500300000510000107000017200000730000020600000100000460000,
  21700001120000005472300700000390000199400028600001150000032300000200000360000,
  17200000910000004304100400000490000108200017200000730000029200000100000340000,
  13100001060000004382000400000480000119000018300001170000033100000200000530000,
  21400000880000004836300300000770000106800020900001010000024600000100000610000,
  5900000880000004025400300000630000087800016200000810000020200000100000370000,
  7000000660000003784200300000460000070200012500000840000020800000200000330000,
  22000001170000005493100513000400000116400020500001056700032800000100000680000,
  26800001220000005398200700000340000155800023400000940000031900000200000490000,
  15200000960000006107000600000370000105200023200001090000023900000100000480000,
  4700000870000003583500300000660000105800017900000840000024500000200000550000,
  7400000800000004077500300000450000077200013400000660000022100000100000430000,
  29500001120000005446700500000450000125600021700000970000033000000200000600000,
  10100000780000004442700300000470000073000013700000930000019000000200000310000,
  15100000930000004828300300000390000055000011900000820000027300000200000530000,
  12700000920000004343800300000520000098600016600000870000022800000100000670000,
  23700000960000004605200400000520000132000020400001060000028200000200000610000,
  22500000990000005433700624000330000127200020600000873300028900000100000620000,
  8100000840000004110900300000690000125800020700000870000025600000100000600000,
  15100000890000004795800500000380000141800020400000910000024900000100000420000,
  10700000910000004820300500000370000119200018100001050000026800000200000380000,
  6400000760000004356700400000590000147400022200000790000022400000100000620000,
  13800000890000004812200600000390000172400023600001110000026900000200000610000,
  18500001050000004812200400000470000114400018600001130000023100000200000610000,
  26500000990000005049900400000410000098800017100000880000028600000100000530000,
  10100000870000005379900500000320000099600017500000970000024700000200000280000,
  13700000820000005159100700000310000152200021800000890000030300000200000260000,
  14300000660000003688900200000630000063000013400000870000021300000100000300000,
  14100000890000004625000400000620000160600024300001090000026100000100000500000,
  7900000850000004418800400000530000117400018700000950000020200000100000480000,
  29200000900000004897800500000370000112200017600001030000025200000100000510000,
  17800000890000004753600300000410000066800013100000820000022500000200000470000,
  9100000770000004317500300000590000129000020300000970000023500000200000640000,
  11600000960000005075200600000390000169000024000000760000025900000200000510000,
  8600000970000004663400300000470000083800015200001040000020900000100000300000,
  12200000970000004727400500000390000146400020800000990000028700000200000560000,
  7200000940000004276700400000600000138600021300000850000022100000100000420000,
  12900001000000004787500500000350000124000018300001150000026700000200000620000,
  14200000770000003828600300000460000093800014900000870000031400000100000340000,
  9000000930000005627600368000600000105400022100001046700022200000100000600000,
  15800001020000004330700349000650000146800022700000923300021000000100000640000,
  3900000980000004060400300000600000110400018200000900000021200000200000390000,
  19600000840000005568300500000550000173600028100001050000026500000200000710000,
  22200000980000004920000600000390000151600021800001100000029200000200000480000,
  27700001100000004663400500000370000110800016900001030000027000000200000790000,
  9900000850000005337500400000500000085400017700000990000030700000100000400000,
  19600000920000004744900500000440000140000020700000920000028800000200000490000,
  20200001000000005147500300000570000106600019800001030000030600000100000510000,
  15500001200000004625000500000420000139600020200001170000030100000100000570000,
  7700000880000004510900500000290000104800015200001140000024700000200000590000,
  19100000770000004276700300000690000145600022900000990000027700000100000510000,
  7000000860000004394400300000500000104800017100001010000029800000100000740000,
  7300000960000004634700300000690000135400022500001050000026700000100000670000,
  4900000930000004394400300000570000114800018800000880000019800000100000490000,
  6500000780000004204700200000780000063600015500000880000023300000100000570000,
  26300001170000005043400400000380000095000016400001230000035100000200000560000,
  24800001030000005141700800000310000162800022800001090000029700000200000520000,
  29600001020000005010600400000540000139000022300001240000029300000100000690000,
  21400000880000004718500500000380000124600018500000830000020300000100000370000,
  18500000840000004654000300000520000068000014100000890000022500000100000240000,
  7800000750000003526400300000530000094200015400000930000022700000200000550000,
  9300000820000004654000400000410000116000017800000870000022800000100000360000,
  25200000960000004654000300000440000085000015000001070000024000000200000420000,
  15000000790000004442700300000530000077000014700000760000024200000100000210000,
  7700000890000004248500300000500000089000015300000620000020200000100000410000,
  20800000920000005332700500000310000087600016000001090000029400000200000570000,
  7700000780000004204700300000580000099600017100000870000022100000200000200000,
  10800000930000004219500270000700000105400018900001113300023600000200000670000,
  16000000790000004343800400000530000120600018900000770000025200000100000340000,
  5300000940000004382000300000610000115000019200000860000024900000200000410000,
  22000001080000005193000602000500000215000030100000780000033000000200000380000,
  15400000940000004744900400000510000121000019500001010000023500000100000510000,
  25900000990000004905300559000390000152000021800000913300026400000200000520000,
  9000000820000004356700300000630000093400017200000800000029800000100000670000,
  24600001050000005347100373000520000100000019400001080000030000000100000610000,
  12400001030000004585000442000330000093400014600001116700025000000200000670000,
  6700000940000005087600500000540000160600024700001050000027000000100000560000,
  7200000910000004110900305000620000114800018900000746700020000000100000640000,
  25700000860000004762200600000290000110600016300001120000025500000200000580000,
  26200001030000005366000400000670000140200025000000910000028200000100000550000,
  27500000960000005010600500000380000114000018200001140000033300000200000620000,
  17700001050000004317500385000520000133000020000000960000025600000200000570000,
  7100000740000003784200300000450000072200012600000880000024200000200000200000,
  4700000810000004158900400000470000105200016500000980000022100000200000530000,
  18700000900000004158900300000560000084200015300000890000031400000200000320000,
  12500000600000004094300300000580000078000014800000860000023100000100000410000,
  7800000770000005135800380000650000148000024700000766700023400000100000600000,
  5100000690000004521800300000690000103600019100000830000018800000100000260000,
  25800001010000005342300700000430000197200028200001120000030800000100000370000,
  21500000930000005411600500000450000134200022400001100000032000000100000450000,
  30300001000000005472300400000410000090400017900001160000031600000100000670000,
  24300001010000005568300700000340000146600023300001200000035500000200000340000,
  9100000840000004595100545000380000149200020700000783300031900000100000500000,
  15000001080000005023900500000450000151600022700000970000029500000100000710000,
  31000001130000005958400600000400000107600022500001170000031600000200000570000,
  15300000930000004605200300000610000103000018400000930000020300000100000490000,
  34600000940000004948800500000370000102800016800000810000041300000100000350000,
  6300000790000004585000300000640000100400018400001020000021200000200000410000,
  8900001050000004234100626000310000149200019400000823300024100000200000700000,
  5000000930000004158900421000425000123700017900001070000023000000100000520000,
  3900000870000003761200200000910000095400019500000780000025600000100000600000,
  10300000950000004499800200000980000099000021500001250000022500000100000620000,
  30800000920000005023900500000440000126600020100001230000038200000200000440000,
  11600000870000003850100300000510000094600015500000810000019200000200000280000,
  14500000860000003989000400000360000109200015600000850000029000000200000580000,
  7400001010000004804000365000520000113600019000000896700024000000200000390000,
  4500000920000003688900200000830000092000018300000980000020600000200000340000,
  11500000980000004897800500000510000166200024400000700000026300000100000650000,
  26400001090000004962800600000360000139400020400001150000034600000200000660000,
  8700000820000004510900200000930000108800022000000870000023400000100000510000,
  20200000950000004736200300000540000085200016200001190000029200000200000500000,
  12700000930000004442700400000390000102000015800001070000027200000200000590000,
  18200000690000004442700305000440000073000013400000783300027000000100000520000,
  24100001000000005808100600000400000136400024300001080000024500000200000690000,
  6600000950000004812200400000460000113400018400001050000024100000100000530000,
  9400001080000004762200400000440000105600017300000980000025300000200000470000,
  28300000860000005273000400000670000174000028000001130000028800000100000520000,
  6400000950000004406700200000680000065600015000000950000020900000100000390000,
  10200000990000004654000500000350000128000018400000700000023000000200000670000,
  20000000850000004465900300000540000098600017000000960000024100000200000590000,
  26500000870000004820300400000550000122200020200001060000028100000200000510000,
  9400000920000004905300400000480000096000017100000780000018000000200000230000,
  23000000980000004543300500000530000181200025300000930000025900000100000680000,
  18100000840000003891800300000550000092200015700000850000021500000100000440000,
  15600000780000004672800400000330000086600014100001030000024300000200000600000,
  23300000860000005298300700000290000129000019800000900000024500000100000520000,
  6000000900000004430800200000880000060200016500000720000021300000100000380000,
  21900000900000004997200500000550000195400028000000900000025800000100000610000,
  8000000870000003871200400000600000151400022100001010000024800000200000680000,
  6800000830000005313200600000380000149400022800000830000031500000200000280000,
  33200001020000004969800500000350000126200019000001020000033500000200000650000,
  24800000770000005278100400000520000142800023400001130000028100000100000690000,
  8400000820000003951200215000710000071600015300000853300024300000100000510000,
  20000000910000004043100408000500000142600020400000983300035000000100000290000,
  5500000830000003828600400000410000126800017700000930000023500000200000550000,
  8500000920000004820300300000530000107200018500000830000030000000200000340000,
  8900000770000004025400300000590000099800017000000830000020700000100000670000,
  3100000780000003931800300000510000099800016100000760000025600000100000490000,
  12900000880000004304100300000410000067200012300000810000022900000200000550000,
  8300000910000004356700400000460000101400016300000900000025100000200000590000,
  27500001020000005112000404000460000106800018600000826700033200000100000530000,
  6500001000000004406700400000580000134600020900001100000024100000200000480000,
  19800000980000004983600431000490000132800021100001043300029500000100000520000,
  23600000860000005451000400000560000128400023100001220000029600000100000690000,
  25300000880000004394400600000390000189800024500001100000022800000200000600000,
  12400000750000004836300600000320000125800018300000830000022700000200000460000,
  4400000880000004204700300000480000099600016100001010000026200000200000510000,
  17200001110000004897800500000420000138200020700000960000023500000200000670000,
  11400000720000003970300219000620000063400013600000850000022100000100000490000,
  14200001110000004934500400000590000160200024700000940000026500000200000460000,
  10900000990000004442700409000460000125000018800001050000032400000100000470000,
  18000000970000004779100505000440000154200022200000780000030100000100000750000,
  14400000840000004219500300000540000106400017400000930000024200000100000280000,
  16300000910000005247000500000470000128000021300001100000031300000200000650000,
  14700000820000004510900400000490000114800018200000910000030100000100000420000,
  9700000910000004521800300000650000128600021200000790000024500000100000510000,
  22000001010000005463800500000410000101800019000000950000027700000200000530000,
  19000001080000004912700496000480000162800023800001106700023200000100000540000,
  10900000990000004744900300000670000121000021100001020000027000000100000730000,
  19100001060000004955800300000670000080600017600001080000026800000100000540000,
  12200000920000005003900600000450000174200024900000930000029200000100000420000,
  23000001060000005723600790000290000138800022900001176700031200000100000750000,
  24200001110000006104800828000250000092400020700001126700032100000200000550000,
  24800001050000006056800700000350000112600023300001090000025700000200000680000,
  24900000960000005366000700000380000165200024600000980000026900000100000570000,
  19200001030000005568300637000380000151600024200000753300031400000100000480000,
  13100000980000004969800500000390000116200018400000850000025600000200000610000,
  23700000900000004634700400000550000131400020700001030000037000000100000690000,
  7800000960000004625000400000470000100600016800000770000032600000100000380000,
  13500001020000004454300300000550000096800016900000940000021200000200000450000,
  24400000950000004382000600000320000139000018700001070000029200000200000510000,
  19900000900000004189700400000390000085800013800000840000024000000200000710000,
  27000001000000005267900500000340000108200018100001170000036100000100000570000,
  16400000990000004962800500000340000114400017700001030000025800000200000560000,
  7200000780000003951200300000480000078600013700000880000022000000200000320000,
  9600000770000004077500300000670000111200019000000910000021900000100000500000,
  30600001040000005529400800000330000172600025600000840000034300000100000430000,
  9100000920000004700500500000390000120000018100001150000025200000200000540000,
  21400000770000004394400400000430000130800019000000850000023300000100000310000,
  9500000950000005118000400000590000151600024400000800000025700000100000560000,
  21600000840000004248500300000550000113000018200001330000025100000100000440000,
  26300000870000004369400400000410000116200017300001110000031900000200000570000,
  17800000970000004382000400000410000127000018400001110000028400000200000640000,
  11300000930000004007300300000600000121000019200001210000028100000100000430000,
  20000000840000004718500500000460000156600022500000830000025300000100000190000,
  13900000910000004634700500000470000152400022000000850000026100000200000710000,
  13900000950000005327900600000440000196800028200001040000028000000200000500000,
  8800000840000004682100400000510000107400018000000730000023600000200000590000,
  14800000910000004521800300000710000096600018600000930000024500000100000570000,
  8800000740000003970300500000230000085400011900000820000021000000200000490000,
  24300001240000005411600400000490000104200019800001260000032000000200000410000,
  7100000810000004007300300000480000071000013000000850000022600000200000250000,
  7700000820000004418800200000820000053400015200000810000019700000200000520000,
  10900000920000006093600500000520000113400025400000840000021200000100000340000,
  27200001060000005455300500000500000172200026900001010000030600000200000420000,
  6000000940000004276700400000460000101600016200000990000025500000200000280000,
  5400000730000004330700400000540000125800019500000900000023300000200000470000,
  22100000770000005187400400000450000096200017700001000000031000000200000320000,
  9000000800000003737700267000610000093600016300000870000018500000100000430000,
  31100001060000004804000500000430000126600019400001040000026900000200000590000,
  28100001010000004787500400000480000107000017900001010000028300000100000530000,
  18200000970000003850100200000640000084600015800001030000025700000100000600000,
  32100001010000004682100400000430000098400016300001150000036100000200000540000,
  5800000940000004852000484000320000097400015500000946700024100000200000350000,
  26200001150000004804000500000390000118600018200000890000025800000200000490000,
  20600001150000004983600400000480000118800019600000910000022800000100000580000,
  23300001030000005420500600000380000135800021900000900000039100000200000360000,
  24200000990000005010600500000440000137000021100000990000042200000200000460000,
  12300001110000005579700500000430000109000020500000990000026600000200000440000,
  16700000980000004585000450000380000113000017100000830000029900000100000460000,
  6300000730000003970300300000700000107400018800000780000021000000100000540000,
  19700000870000005950600500000460000103200022600001090000025500000200000630000,
  7100000860000004521800400000570000123600019900000900000024200000200000410000,
  16800000910000004174400300000490000079000014100000930000025400000100000280000,
  14000000720000004634700300000520000070400014300000750000023200000100000190000,
  21700000960000004948800400000570000129800021500001260000026100000200000610000,
  12100000910000005147500642000430000198600027600000930000032700000100000480000,
  23500000760000004744900600000330000144000020000001000000027300000200000540000,
  24500000820000004890300500000360000122400018500000930000026600000200000530000,
  4000000970000004127100200000560000041600011000001010000022800000100000480000,
  5200000850000004077500315000460000087200014500001116700028800000100000530000,
  10400000780000004499800400000410000099000015800000730000018100000200000290000,
  13200001000000005783800400000380000069000017200000880000032000000100000620000,
  8800000930000004442700300000520000097000016600000920000023700000200000500000,
  6900000820000004905300400000590000171000025700000960000023600000200000580000,
  21900000880000004356700300000510000076400014300001090000024600000200000550000,
  7200000920000004304100300000640000104200018300000900000022600000100000540000,
  20100000730000003496500400000420000104400015300000730000027800000100000360000,
  11000000820000004934500400000440000112200018400001110000024100000200000630000,
  5100000700000004189700300000630000104800018100000700000026500000200000470000,
  27700001090000005774600500000370000100600020200001120000032800000200000510000,
  6300000790000003663600300000550000083200014600000760000019900000100000420000,
  11800001070000004189700400000530000138800020500000940000023600000200000370000,
  6900000860000004204700300000540000100600016800000820000022100000100000280000,
  27300000930000006068400600000310000080600019800001110000028100000100000580000,
  25800000780000004990400400000530000101600018400000860000026500000100000320000,
  4300000830000003583500300000550000080800014300000880000023500000200000250000,
  19800000970000005037000337000460000078200015500000856700026000000100000630000,
  24200000750000005135800400000490000136000021900000850000027800000100000520000,
  23200000960000005075200400000460000123000020100001090000028500000200000650000,
  17500000890000004262700300000690000092800017600001210000030600000100000420000,
  9300001010000004174400200000700000081000016400000780000022200000100000530000,
  16800001020000004812200600000330000128400018600000880000023300000200000790000,
  27500001010000005318100400000440000100200018500000930000035400000100000430000,
  29300000890000004343800300000520000097600016500001150000031400000100000440000,
  28100000840000005043400400000310000051000011300001190000037800000200000620000,
  7200000580000004025400300000590000091800016200000700000018900000100000330000,
  14000000960000004110900464000420000140800019500000793300035000000100000560000,
  18900001010000005278100471000450000127800021200001260000021700000100000660000,
  18100000900000004976700600000390000162000023000001110000025300000200000340000,
  20900000810000005366000500000420000139200022400000970000023800000200000460000,
  13600000850000004077500200000550000069200013600000820000031800000100000500000,
  26100001120000004709500400000540000123800020000001130000034300000100000690000,
  11300000960000004248500300000630000120000019700000870000026300000100000340000,
  13100000930000005241700656000410000190200026900000933300027000000200000710000,
  17400000920000004804000600000380000145600020800000800000027200000100000470000,
  25700001000000004317500416000450000127000018700001233300033800000100000410000,
  5500000920000004127100349000510000114600017800000730000033000000100000340000,
  8400000930000004406700400000690000175600026100000870000024100000100000510000,
  4200000900000003828600300000530000078800014100000790000021300000100000430000,
  14600001060000004276700500000380000137600019000000946700023000000100000550000,
  21200000950000005187400600000380000144200021800001010000027900000200000590000,
  23300000890000005087600400000570000156600024600001100000033600000200000270000,
  9100000800000004812200700000300000162400021700001030000022700000200000510000,
  11100000970000004905300500000370000113000017700000890000027400000200000490000,
  15200000790000004418800200000560000043400011600000710000022600000100000270000,
  12000001120000005030400563000410000159400023100001073300023200000200000570000,
  6700000990000004143100300000480000075400013600000930000026900000200000390000,
  31000001230000005366000500000430000129200021500001200000034600000200000620000,
  9400000820000004356700340000650000142000022300000880000023300000100000370000,
  18300000870000004532600500000420000144400020500000800000021100000100000460000,
  6600000910000004477300300000590000085400016200001010000023500000200000680000,
  17300001170000005252300470000490000144000023100000930000031500000100000510000,
  7200000890000004077500300000830000128200022300000860000020800000100000410000,
  4900000990000004143100300000580000122400019300000970000026500000100000530000,
  6400000820000004219500400000450000118400017700000830000024200000100000450000,
  4800000800000003970300200000750000085400017100000800000019500000100000330000,
  17800000930000004983600400000420000113800018500001120000028200000200000600000,
  10400001020000004442700500000420000166000022500000750000024900000200000470000,
  13200000950000004127100377000430000106600016200000996700024900000200000600000,
  22000000850000005129900479000420000125200020100000950000030000000100000360000,
  5700000920000004595100300000970000133200025000000710000019600000100000360000]
def lsrCell (i j : ℕ) := (lsrArchive[i]?.getD 0 / 10000000 ^ j) % 10000000
def lsrPrinted (i : ℕ) := (List.range 11).map fun j =>
  let scale := if j ∈ ([2,5,8] : List ℕ) then 1000 else 10000
  (lsrCell (i-1) j + scale/2) / scale
def claim_22 : Prop := lsrArchive.length = 442 ∧
  lsrPrinted 1 = [59, 2, 321, 101, 157, 932, 38, 4, 49, 87, 151] ∧
  lsrPrinted 2 = [48, 1, 216, 87, 183, 1032, 70, 3, 39, 69, 75] ∧
  lsrPrinted 3 = [72, 2, 305, 93, 156, 936, 41, 4, 47, 85, 141] ∧
  lsrPrinted 4 = [24, 1, 253, 84, 198, 1314, 40, 5, 49, 89, 206] ∧
  lsrPrinted 5 = [50, 1, 230, 101, 192, 1254, 52, 4, 43, 80, 135] ∧
  lsrPrinted 6 = [23, 1, 226, 89, 139, 648, 61, 2, 42, 68, 97] ∧
  lsrPrinted 441 = [36, 1, 300, 95, 201, 1252, 42, 5, 51, 85, 220] ∧
  lsrPrinted 442 = [36, 1, 196, 71, 250, 1332, 97, 3, 46, 92, 57]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem prove_claim_22 : claim_22 := by unfold claim_22; decide

noncomputable def lsrCenter (v : lsrV n) : lsrV n :=
  fun i => v i - (∑ j, v j)/n
noncomputable def lsrStandard (v : lsrV n) : lsrV n :=
  lsrScale (Real.sqrt (lsrLoss (lsrCenter v)))⁻¹ (lsrCenter v)
noncomputable def lsrDiab : lsrX 442 10 :=
  fun j => lsrStandard fun i => (lsrCell i.val j.val : ℝ)/10000
noncomputable def lsrResp : lsrV 442 :=
  lsrCenter fun i => (lsrCell i.val 10 : ℝ)/10000
def lsrSquares : List (Fin 10) := (List.finRange 10).filter fun i => i.val ≠ 1
def lsrPairs : List (Fin 10 × Fin 10) := (List.finRange 10).flatMap fun i =>
  ((List.finRange 10).filter fun j => i < j).map fun j => (i,j)
noncomputable def lsrInteraction (X : lsrX n m) (a : Fin m × Fin m) : lsrV n :=
  lsrStandard fun i => X a.1 i * X a.2 i
noncomputable def lsrQuad : lsrX 442 64 := fun j =>
  if h : j.val < 10 then lsrDiab ⟨j.val,h⟩
  else if j.val < 19 then
    let k := lsrSquares[j.val-10]?.getD 0
    lsrInteraction lsrDiab (k,k)
  else lsrInteraction lsrDiab (lsrPairs[j.val-19]?.getD (0,0))
def lsrSamePath (X : lsrX n m) (y : lsrV n) (P Q : lsrTrack n m) :=
  ∀ b, lsrAlong X y P b ↔ lsrAlong X y Q b
def lsrOrder10 (P : lsrTrack 442 10) :=
  P.A 0 = {2} ∧ P.A 1 = {2,8} ∧ P.A 2 = {2,8,3} ∧ P.A 3 = {2,8,3,6} ∧
  ∃ j, j < P.L ∧ P.A j = univ ∧ 0 < j ∧ P.A (j-1) = univ.erase 0
def claim_23 : Prop :=
  lsrLasso lsrDiab lsrResp 0 0 ∧
  (∃ p, lsrLasso lsrDiab lsrResp 3460 p ∧ lsrOLS lsrDiab lsrResp p ∧ lsrL p < 3460) ∧
    ∃ b, lsrLasso lsrDiab lsrResp 1000 b ∧ lsrSupport b = {2,8,3,6}
def lsrFigureOneData : Prop :=
  (∃ P, lsrRun lsrMode.lasso lsrDiab lsrResp P ∧ lsrOrder10 P) ∧
  ∃ ε : ℝ, 0 < ε ∧ ∃ I M, M 0 = 0 ∧ lsrMicro lsrDiab lsrResp 6000 ε I M
def claim_26 : Prop :=
  (∀ n (X : lsrX n 2) (y z : lsrV n) (P : lsrTrack n 2), lsrDesign X → lsrCen y →
    lsrProj X univ y z → lsrRun lsrMode.ordinary X y P → P.L = 2 →
    lsrDot (X 0) z > |lsrDot (X 1) z| →
    lsrDot (X 1) (z-lsrFit X (P.b 1)) > 0 →
    let v := lsrFit X (P.b 1)
    let w := lsrFit X (P.b 2)
    lsrFit X (P.b 0) = 0 ∧ v = lsrScale (P.t 0) (X 0) ∧
    lsrDot (X 0) (z-v) = lsrDot (X 1) (z-v) ∧
    ∃ u, lsrLoss u = 1 ∧ lsrDot (X 0) u = lsrDot (X 1) u ∧
      w = lsrRay v (P.t 1) u ∧ w = z) ∧
  (∀ (n m : ℕ) (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m), 2 < m →
    lsrDesign X → lsrCen y → lsrRun lsrMode.ordinary X y P → 2 < P.L →
    (P.A 1).card = 2 → ∀ z, lsrProj X (P.A 1) y z → lsrFit X (P.b 2) ≠ z) ∧
  claim_41 ∧
  ∃ (n m : ℕ) (X : lsrX n m) (y : lsrV n) (P Q : lsrTrack n m), 2 < m ∧ lsrDesign X ∧
    lsrCen y ∧ lsrRun lsrMode.ordinary X y P ∧ lsrRun lsrMode.stage X y Q ∧
    ¬lsrSamePath X y P Q
def claim_32 : Prop :=
  ∃ P Q R, lsrRun lsrMode.ordinary lsrDiab lsrResp P ∧ lsrRun lsrMode.lasso lsrDiab lsrResp Q ∧
    lsrRun lsrMode.stage lsrDiab lsrResp R ∧ P.L = 10 ∧ lsrOrder10 P ∧
    (∀ k, k+1 < 10 → P.C (k+1) < P.C k) ∧
    ¬lsrSamePath lsrDiab lsrResp P Q ∧ ¬lsrSamePath lsrDiab lsrResp P R

noncomputable def lsrR2 (y z : lsrV n) := 1 - lsrLoss (y-z)/lsrLoss y

def lsrInteractions4 : List (Fin 10 × Fin 10) := [(2,8),(2,3),(2,6),(8,3),(8,6),(3,6)]
def claim_54 : Prop := ∃ P, lsrRun lsrMode.ordinary lsrDiab lsrResp P ∧ P.A 3 = {2,8,3,6} ∧
  lsrInteractions4.length = 6 ∧
  (∀ i ∈ P.A 3, ∀ j ∈ P.A 3, i ≠ j →
      (i,j) ∈ lsrInteractions4 ∨ (j,i) ∈ lsrInteractions4) ∧
  ∃ (Y : lsrX 442 6) (Q : lsrTrack 442 6), (∀ j, Y j =
    lsrInteraction lsrDiab (lsrInteractions4[j.val]?.getD (0,0))) ∧
      lsrRun lsrMode.ordinary Y (lsrResp-lsrFit lsrDiab (P.b 4)) Q
noncomputable def lsrCpPath (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) (k : ℕ) :=
  let v := lsrLoss (y-lsrFit X (P.b P.L)) / ((n:ℝ)-m-1)
  lsrLoss (y-lsrFit X (P.b k))/v - n + 2*k
def lsrBestCp (X : lsrX n m) (y : lsrV n) (k : ℕ) :=
  ∃ P, lsrRun lsrMode.ordinary X y P ∧ P.L = m ∧ k ≤ m ∧
    ∀ l, 1 ≤ l → l ≤ m → lsrCpPath X y P k ≤ lsrCpPath X y P l
def claim_62 : Prop := lsrBestCp lsrDiab lsrResp 7 ∧ lsrBestCp lsrQuad lsrResp 16

def lsrMoments (μ : Measure (lsrV n)) (u : lsrV n) (f : lsrV n → lsrV n) :=
  ∀ i, Integrable (fun y => (f y i-u i)*(f y i-u i)) μ ∧
    Integrable (fun y => (y i-f y i)*(y i-f y i)) μ ∧
    Integrable (fun y => f y i*(y i-u i)) μ
noncomputable def lsrCp (y z : lsrV n) (v d : ℝ) := lsrLoss (y-z)/v - n + 2*d
def claim_56 : Prop := ∀ (n : ℕ) (μ : Measure (lsrV n)) (u : lsrV n) (v : ℝ)
    (f : lsrV n → lsrV n), lsrModel μ u v → lsrMoments μ u f →
  (∀ y i, (f y i-u i)^2 =
    (y i-f y i)^2 - (y i-u i)^2 + 2*(f y i-u i)*(y i-u i)) ∧
  (∫ y, lsrLoss (f y-u)/v ∂μ) =
    (∫ y, lsrLoss (y-f y)/v - (n:ℝ) ∂μ) + 2*lsrDf μ u v f
def claim_57 : Prop := ∀ (n : ℕ) (μ : Measure (lsrV n)) (u : lsrV n) (v : ℝ)
    (f : lsrV n → lsrV n), lsrModel μ u v → lsrMoments μ u f →
  (∫ y, lsrCp y (f y) v (lsrDf μ u v f) ∂μ) = (∫ y, lsrLoss (f y-u)/v ∂μ)
lemma lsrMeanZero {μ : Measure (lsrV n)} {u : lsrV n} {v : ℝ} (h : lsrModel μ u v)
    (i : Fin n) : Integrable (fun y => y i-u i) μ ∧ (∫ y, y i-u i ∂μ) = 0 := by
  letI := h.1
  obtain ⟨hi,he⟩ := h.2.2.1 i
  refine ⟨hi.sub (integrable_const _), ?_⟩
  rw [integral_sub hi (integrable_const _), he]
  simp
lemma lsrRSS {μ : Measure (lsrV n)} {u : lsrV n} {f : lsrV n → lsrV n}
    (hf : lsrMoments μ u f) : Integrable (fun y => lsrLoss (y-f y)) μ := by
  simp only [lsrLoss,lsrDot,Pi.sub_apply]
  exact integrable_finsetSum _ fun i _ => (hf i).2.1
theorem prove_claim_56 : claim_56 := by
  intro n μ u v f h hf
  letI := h.1
  have hv := h.2.1.ne'
  refine ⟨fun y i => by ring,?_⟩
  have he (i : Fin n) :
      (∫ y, (f y i-u i)*(f y i-u i) ∂μ) =
      (∫ y, (y i-f y i)*(y i-f y i) ∂μ) - v + 2*(∫ y, f y i*(y i-u i) ∂μ) := by
    obtain ⟨_,hr,hf'⟩ := hf i
    obtain ⟨hc,hv'⟩ := h.2.2.2 i i
    obtain ⟨hz,he⟩ := lsrMeanZero h i
    rw [show (fun y => (f y i-u i)*(f y i-u i)) = fun y =>
      ((y i-f y i)*(y i-f y i)-(y i-u i)*(y i-u i)) +
      2*(f y i*(y i-u i)-u i*(y i-u i)) by funext y; ring]
    erw [integral_add (hr.sub hc) ((hf'.sub (hz.const_mul (u i))).const_mul 2)]
    simp only [Pi.sub_apply]
    rw [integral_sub hr hc, hv', if_pos rfl, integral_const_mul,
      integral_sub hf' (hz.const_mul (u i)), integral_const_mul, he]
    ring
  rw [integral_sub ((lsrRSS hf).div_const v) (integrable_const _),
    integral_div, integral_div]
  simp only [lsrLoss,lsrDot,Pi.sub_apply,lsrDf]
  rw [integral_finsetSum univ (fun i _ => (hf i).1),
    integral_finsetSum univ (fun i _ => (hf i).2.1)]
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum]
  simp
  field_simp
  <;> ring
theorem prove_claim_57 : claim_57 := by
  intro n μ u v f h hf
  letI := h.1
  unfold lsrCp
  erw [integral_add (((lsrRSS hf).div_const v).sub (integrable_const (n:ℝ))) (integrable_const (2*lsrDf μ u v f)),
    (prove_claim_56 n μ u v f h hf).2]
  simp
noncomputable def lsrTrace (M : lsrX n n) := ∑ i, M i i
noncomputable def lsrMat (M : lsrX n n) (y : lsrV n) : lsrV n := fun i => lsrDot (M i) y
def claim_58 : Prop := ∀ (n : ℕ) (μ : Measure (lsrV n)) (u : lsrV n) (v : ℝ)
    (M : lsrX n n), lsrModel μ u v → lsrDf μ u v (lsrMat M) = lsrTrace M
theorem prove_claim_58 : claim_58 := by
  intro n μ u v M h
  letI := h.1
  have hv := h.2.1.ne'
  have he (i j : Fin n) : Integrable (fun y => y j*(y i-u i)) μ ∧
      (∫ y, y j*(y i-u i) ∂μ) = if j=i then v else 0 := by
    obtain ⟨hz,he⟩ := lsrMeanZero h i
    obtain ⟨hc,ha⟩ := h.2.2.2 j i
    have eq : (fun y : lsrV n => y j*(y i-u i)) =
        (fun y => (y j-u j)*(y i-u i)+u j*(y i-u i)) := by funext y; ring
    have hi : Integrable (fun y => y j*(y i-u i)) μ := by
      rw [eq]
      exact hc.add (hz.const_mul (u j))
    refine ⟨hi,?_⟩
    change (∫ y, (fun y : lsrV n => y j*(y i-u i)) y ∂μ) = _
    rw [eq, integral_add hc (hz.const_mul (u j)), integral_const_mul, he, ha]
    simp
  have eq (i : Fin n) : (∫ y, lsrMat M y i*(y i-u i) ∂μ) = M i i*v := by
    simp only [lsrMat,lsrDot,sum_mul,mul_assoc]
    rw [integral_finsetSum univ (fun j _ => (he i j).1.const_mul (M i j))]
    simp_rw [integral_const_mul, fun j => (he i j).2]
    simp [mul_ite]
  simp only [lsrDf,eq,← sum_mul]
  exact mul_div_cancel_right₀ _ hv

def lsrDual (X : lsrX n m) (A : lsrA m) (Z : lsrX n m) :=
  ∀ j ∈ A, lsrSpans X A (Z j) ∧ ∀ k ∈ A, lsrDot (Z j) (X k) = if j = k then 1 else 0
noncomputable def lsrHatM (X : lsrX n m) (A : lsrA m) (Z : lsrX n m) : lsrX n n :=
  fun i j => ∑ k ∈ A, X k i * Z k j
noncomputable def lsrLocalM (X : lsrX n m) (A : lsrA m) (Z : lsrX n m) (c : ℝ)
    (u v : lsrV n) : lsrX n n := fun i j => lsrHatM X A Z i j - c * u i * v j
noncomputable def lsrCot (u w : lsrV n) := lsrDot u w / Real.sqrt (1 - lsrDot u w ^ 2)
def lsrNormal (X : lsrX n m) (A : lsrA m) (z w v : lsrV n) :=
  lsrLoss v = 1 ∧ (∀ j ∈ A, lsrDot (X j) v = 0) ∧ ∃ a : ℝ, 0 < a ∧ w-z = lsrScale a v

def claim_68 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (A : lsrA m) (Z : lsrX n m)
    (c : ℝ) (u v : lsrV n), lsrDual X A Z → lsrSpans X A u →
  (∀ j ∈ A, lsrDot (X j) v = 0) → lsrTrace (lsrLocalM X A Z c u v) = A.card
lemma lsrHatTrace {X : lsrX n m} {A : lsrA m} {Z : lsrX n m} (h : lsrDual X A Z) :
    lsrTrace (lsrHatM X A Z) = A.card := by
  unfold lsrTrace lsrHatM
  rw [sum_comm]
  calc
    _ = ∑ _j ∈ A, (1:ℝ) := by
      refine sum_congr rfl fun j hj => ?_
      change lsrDot (X j) (Z j) = 1
      rw [lsrDotComm,(h j hj).2 j hj, if_pos rfl]
    _ = _ := by simp
theorem prove_claim_68 : claim_68 := by
  intro n m X A Z c u v h hu hv
  have ht := lsrHatTrace h
  unfold lsrTrace at ht ⊢
  simp only [lsrLocalM,sum_sub_distrib,mul_assoc,← mul_sum]
  rw [ht,show (∑ i,u i*v i) = 0 from lsrOrthDot hu hv]
  ring
def lsrRiskSensitivity : Prop := ∀ (n m : ℕ) (X : lsrX n m) (μ : Measure (lsrV n)) (u : lsrV n)
    (v : ℝ), lsrDesign X → lsrModel μ u v → ∀ k, k ≤ m → ∀ f, lsrEstimator X k f →
  ∀ y (w ε : ℝ), 0 < w → |lsrDf μ u v f-k| ≤ ε →
    |lsrCp y (f y) w (lsrDf μ u v f) - (lsrLoss (y-f y)/w - (n:ℝ) + 2*k)| ≤ 2*ε ∧
    ∀ (A : lsrA m) Z, A.card = k → lsrDual X A Z → lsrDf μ u v (lsrMat (lsrHatM X A Z)) = k
theorem lsrRiskSensitivity_proof : lsrRiskSensitivity := by
  intro n m X μ u v _ h k _ f _ y w ε _ he
  constructor
  · unfold lsrCp
    rw [show lsrLoss (y-f y)/w - (n:ℝ) + 2*lsrDf μ u v f -
        (lsrLoss (y-f y)/w - (n:ℝ) + 2*k) = 2*(lsrDf μ u v f-k) by ring,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left he (by norm_num)
  · intro A Z ha hz
    rw [prove_claim_58 n μ u v _ h,lsrHatTrace hz,ha]
def claim_63 : Prop :=
  (∀ (n m : ℕ) (X : lsrX n m), lsrDesign X → lsrOrth X → lsrPC X) ∧
  (∃ (n m : ℕ) (X : lsrX n m), lsrDesign X ∧ ¬lsrOrth X ∧ lsrPC X) ∧ ¬lsrPC lsrDiab
def lsrEstimatorMode (X : lsrX n m) (mode : lsrMode) (k : ℕ) (f : lsrV n → lsrV n) :=
  ∀ y, ∃ P, lsrRun mode X y P ∧ ∃ l, lsrIndex P k l ∧ f y = lsrFit X (P.b l)
def claim_64 : Prop := ∀ (n m : ℕ) (X : lsrX n m), lsrDesign X → lsrPC X →
  (∀ y P Q R, lsrCen y → lsrRun lsrMode.ordinary X y P → lsrRun lsrMode.lasso X y Q →
    lsrRun lsrMode.stage X y R → lsrSamePath X y P Q ∧ lsrSamePath X y P R) ∧
  ∀ (μ : Measure (lsrV n)) u v, lsrModel μ u v → lsrGaussian μ u v →
    ∀ k, k ≤ m → ∀ f mode, lsrEstimatorMode X mode k f → lsrDf μ u v f = k
def claim_65 : Prop :=
  (∀ (n m : ℕ) (X : lsrX n m), lsrDesign X → ∀ (μ : Measure (lsrV n)) u v,
    lsrModel μ u v → lsrGaussian μ u v →
      ∀ k, k ≤ m → ∀ f, lsrEstimator X k f → ∀ᵐ y ∂μ, lsrDiv f y = k) ∧
  ∃ (n m : ℕ) (X : lsrX n m), lsrDesign X ∧ ¬lsrOrth X ∧ ¬lsrPC X ∧
    ∃ k, k ≤ m ∧ ∃ f, lsrEstimator X k f ∧ ¬Continuous f

def lsrSimplexFrequency : Prop := ∀ (n m : ℕ) (X : lsrX n m) (A : lsrA m) (g : lsrV m)
    (v : lsrV n) (t : ℝ), lsrDesign X → lsrFace X A g → 0 < t →
  (∀ (N : ℕ) (count : Fin m → ℕ), 0 < N → ∑ j ∈ A, count j = N →
    v = lsrMix X A (fun j => (count j : ℝ)/N) → lsrSimplex X A v) ∧
  (lsrAffine X A v → (lsrSimplex X A v ↔ lsrCone X A (lsrScale t v)))
theorem lsrSimplexFrequency_proof : lsrSimplexFrequency := by
  intro n m X A g v t _ ha ht
  constructor
  · intro N count hn hsum hv
    refine ⟨_,fun j _ => by positivity,?_,hv⟩
    rw [← sum_div,← Nat.cast_sum,hsum,div_self (by positivity)]
  · intro hv
    constructor
    · rintro ⟨p,hp,_,hp'⟩
      exact lsrConeScale ⟨p,hp,hp'⟩ ht.le
    · intro hc
      have h := lsrConeScale hc (inv_nonneg.mpr ht.le)
      rw [lsrScaleMul,inv_mul_cancel₀ ht.ne',show lsrScale 1 v = v by funext i; simp [lsrScale]] at h
      exact lsrSimple ha (Subset.refl A) h hv
lemma lsrConstant {X : lsrX n m} {B A : lsrA m} {g : lsrV m} {v : lsrV n} {a : ℝ}
    (hb : lsrFace X B g) (sub : A ⊆ B) (hv : lsrAffine X A v)
    (ht : ∀ j ∈ B, lsrDot (X j) v = a) :
    a = lsrGauge B g ^ 2 ∧ v = lsrNear X B g := by
  have h (J : lsrA m) (sj : J ⊆ B) {w : lsrV n} (hw : lsrAffine X J w) : lsrDot w v = a := by
    obtain ⟨p,hp,rfl⟩ := hw
    rw [lsrDotMix]
    calc
      _ = ∑ j ∈ J,p j*a := sum_congr rfl fun j hj => by rw [ht j (sj hj)]
      _ = a := by rw [← sum_mul,hp,one_mul]
  have he := h B (Subset.refl B) (lsrNearAffine hb)
  rw [lsrDotComm,lsrAffDot hb sub hv] at he
  refine ⟨he.symm,(lsrNearMin hb sub hv).2 ?_⟩
  rw [lsrNearLoss hb,he]
  exact (h A sub hv).symm
def claim_81 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (B : lsrA m) (q : lsrV m)
    (v : lsrV n), lsrDesign X → lsrFace X B q → lsrSimplex X B v →
  (∀ r t j, lsrDot (X j) (r-lsrScale t v) = lsrDot (X j) r-t*lsrDot (X j) v) ∧
  ((∃ a : ℝ, 0 < a ∧ ∀ j ∈ B, lsrDot (X j) v = a) ↔ v = lsrNear X B q) ∧
  lsrNear X B q = lsrMix X B (lsrScale (lsrGauge B q ^ 2) q) ∧
  ∀ j ∈ B, lsrDot (X j) (lsrNear X B q) = lsrGauge B q ^ 2
theorem prove_claim_81 : claim_81 := by
  intro n m X B q v _ hb hv
  obtain ⟨p,_,hs,hv⟩ := hv
  refine ⟨fun r t j => by rw [lsrDotSub,lsrDotScaleR],?_,lsrNearRep X B q,fun _ => lsrONear hb⟩
  constructor
  · rintro ⟨a,_,ht⟩
    exact (lsrConstant hb (Subset.refl B) ⟨p,hs,hv⟩ ht).2
  · rintro rfl
    exact ⟨_,pow_pos (lsrGaugePos hb) 2,fun _ => lsrONear hb⟩
def claim_82 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (A B : lsrA m) (q : lsrV m)
    (r : lsrV n) (C : ℝ), lsrDesign X → B ⊆ A → lsrFace X B q →
    (∀ j ∈ A, lsrDot (X j) r = C) →
    (lsrThird X A B q ↔ ∀ t : ℝ, 0 < t → ∀ j ∈ A, j ∉ B → ∀ i ∈ B,
      lsrDot (X j) (r-lsrScale t (lsrNear X B q)) ≤ lsrDot (X i) (r-lsrScale t (lsrNear X B q)))
theorem prove_claim_82 : claim_82 := by
  intro n m X A B q r C _ sub hb he
  constructor
  · intro h t ht j hj hj' i hi
    rw [lsrDotSub,lsrDotSub,he j hj,he i (sub hi),lsrDotScaleR,lsrDotScaleR,lsrONear hb hi]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (h j hj hj') ht.le) C
  · intro h j hj hj'
    obtain ⟨i,hi⟩ := hb.ne
    have he' := h 1 one_pos j hj hj' i hi
    rw [lsrDotSub,lsrDotSub,he j hj,he i (sub hi),lsrDotScaleR,lsrDotScaleR,lsrONear hb hi] at he'
    linarith
noncomputable def lsrFlat (X : lsrX n m) (A B : lsrA m) (q : lsrV m) : lsrA m :=
  (A \ B).filter fun j => lsrDot (X j) (lsrNear X B q) = lsrGauge B q ^ 2
def claim_83 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (A B : lsrA m) (q g : lsrV m),
  lsrDesign X → B ⊆ A → lsrFace X B q → lsrThird X A B q →
  let D := B ∪ lsrFlat X A B q
  lsrFace X D g → lsrNear X D g = lsrNear X B q ∧
  ∀ j ∈ A, j ∉ D → lsrGauge D g ^ 2 < lsrDot (X j) (lsrNear X D g)
theorem prove_claim_83 : claim_83 := by
  intro n m X A B q g _ _ hb h D hd
  have he : ∀ j ∈ D, lsrDot (X j) (lsrNear X B q) = lsrGauge B q ^ 2 := by
    intro j hj
    rcases mem_union.mp hj with hi|hi
    · exact lsrONear hb hi
    · exact (mem_filter.mp hi).2
  obtain ⟨heq,hev⟩ := lsrConstant hd (subset_union_left : B ⊆ D) (lsrNearAffine hb) he
  refine ⟨hev.symm,?_⟩
  intro j hj hj'
  have hout : j ∉ B := fun h => hj' (mem_union_left _ h)
  rw [← heq,← hev]
  exact lt_of_le_of_ne (h j hj hout) fun e =>
    hj' (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hj,hout⟩,e.symm⟩))

def lsrResidue (X : lsrX n m) (r : lsrV n) (A : lsrA m) (C : ℝ) :=
  0 < C ∧ (∀ j ∈ A, lsrDot (X j) r = C) ∧ ∀ j, j ∉ A → |lsrDot (X j) r| < C
noncomputable def lsrRate (r u : lsrV n) := deriv (fun t => lsrLoss (r-lsrScale t u)) 0
lemma lsrRateEq (r u : lsrV n) : lsrRate r u = -2*lsrDot u r := by
  have h := hasDerivAt_id' (0:ℝ)
  have h' := ((h.const_mul (-2*lsrDot u r)).add
    ((h.mul h).const_mul (lsrLoss u))).add_const (lsrLoss r)
  have he : (fun t => lsrLoss (r-lsrScale t u)) =
      (fun t => -2*lsrDot u r*t+lsrLoss u*(t*t)+lsrLoss r) := by
    funext t
    linarith [lsrDiff r u t]
  unfold lsrRate
  rw [he]
  simpa [Pi.add_apply,Pi.mul_apply] using h'.deriv
lemma lsrDoto {X : lsrX n m} {r u : lsrV n} {A : lsrA m} {C : ℝ} {g : lsrV m}
    (ha : lsrFace X A g) (hr : ∀ j ∈ A, lsrDot (X j) r = C) (hu : lsrSpans X A u) :
    lsrDot u r = C*(lsrDot (lsrDir X A g) u / lsrGauge A g) := by
  have hp := (lsrGaugePos ha).ne'
  have h : lsrDot u (r-lsrScale (C/lsrGauge A g) (lsrDir X A g)) = 0 := by
    apply lsrOrthDot hu
    intro j hj
    rw [lsrDotSub,hr _ hj,lsrDotScaleR,lsrEqual ha hj,div_mul_cancel₀ _ hp,sub_self]
  rw [lsrDotSub,lsrDotScaleR,lsrDotComm u (lsrDir X A g)] at h
  rw [sub_eq_zero.mp h]
  ring
lemma lsrRateDir {X : lsrX n m} {r : lsrV n} {A : lsrA m} {C : ℝ} {g : lsrV m}
    (ha : lsrFace X A g) (hr : ∀ j ∈ A, lsrDot (X j) r = C) :
    lsrRate r (lsrDir X A g) = -2*C/lsrGauge A g := by
  rw [lsrRateEq,lsrDoto ha hr (show lsrSpans X A (lsrDir X A g) from ⟨_,rfl⟩),
    show lsrDot (lsrDir X A g) (lsrDir X A g) = 1 from lsrUnit ha]
  ring
def claim_88 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (r : lsrV n) (A : lsrA m)
    (C : ℝ) (g : lsrV m), lsrDesign X → lsrResidue X r A C → lsrFace X A g →
    ∀ u, lsrSpans X A u → lsrLoss u = 1 →
      -lsrRate r u = 2*C*(lsrDot (lsrDir X A g) u/lsrGauge A g) ∧
      -lsrRate r u ≤ -lsrRate r (lsrDir X A g)
theorem prove_claim_88 : claim_88 := by
  intro n m X r A C g _ hr ha u hu he
  have h : lsrDot (lsrDir X A g) u ≤ 1 := by
    have hz := lsrZero (lsrDir X A g-u)
    rw [lsrLossEq,lsrUnit ha,he] at hz
    linarith
  have h' := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h (lsrGaugePos ha).le) (show 0 ≤ 2*C by linarith [hr.1])
  rw [lsrRateDir ha hr.2.1,lsrRateEq,lsrDoto ha hr.2.1 hu]
  constructor
  · ring
  · linear_combination h'
def claim_89 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (r : lsrV n) (A B : lsrA m)
    (C : ℝ) (g q p : lsrV m), lsrDesign X → lsrResidue X r A C → lsrFace X A g →
    lsrFace X B q → lsrHat X A B g p →
    lsrRate r (lsrDir X B q)/lsrRate r (lsrDir X A g) = lsrGauge A g/lsrGauge B q
theorem prove_claim_89 : claim_89 := by
  intro n m X r A B C g q p hx hr ha hb hh
  have sub := (lsrHatProj hx ha hb hh).1
  rw [lsrRateDir ha hr.2.1,lsrRateDir hb (fun j hj => hr.2.1 j (sub hj))]
  have hp := (lsrGaugePos ha).ne'
  have hq := (lsrGaugePos hb).ne'
  have hc := hr.1.ne'
  field_simp
def lsrMaxRay (X : lsrX n m) (r u : lsrV n) (f : ℝ → ℝ) :=
  ∀ t : ℝ, 0 ≤ t → lsrSup (lsrCorr X (r-lsrScale t u)) (f t)
def lsrAbsMin (X : lsrX n m) (A : lsrA m) (u : lsrV n) (s : ℝ) :=
  (∀ j ∈ A, s ≤ |lsrDot (X j) u|) ∧ ∃ j ∈ A, s = |lsrDot (X j) u|
def lsrUnrestrictedDerivative : Prop := ∀ (n m : ℕ) (X : lsrX n m) (r : lsrV n) (A : lsrA m)
    (C : ℝ) (u : lsrV n) (f : ℝ → ℝ), lsrDesign X → lsrResidue X r A C →
    lsrSpans X A u → lsrLoss u = 1 → lsrMaxRay X r u f →
    ∃ s, lsrAbsMin X A u s ∧ HasDerivWithinAt f (-s) (Set.Ici 0) 0
theorem lsrUnrestrictedDerivative_refutation : ¬lsrUnrestrictedDerivative := by
  intro h
  let u := lsrScale (-1) lsrCol
  have hr : lsrResidue lsrOne lsrCol univ 1 :=
    ⟨one_pos,fun _ _ => lsrSingleUnit,fun j hj => False.elim (hj (mem_univ _))⟩
  have hs : lsrSpans lsrOne univ u := by
    refine ⟨fun _ => -1,?_⟩
    funext i
    simp [u,lsrScale,lsrMix,lsrOne]
  have hu : lsrLoss u = 1 := by
    rw [show u = lsrScale (-1) lsrCol from rfl,lsrScaleLoss,
      show lsrLoss lsrCol = 1 from lsrSingleUnit]
    norm_num
  have hd (j : Fin 1) : lsrDot (lsrOne j) u = -1 := by
    change lsrDot lsrCol (lsrScale (-1) lsrCol) = -1
    rw [lsrDotScaleR,lsrSingleUnit,mul_one]
  have hm : lsrMaxRay lsrOne lsrCol u (fun t => 1+t) := by
    intro t ht
    have eq (j : Fin 1) : |lsrCorr lsrOne (lsrCol-lsrScale t u) j| = 1+t := by
      unfold lsrCorr
      rw [lsrDotSub,lsrDotScaleR,hd,show lsrDot (lsrOne j) lsrCol = 1 from lsrSingleUnit,
        mul_neg_one,sub_neg_eq_add,abs_of_nonneg (by linarith)]
    exact ⟨fun j => (eq j).le,0,eq 0⟩
  obtain ⟨s,⟨_,j,_,he⟩,hd'⟩ := h 4 1 lsrOne lsrCol univ 1 u _ lsrSingle hr hs hu hm
  rw [hd,abs_neg,abs_one] at he
  have hz : HasDerivWithinAt (fun t : ℝ => 1+t) 1 (Set.Ici 0) 0 :=
    ((hasDerivAt_id' (0:ℝ)).const_add 1).hasDerivWithinAt
  have hh := (uniqueDiffOn_Ici (0:ℝ) _ Set.self_mem_Ici).eq_deriv _ hd' hz
  linarith
def lsrPositiveForward (X : lsrX n m) (A : lsrA m) (u : lsrV n) :=
  ∀ j ∈ A, 0 ≤ lsrDot (X j) u

def claim_90 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (r : lsrV n) (A : lsrA m)
    (C : ℝ) (u : lsrV n) (f : ℝ → ℝ), lsrDesign X → lsrResidue X r A C →
    lsrSpans X A u → lsrLoss u = 1 → lsrPositiveForward X A u → lsrMaxRay X r u f →
    ∃ s, lsrAbsMin X A u s ∧ HasDerivWithinAt f (-s) (Set.Ici 0) 0

theorem prove_claim_90 : claim_90 := by
  intro n m X r A C u f _ hr hs hu hpos hray
  classical
  have hA : A.Nonempty := by
    by_contra h
    have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    obtain ⟨p, hp⟩ := hs
    rw [he] at hp
    have hzero : u = 0 := by rw [hp]; funext i; simp [lsrMix]
    rw [hzero] at hu
    simpa [lsrLoss, lsrDot] using hu
  obtain ⟨j₀, hj₀, hjmin⟩ := A.exists_min_image (fun j => lsrDot (X j) u) hA
  let s := lsrDot (X j₀) u
  refine ⟨s, ⟨fun j hj => ?_, j₀, hj₀, ?_⟩, ?_⟩
  · rw [abs_of_nonneg (hpos j hj)]
    exact hjmin j hj
  · rw [abs_of_nonneg (hpos j₀ hj₀)]
  let d (j : Fin m) := lsrDot (X j) u
  let v (j : Fin m) := lsrDot (X j) r
  have hcorr (t : ℝ) (j : Fin m) : lsrCorr X (r - lsrScale t u) j = v j - t * d j := by
    unfold lsrCorr v d
    rw [lsrDotSub, lsrDotScaleR]
  have hac : ∀ᶠ t : ℝ in 𝓝 0, ∀ j ∈ A, 0 ≤ C - t * d j := by
    apply (Filter.eventually_all_finset A).2
    intro j hj
    have hct : ContinuousAt (fun t : ℝ => C - t * d j) 0 := by fun_prop
    exact (hct.eventually_const_lt (by simpa using hr.1 : 0 < C - (0 : ℝ) * d j)).mono
      (fun _ h => h.le)
  have hi : ∀ᶠ t : ℝ in 𝓝 0, ∀ j : Fin m, j ∉ A → |v j - t * d j| < C - t * s := by
    apply Filter.eventually_all.2
    intro j
    by_cases hj : j ∉ A
    · have ha : ContinuousAt (fun t : ℝ => |v j - t * d j|) 0 := by fun_prop
      have hb : ContinuousAt (fun t : ℝ => C - t * s) 0 := by fun_prop
      have hc : |v j - (0 : ℝ) * d j| < C - (0 : ℝ) * s := by simpa [v] using hr.2.2 j hj
      exact (ha.eventually_lt hb hc).mono (fun _ h _ => h)
    · exact Filter.Eventually.of_forall (fun _ hn => False.elim (hj hn))
  have he : f =ᶠ[𝓝[Set.Ici (0 : ℝ)] 0] (fun t => C - t * s) := by
    filter_upwards [nhdsWithin_le_nhds hac, nhdsWithin_le_nhds hi, self_mem_nhdsWithin] with t ht hi' ht0
    have hmax : lsrSup (lsrCorr X (r - lsrScale t u)) (C - t * s) := by
      refine ⟨?_, j₀, ?_⟩
      · intro j
        rw [hcorr]
        by_cases hj : j ∈ A
        · rw [show v j = C from hr.2.1 j hj, abs_of_nonneg (ht j hj)]
          exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hjmin j hj) ht0) _
        · exact (hi' j hj).le
      · rw [hcorr, show v j₀ = C from hr.2.1 j₀ hj₀, abs_of_nonneg (ht j₀ hj₀)]
    obtain ⟨j,hj⟩ := (hray t ht0).2
    obtain ⟨k,hk⟩ := hmax.2
    exact le_antisymm (hj ▸ hmax.1 j) (hk ▸ (hray t ht0).1 k)
  have hd : HasDerivAt (fun t : ℝ => C - t * s) (-s) 0 := by
    have hlinear : HasDerivAt (fun t : ℝ => t * s) s 0 := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const s
    exact hlinear.const_sub C
  exact hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem he Set.self_mem_Ici

noncomputable def lsrForward (f : ℝ → ℝ) := derivWithin f (Set.Ici 0) 0
def lsrUnrestrictedComparison : Prop := ∀ (n m : ℕ) (X : lsrX n m) (r : lsrV n) (A B : lsrA m)
    (C : ℝ) (g q p : lsrV m), lsrDesign X → lsrResidue X r A C → lsrFace X A g →
    lsrFace X B q → lsrHat X A B g p →
  lsrAbsMin X A (lsrDir X B q) (lsrGauge B q) ∧
  (∀ u s, lsrSpans X A u → lsrLoss u = 1 → lsrAbsMin X A u s → s ≤ lsrGauge B q) ∧
  ∀ a b, lsrMaxRay X r (lsrDir X A g) a → lsrMaxRay X r (lsrDir X B q) b →
    -lsrForward b = lsrGauge B q ∧
    (∀ u f, lsrSpans X A u → lsrLoss u = 1 → lsrMaxRay X r u f → -lsrForward f ≤ -lsrForward b) ∧
    lsrForward a/lsrForward b = lsrGauge A g/lsrGauge B q

def claim_91 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (r : lsrV n) (A B : lsrA m)
    (C : ℝ) (g q p : lsrV m), lsrDesign X → lsrResidue X r A C → lsrFace X A g →
    lsrFace X B q → lsrHat X A B g p →
  lsrAbsMin X A (lsrDir X B q) (lsrGauge B q) ∧
  (∀ u s, lsrSpans X A u → lsrLoss u = 1 → lsrPositiveForward X A u →
    lsrAbsMin X A u s → s ≤ lsrGauge B q) ∧
  ∀ a b, lsrMaxRay X r (lsrDir X A g) a → lsrMaxRay X r (lsrDir X B q) b →
    -lsrForward b = lsrGauge B q ∧
    (∀ u f, lsrSpans X A u → lsrLoss u = 1 → lsrPositiveForward X A u →
      lsrMaxRay X r u f → -lsrForward f ≤ -lsrForward b) ∧
    lsrForward a/lsrForward b = lsrGauge A g/lsrGauge B q


def lsrPlusLasso (X : lsrX n m) (y : lsrV n) (t : ℝ) (b : lsrV m) :=
  (∀ j, 0 ≤ b j) ∧ lsrL b ≤ t ∧
  ∀ p, (∀ j, 0 ≤ p j) → lsrL p ≤ t → lsrLoss (y-lsrFit X b) ≤ lsrLoss (y-lsrFit X p)
def lsrPlusA (c : lsrV m) (A : lsrA m) :=
  ∀ j, j ∈ A ↔ ∀ i, c i ≤ c j
def lsrPlusHit (X : lsrX n m) (A : lsrA m) (g c : lsrV m) (C z : ℝ) :=
  0 < z ∧ ∃ j, j ∉ A ∧
    let d := lsrGauge A g - lsrDot (X j) (lsrDir X A g)
    d ≠ 0 ∧ z = (C-c j)/d
noncomputable def lsrPlusD (P : lsrTrack n m) (k : ℕ) := lsrD (fun _ => 1) (P.A k) (P.g k)
def lsrPlusRun (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) :=
  P.b 0 = 0 ∧ lsrPlusA (lsrCC X y P 0) (P.A 0) ∧ (∀ j, lsrCC X y P P.L j ≤ 0) ∧
  ∀ k, k < P.L →
    let c := lsrCC X y P k
    let A := P.A k
    let d := lsrPlusD P k
    let g := P.g k
    let t := P.t k
    let C := P.C k
    let hit := lsrPlusHit X A g c C
    0 < C ∧ (∀ j, c j ≤ C) ∧ (∀ j ∈ A, c j = C) ∧ lsrFace X A g ∧
    0 < t ∧ P.b (k+1) = lsrRay (P.b k) t d ∧
    ∃ γ, ((hit γ ∧ ∀ z, hit z → γ ≤ z) ∨ ((∀ z, ¬hit z) ∧ γ = C/lsrGauge A g)) ∧
      ((t = γ ∧ (∀ j z, lsrCross (P.b k) d j z → γ ≤ z) ∧ lsrPlusA (lsrCC X y P (k+1)) (P.A (k+1))) ∨
        (t < γ ∧ ∃ j, lsrFirst (P.b k) d j t ∧ P.A (k+1) = A.erase j))
def lsrPlusAlong (P : lsrTrack n m) (b : lsrV m) :=
  b = P.b P.L ∨ ∃ k, k < P.L ∧ ∃ t ∈ Set.Icc (0:ℝ) (P.t k), b = lsrRay (P.b k) t (lsrPlusD P k)

lemma lsrNegativeObstruction {X : lsrX n m} {y : lsrV n} {t : ℝ} {b p : lsrV m}
    (hb : lsrPlusLasso X y t b) (hp : lsrOLS X y p) {j : Fin m} (hj : p j < 0) :
    -p j ≤ |b j - p j| := by
  exact le_trans (by linarith [hb.1 j] : -p j ≤ b j-p j) (le_abs_self _)
def lsrPlusMicro (X : lsrX n m) (y : lsrV n) (ε : ℝ) (N : ℕ) (I : ℕ → Fin m)
    (b : ℕ → lsrV m) :=
  b 0 = 0 ∧ ∀ k, k < N →
    let c := lsrCorr X (y-lsrFit X (b k))
    (∀ i, c i ≤ c (I k)) ∧ 0 < c (I k) ∧
    ∀ j, b (k+1) j = b k j + if I k = j then ε else 0
def claim_51 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (y : lsrV n) (ε : ℝ) (N : ℕ)
    (I : ℕ → Fin m) (b : ℕ → lsrV m), lsrDesign X → lsrCen y → 0 < ε →
    lsrPlusMicro X y ε N I b → ∀ i k, i ≤ k → k ≤ N → ∀ j, b i j ≤ b k j
theorem prove_claim_51 : claim_51 := by
  intro n m X y ε N I b _ _ he h i k hi
  induction k,hi using Nat.le_induction with
  | base => exact fun _ _ => le_rfl
  | succ k hik ih =>
    intro hN j
    have hk := Nat.lt_of_succ_le hN
    rw [(h.2 k hk).2.2 j]
    exact (ih hk.le j).trans (le_add_of_nonneg_right (by split <;> linarith))
def lsrBackEvent (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) (k : ℕ) (z : ℝ) :=
  let a := P.b (k+1)
  let A := P.A k
  let d := -lsrDrift X y P k
  let c := lsrCorr X (y-lsrFit X (lsrRay a z d))
  0 < z ∧ ((∃ j ∈ A, lsrCross a d j z) ∨
    ∃ i ∈ A, ∃ j, j ∉ A ∧ |c j| = |c i|)
def claim_55 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m),
  lsrDesign X → lsrCen y → lsrRun lsrMode.lasso X y P → lsrOneAtTime P →
  (∀ j, P.b P.L j ≠ 0) →
  let k := P.L-1
  let a := P.b P.L
  let d := lsrD (lsrSigns a) univ (P.g k)
  0 < P.L ∧ P.A k = univ ∧ lsrSigns a = lsrSigns (lsrCC X y P k) ∧
  (∃ j, lsrFirst a (-d) j (P.t k) ∧ P.b k j = 0 ∧
    (0 < k → P.A (k-1) = univ.erase j)) ∧
  ∀ l, l < P.L →
    P.b l = lsrRay (P.b (l+1)) (P.t l) (-lsrDrift X y P l) ∧
    IsLeast {z | lsrBackEvent X y P l z} (P.t l) ∧
    ∀ j ∈ P.A l, P.b (l+1) j ≠ 0 →
      lsrSign (P.b (l+1) j) = lsrSign (lsrCC X y P l j)

noncomputable def lsrRisk (X : lsrX n m) (y : lsrV n) (b : lsrV m) := lsrLoss (y-lsrFit X b)

def lsrSpline (X : lsrX n m) (y : lsrV n) (b : ℝ → lsrV m) (T : ℝ) :=
  let f := fun t => lsrRisk X y (b t)
  ConvexOn ℝ (Set.Icc 0 T) f ∧ AntitoneOn f (Set.Icc 0 T) ∧
  (∃ N : ℕ, ∃ t : ℕ → ℝ, t 0 = 0 ∧ t N = T ∧
    ∀ k, k < N → (∃ A, lsrLassoArc X y (t k) (t (k+1)) b A) ∧
    ∃ a d e : ℝ, ∀ x ∈ Set.Icc (t k) (t (k+1)), f x = a*x^2+d*x+e) ∧
  (∀ x ∈ Set.Icc (0:ℝ) T, ∀ C, lsrSup (lsrCorr X (y-lsrFit X (b x))) C →
    HasDerivWithinAt f (-2*C) (Set.Icc 0 T) x) ∧
  ∀ a d A, lsrLassoArc X y a d b A → ∀ x ∈ Set.Ioo a d,
    ∀ g, lsrFace (lsrFlip X (lsrSigns (lsrCorr X (y-lsrFit X (b x))))) A g →
      HasDerivAt (deriv f) (2*lsrGauge A g ^ 2) x

def claim_73 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (y : lsrV n) (b : ℝ → lsrV m)
    (p : lsrV m), lsrDesign X → lsrCen y → lsrOLS X y p →
  (∀ t : ℝ, 0 ≤ t → lsrLasso X y t (b t)) → lsrSpline X y b (lsrL p)

-- Each k is the step number, from 1 through m. The count uses elementary
-- scalar arithmetic in dense inner products, triangular solves and updates.
def lsrDenseStep (n m k : ℕ) :=
  2*n*(m-k) + 2*n*k + 2*n*(m-k) + 2*n*k + 2*n + 3*(k*k+k) + 6*m
def lsrDenseCost (n m : ℕ) := ∑ j ∈ range m, lsrDenseStep n m (j+1)
def lsrDenseScheduleBound : Prop := ∃ K N : ℕ, 0 < K ∧ ∀ m n : ℕ, N ≤ m → m < n →
  lsrDenseCost n m ≤ K*(m^3+n*m^2)
theorem lsrDenseScheduleBound_proof : lsrDenseScheduleBound := by
  refine ⟨24,1,by decide,?_⟩
  intro m n hm _
  have h : m ≤ m*m := by simpa using Nat.mul_le_mul_left m hm
  calc
    lsrDenseCost n m ≤ ∑ _ ∈ range m, (10*n*m + 12*(m*m)) := by
      refine sum_le_sum fun j hj => ?_
      have he : j+1 ≤ m := mem_range.mp hj
      have hp := Nat.mul_le_mul he he
      have ht := Nat.mul_le_mul_left (2*n) (Nat.sub_le m (j+1))
      have hn := Nat.mul_le_mul_left (2*n) he
      have he' := Nat.mul_le_mul_left (2*n) hm
      unfold lsrDenseStep
      linarith
    _ ≤ _ := by
      simp only [sum_const,card_range,smul_eq_mul]
      nlinarith [Nat.zero_le (n*m^2),Nat.zero_le (m^3)]
/-- Scalar arithmetic for an ordinary LARS iteration with k active columns.
Each dense dot product has at most 2n operations. The step scans the
nonactive residual correlations and nonactive direction correlations, forms
the new Gram column and the direction vector using active columns, compares
the two joining ratios for each nonactive column, and updates the residual.
The triangular loops update one Cholesky column and solve the two triangular
systems for the signed Gram direction. Square roots and comparisons have
unit cost in the arithmetic model. -/
def lsrCholIteration (n m k : ℕ) : ℕ :=
  2*n*(m-k) + 2*n*(m-k) + 2*n*k + 2*n*k +
    (∑ j ∈ range k, (6*j+8)) + 2 + 6*m + 2*n

/-- The order at an iteration is the order of the active set in the run. -/
def lsrOrdinaryBudget {n m : ℕ} (P : lsrTrack n m) : ℕ :=
  2*n*m + ∑ k ∈ range P.L, lsrCholIteration n m (P.A k).card

def claim_92 : Prop :=
  ∃ K N : ℕ, 0 < K ∧ ∀ m n : ℕ, N ≤ m → m < n →
    ∀ (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m),
    lsrDesign X → lsrCen y → rqRun lsrMode.ordinary X y P → P.L ≤ m →
    lsrOrdinaryBudget P ≤ K*(m^3+n*m^2)

theorem prove_claim_92 : claim_92 := by
  refine ⟨32,1,by decide,?_⟩
  intro m n hm _ X y P _ _ _ hL
  have hsq : m ≤ m*m := by simpa using Nat.mul_le_mul_left m hm
  have hb (k : ℕ) (hk : k ≤ m) : lsrCholIteration n m k ≤ 10*n*m + 22*(m*m) := by
    have htri : (∑ j ∈ range k, (6*j+8)) ≤ 14*(m*m) := by
      calc
        _ ≤ ∑ _ ∈ range k, 14*m := by
          apply sum_le_sum
          intro j hj
          have hjm := (mem_range.mp hj).le.trans hk
          omega
        _ = k*(14*m) := by simp
        _ ≤ m*(14*m) := Nat.mul_le_mul_right _ hk
        _ = 14*(m*m) := by ring
    have ha := Nat.mul_le_mul_left (2*n) (Nat.sub_le m k)
    have hc := Nat.mul_le_mul_left (2*n) hk
    have he : 2*n ≤ 2*n*m := by simpa only [mul_one] using Nat.mul_le_mul_left (2*n) hm
    have hconstant : 2 ≤ 2*(m*m) := by omega
    have hlinear := Nat.mul_le_mul_left 6 hsq
    unfold lsrCholIteration
    calc
      _ ≤ 2*n*m + 2*n*m + 2*n*m + 2*n*m + 14*(m*m) + 2*(m*m) + 6*(m*m) + 2*n*m := by
        exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha ha) hc) hc) htri) hconstant) hlinear) he
      _ = _ := by ring
  calc
    lsrOrdinaryBudget P ≤ 2*n*m + ∑ _ ∈ range P.L, (10*n*m + 22*(m*m)) := by
      unfold lsrOrdinaryBudget
      apply Nat.add_le_add_left
      exact sum_le_sum (fun k _ => hb _ (by simpa using Finset.card_le_univ (P.A k)))
    _ = 2*n*m + P.L*(10*n*m+22*(m*m)) := by simp
    _ ≤ 2*n*m + m*(10*n*m+22*(m*m)) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hL) _
    _ ≤ _ := by
      have hnm := Nat.mul_le_mul_left n hsq
      nlinarith

def lsrDeleteCost (k i : ℕ) := ∑ j ∈ range (k-i), (10+6*(k-j))

def lsrWide (X : lsrX n m) := ∀ j, lsrCen (X j) ∧ lsrLoss (X j) = 1
def lsrRankCentered (X : lsrX n m) :=
  ∀ y, lsrCen y → ∃ b, lsrFit X b = y

def lsrMultiple (P : lsrV n → lsrTrack n m) (k : ℕ) (y : lsrV n) :=
  2 ≤ (lsrEntry P (k+1) y \ lsrEntry P k y).card

def lsrWeak (g : lsrV n → ℝ) :=
  LocallyIntegrable g volume ∧
  ∀ i : Fin n, ∃ h : lsrV n → ℝ, LocallyIntegrable h volume ∧
    ∀ φ : lsrV n → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ →
    (∫ x, g x*lsrDiag φ i x ∂volume) = -(∫ x, h x*φ x ∂volume)
def lsrPointwise100 : Prop := ∀ (n : ℕ) (g : lsrV n → ℝ), 0 < n → (lsrAcl g ↔ lsrWeak g)
def claim_100 : Prop :=
  ∀ (n : ℕ) (g : lsrV n → ℝ), 0 < n → (lsrAcl g ↔ lsrWeak g)
noncomputable def lsrTwoX : lsrX 6 2 := fun j i =>
  if i.val < 2 then (if j.val = 0 then 1/2 else -1/2)
  else if i.val < 4 then (if j.val = 0 then -1/2 else 0) else
    (if j.val = 0 then 0 else 1/2)
noncomputable def lsrDoubleCol : lsrV 2 := fun _ => 2
noncomputable def lsrTwoY := lsrFit lsrTwoX lsrDoubleCol
lemma lsrTwoCen : lsrCen lsrTwoY := by
  norm_num [lsrTwoY,lsrFit,lsrMix,lsrDoubleCol,lsrCen,lsrTwoX,Fin.sum_univ_succ]
lemma lsrTwoFull : lsrDesign lsrTwoX := by
  refine ⟨by decide,?_,?_⟩
  · intro j
    fin_cases j <;> norm_num [lsrCen,lsrLoss,lsrDot,lsrTwoX,Fin.sum_univ_succ]
  · intro A p q he j hj
    let i : Fin 6 := if j.val = 0 then 2 else 4
    have h (v : lsrV 2) : lsrMix lsrTwoX A v i = v j * lsrTwoX j i := by
      unfold lsrMix
      rw [sum_eq_single_of_mem j hj]
      intro k _ h
      fin_cases j <;> fin_cases k <;> norm_num [lsrTwoX,i] at *
    have hz : lsrTwoX j i ≠ 0 := by fin_cases j <;> norm_num [lsrTwoX,i]
    apply mul_right_cancel₀ hz
    exact (h p).symm.trans ((congrFun he i).trans (h q))
lemma lsrTwoGram (j : Fin 2) : lsrDot (lsrTwoX j) lsrTwoY = 1 := by
  fin_cases j <;> norm_num [lsrTwoY,lsrFit,lsrMix,lsrDoubleCol,lsrDot,lsrTwoX,Fin.sum_univ_succ]
lemma lsrTwoFace : lsrFace lsrTwoX univ lsrDoubleCol :=
  ⟨univ_nonempty,fun j _ => lsrTwoGram j⟩
lemma lsrTwoGauge : lsrGauge univ lsrDoubleCol = 1/2 := by
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num [lsrGauge,lsrDoubleCol,Fin.sum_univ_succ,hs]
theorem lsrUnrestrictedComparison_refutation : ¬ lsrUnrestrictedComparison := by
  intro h
  let a := (univ : lsrA 2)
  let x := lsrTwoX
  let p : lsrV 2 := fun _ => 1
  have hr : lsrResidue x lsrTwoY a 1 :=
    ⟨one_pos,fun j _ => lsrTwoGram j,fun j hj => False.elim (hj (mem_univ _))⟩
  have hp : lsrHat x a a lsrDoubleCol p := by
    refine ⟨fun _ _ => one_pos.le,by simp [a,p],⟨p,fun _ _ => one_pos.le,rfl⟩,?_⟩
    intro z _
    have he : lsrW a lsrDoubleCol = p := by
      funext j
      unfold lsrW lsrScale
      rw [show lsrGauge a lsrDoubleCol = 1/2 from lsrTwoGauge]
      norm_num [p,lsrDoubleCol]
    unfold lsrDir
    rw [he,sub_self,show lsrLoss (0 : lsrV 6) = 0 by simp [lsrLoss,lsrDot]]
    exact lsrZero _
  let d : lsrV 2 := fun j => if j.val = 0 then 5/7 else -3/7
  let u := lsrFit x d
  have hu : lsrLoss u = 1 := by
    norm_num [lsrLoss,lsrDot,u,lsrFit,lsrMix,x,lsrTwoX,d,Fin.sum_univ_succ]
  have hm : lsrAbsMin x a u (11/14) := by
    constructor
    · intro j _
      fin_cases j <;> norm_num [lsrDot,u,lsrFit,lsrMix,x,lsrTwoX,d,Fin.sum_univ_succ]
    · exact ⟨1,mem_univ _,by norm_num [lsrDot,u,lsrFit,lsrMix,x,lsrTwoX,d,Fin.sum_univ_succ]⟩
  have he := (h 6 2 x lsrTwoY a a 1 _ _ p lsrTwoFull hr lsrTwoFace lsrTwoFace hp).2.1 u _
    ⟨d,rfl⟩ hu hm
  rw [show lsrGauge a lsrDoubleCol = 1/2 from lsrTwoGauge] at he
  norm_num at he
noncomputable def lsrOneJump (b g : lsrV m) (t : ℝ) : lsrTrack n m :=
  ⟨1,fun k => if k = 0 then 0 else b,fun _ => univ,fun _ => univ,fun _ => 1,
    fun _ => g,fun _ => t⟩
lemma lsrZeroFit (X : lsrX n m) : lsrFit X 0 = 0 := by
  funext i
  simp [lsrFit,lsrMix]
lemma lsrJump {X : lsrX n m} {y : lsrV n} {b g : lsrV m} {t : ℝ}
    (hx : lsrDesign X) (hy : lsrFit X b = y) (ht : 0 < t)
    (ha : lsrAt X y 0 univ 1 g) (he : t = 1/lsrGauge univ g)
    (hd : b = lsrRay 0 t (lsrD (lsrSigns (lsrCorr X y)) univ g)) :
    lsrRun lsrMode.ordinary X y (lsrOneJump b g t) := by
  let P : lsrTrack n m := lsrOneJump b g t
  let c := lsrCC X y P 0
  have hz : P.b 0 = 0 := rfl
  have hb : P.b 1 = b := rfl
  have hc : c = lsrCorr X y := by unfold c lsrCC;rw [hz,lsrZeroFit,sub_zero]
  have h' : lsrAt X y (P.b 0) univ 1 g := ha
  obtain ⟨⟨hp,hs,ha'⟩,hf⟩ := h'
  have ho (j : Fin m) : lsrCC X y P 1 j = 0 := by
    rw [lsrCC,hb,hy,sub_self]
    simp [lsrCorr,lsrDot]
  refine ⟨⟨rfl,⟨1,hs,ha'⟩,?_⟩,ho⟩
  intro k hk
  change k < 1 at hk
  obtain rfl : k = 0 := by omega
  refine ⟨⟨hp,hs,ha'.le,hf,by simp [lsrOneJump]⟩,ht,?_,t,?_,Or.inl ⟨rfl,by simp,?_⟩⟩
  · change b = lsrRay 0 t (lsrD (lsrSigns c) univ g)
    rw [hc]
    exact hd
  · exact Or.inr ⟨fun i _ h => h.1 (mem_univ _),he⟩
  · obtain ⟨j,_⟩ := hf.ne
    refine ⟨0,⟨fun i => by rw [ho,abs_zero],j,by rw [ho,abs_zero]⟩,?_⟩
    change univ = lsrActive (lsrCC X y P 1) 0
    ext i
    simp [lsrActive,ho]

noncomputable def lsrNegCol := lsrScale (-1) lsrCol
noncomputable def lsrNegB : lsrV 1 := fun _ => -1
noncomputable def lsrGOne : lsrV 1 := fun _ => 1
lemma lsrNegCen : lsrCen lsrNegCol := by
  norm_num [lsrCen,lsrNegCol,lsrScale,lsrCol,Fin.sum_univ_succ]
lemma lsrNegCorr : lsrCorr lsrOne lsrNegCol = lsrNegB := by
  funext j
  rw [lsrNegCol,lsrCorOne,lsrDotScaleR,lsrSingleUnit,mul_one]
  rfl
lemma lsrNegFit : lsrFit lsrOne lsrNegB = lsrNegCol := lsrSingleFit _
lemma lsrNegAt : lsrAt lsrOne lsrNegCol 0 univ 1 lsrGOne := by
  unfold lsrAt
  rw [lsrZeroFit,sub_zero,lsrNegCorr]
  dsimp only
  refine ⟨⟨one_pos,⟨fun _ => by simp [lsrNegB],0,by simp [lsrNegB]⟩,
    by simp [lsrActive,lsrNegB]⟩,univ_nonempty,?_⟩
  intro j _
  norm_num [lsrFlip,lsrScale,lsrSigns,lsrSign,lsrNegB,lsrMix,lsrDot,lsrOne,lsrCol,lsrGOne,Fin.sum_univ_succ]

lemma lsrFitBound {X : lsrX n m} {y : lsrV n} {C : ℝ} (h : lsrSup (lsrCorr X y) C)
    (b : lsrV m) : lsrDot (lsrFit X b) y ≤ C*lsrL b := by
  unfold lsrFit lsrL
  rw [lsrDotMix,mul_sum]
  apply sum_le_sum
  intro j _
  calc
    _ ≤ |b j * lsrDot (X j) y| := le_abs_self _
    _ = |lsrDot (X j) y| * |b j| := by rw [abs_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.1 j) (abs_nonneg _)
lemma lsrLinearKink {X : lsrX n m} {y : lsrV n} {b : lsrV m} (hy : lsrFit X b = y)
    (hb : ∀ i, b i ≠ 0) (hp : lsrLoss y = lsrL b) (hp' : 0 < lsrL b)
    (hc : lsrSup (lsrCorr X y) 1) : lsrKink X y 0 0 1 univ := by
  let w := fun t => lsrScale (t/lsrL b) b
  have hz : w 0 = 0 := by funext j; simp [w,lsrScale]
  have ho : lsrOLS X y b := by
    intro j
    rw [hy,sub_self]
    simp [lsrCorr,lsrDot]
  refine ⟨by rw [lsrZeroFit,sub_zero];exact hc,w,lsrL b,⟨le_rfl,hp',⟨b,ho,le_rfl⟩,?_,?_⟩,
    hz,Or.inl rfl⟩
  · rintro t ⟨ht,he⟩
    let a := t/lsrL b
    have hn : 0 ≤ a := div_nonneg ht hp'.le
    have ha : a*lsrL b = t := div_mul_cancel₀ t hp'.ne'
    have h' : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_one hp').mpr he)
    have hw : lsrL (w t) = t := by
      change ∑ i, |a*b i| = _
      simp_rw [abs_mul, abs_of_nonneg hn]
      rw [← mul_sum]
      exact ha
    refine ⟨hw.le,?_⟩
    intro p hq
    let r := y-lsrFit X (w t)
    have hw' : lsrFit X (w t) = lsrScale a y := by
      unfold lsrFit w
      rw [lsrMixScale]
      exact congrArg (lsrScale a) hy
    have hr : r = lsrScale (1-a) y := by
      unfold r
      rw [hw']
      funext i
      simp [lsrScale];ring
    have hl : lsrDot (lsrFit X (w t)) y = t := by
      rw [hw',lsrDotScale,show lsrDot y y = lsrL b from hp,ha]
    have hh := (lsrFitBound hc p).trans (by simpa using hq : 1*lsrL p ≤ t)
    have hd : lsrDot (lsrFit X p - lsrFit X (w t)) r ≤ 0 := by
      rw [hr,lsrDotScaleR,lsrDotSubL,hl]
      exact mul_nonpos_of_nonneg_of_nonpos h' (sub_nonpos.mpr hh)
    have hq' := lsrZero (lsrFit X p - lsrFit X (w t))
    have he' : y-lsrFit X p = r - (lsrFit X p - lsrFit X (w t)) := by
      unfold r
      exact (sub_sub_sub_cancel_right _ _ _).symm
    rw [he',lsrLossEq r,lsrDotComm r]
    change lsrLoss r ≤ _
    linarith
  · intro t ht
    ext i
    simp [lsrSupport,w,lsrScale,div_ne_zero ht.1.ne' hp'.ne',hb i]
lemma lsrNegKink : lsrKink lsrOne lsrNegCol 0 0 1 univ := by
  refine lsrLinearKink lsrNegFit (fun _ => by simp [lsrNegB]) ?_
    (by simp [lsrL,lsrNegB]) ?_
  · rw [lsrNegCol,lsrScaleLoss,show lsrLoss lsrCol = 1 from lsrSingleUnit]
    norm_num [lsrL,lsrNegB]
  · rw [lsrNegCorr]
    exact ⟨fun _ => by simp [lsrNegB],0,by simp [lsrNegB]⟩

lemma lsrPairKink : lsrKink lsrTwoX lsrTwoY 0 0 1 univ := by
  refine lsrLinearKink (b := lsrDoubleCol) rfl (fun _ => by norm_num [lsrDoubleCol]) ?_
    (by norm_num [lsrL,lsrDoubleCol,Fin.sum_univ_succ]) ?_
  · norm_num [lsrLoss,lsrL,lsrTwoY,lsrFit,lsrMix,lsrDoubleCol,lsrDot,lsrTwoX,Fin.sum_univ_succ]
  · exact ⟨fun j => by rw [lsrCorr,lsrTwoGram,abs_one],0,by rw [lsrCorr,lsrTwoGram,abs_one]⟩

noncomputable def lsrSpike (x : lsrV 1) : ℝ := if x = 0 then 1 else 0
theorem lsrPointwise100_refutation : ¬ lsrPointwise100 := by
  intro h
  have he : lsrSpike =ᵐ[volume] (fun _ : lsrV 1 => (0:ℝ)) := by
    have hz : ∀ᵐ x ∂(volume : Measure (lsrV 1)), x ≠ 0 := by
      rw [ae_iff]
      simp
    exact hz.mono fun x hx => by simp [lsrSpike,hx]
  have hw : lsrWeak lsrSpike := by
    refine ⟨(integrable_zero (lsrV 1) ℝ volume |>.congr he.symm).locallyIntegrable,?_⟩
    intro i
    refine ⟨fun _ => 0,locallyIntegrable_const _,?_⟩
    intro φ _ _
    have eq : (fun x => lsrSpike x*lsrDiag φ i x) =ᵐ[volume] (fun _ => (0:ℝ)) :=
      he.mono fun x hx => by simp [hx]
    rw [integral_congr_ae eq]
    simp
  have ha := (h 1 lsrSpike one_pos).mpr hw
  obtain ⟨y,hy⟩ := (ha 0).1.exists
  let a := -y 0
  let b := a+1
  let f := fun t => lsrSpike (lsrRay y t (lsrBasis 1 0))
  have hab : a ≤ b := by dsimp [b];linarith
  have hf : ContinuousOn f (Set.Icc a b) := by
    simpa only [Set.uIcc_of_le hab] using (hy a b).continuousOn
  have hfa : f a = 1 := by
    have h0 : lsrRay y a (lsrBasis 1 0) = 0 := by
      funext j
      have e : j = 0 := Subsingleton.elim _ _
      simp [e,lsrRay,a,lsrScale,lsrBasis]
    simp [f,h0,lsrSpike]
  have hfb : f b = 0 := by
    have h0 : lsrRay y b (lsrBasis 1 0) ≠ 0 := by
      intro he
      have e := congrFun he 0
      simp [lsrRay,b,a,lsrScale,lsrBasis] at e
    simp [f,h0,lsrSpike]
  have hh : (1/2 : ℝ) ∈ Set.Icc (f b) (f a) := by rw [hfb,hfa];norm_num
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc' hab hf hh
  unfold f lsrSpike at ht
  split at ht <;> norm_num at ht

theorem refute_claim_100 : ¬ claim_100 := lsrPointwise100_refutation

noncomputable def lsrPosY := lsrFit lsrTwoX (fun j => if j.val = 0 then 2/3 else -2/3)
noncomputable def lsrPosC : lsrV 2 := fun j => if j.val = 0 then 1 else -1
lemma lsrPosCen : lsrCen lsrPosY := by
  norm_num [lsrPosY,lsrFit,lsrMix,lsrCen,lsrTwoX,Fin.sum_univ_succ]
lemma lsrPosCorr : lsrCorr lsrTwoX lsrPosY = lsrPosC := by
  funext j
  fin_cases j <;> norm_num [lsrCorr,lsrDot,lsrPosY,lsrPosC,lsrFit,lsrMix,lsrTwoX,Fin.sum_univ_succ]
lemma lsrFirstPositive {g : lsrV 2} (h : lsrFace lsrTwoX {0} g) :
    g 0 = 1 ∧ lsrGauge {0} g = 1 ∧ lsrDir lsrTwoX {0} g = lsrTwoX 0 := by
  have e := h.gram 0 (mem_singleton_self _)
  norm_num [lsrDot,lsrMix,lsrTwoX,Fin.sum_univ_succ] at e
  have h0 : g 0 = 1 := by linarith
  have ha : lsrGauge {0} g = 1 := by simp [lsrGauge,h0]
  refine ⟨h0,ha,?_⟩
  funext i
  simp [lsrDir,lsrMix,lsrW,lsrScale,ha,h0]
lemma lsrPositiveSoon {g : lsrV 2} (h : lsrFace lsrTwoX {0} g) (z : ℝ) :
    lsrPlusHit lsrTwoX {0} g lsrPosC 1 z ↔ z = 4/3 := by
  obtain ⟨_,ha,hu⟩ := lsrFirstPositive h
  have h2 : lsrDot (lsrTwoX 1) (lsrTwoX 0) = -1/2 := by
    norm_num [lsrDot,lsrTwoX,Fin.sum_univ_succ]
  constructor
  · rintro ⟨_,j,hj,_,hz⟩
    have he : j = 1 := by fin_cases j <;> simp_all
    rw [he,ha,hu,h2] at hz
    norm_num [lsrPosC] at hz
    linarith
  · rintro rfl
    refine ⟨by norm_num,1,by decide,?_⟩
    rw [ha,hu,h2]
    norm_num [lsrPosC]

noncomputable def lsrPairNeg := lsrScale (-1) lsrTwoY
noncomputable def lsrPairNB : lsrV 2 := fun _ => -2
lemma lsrPNCorr : lsrCorr lsrTwoX (lsrPairNeg-lsrFit lsrTwoX 0) = fun _ => -1 := by
  rw [lsrZeroFit,sub_zero]
  funext j
  rw [lsrPairNeg,lsrCorr,lsrDotScaleR,lsrTwoGram,mul_one]
lemma lsrPairNegCen : lsrCen lsrPairNeg := by
  unfold lsrCen lsrPairNeg lsrScale
  rw [← mul_sum,lsrTwoCen,mul_zero]
lemma lsrPairNegKink : lsrKink lsrTwoX lsrPairNeg 0 0 1 univ := by
  have he : lsrFit lsrTwoX lsrPairNB = lsrPairNeg := by
    have hh : lsrPairNB = lsrScale (-1) lsrDoubleCol := by
      funext i
      norm_num [lsrPairNB,lsrScale,lsrDoubleCol]
    rw [hh,lsrFit,lsrMixScale]
    rfl
  refine lsrLinearKink he (fun _ => by norm_num [lsrPairNB]) ?_
    (by norm_num [lsrL,lsrPairNB,Fin.sum_univ_succ]) ?_
  · rw [lsrPairNeg,lsrScaleLoss]
    norm_num [lsrLoss,lsrL,lsrTwoY,lsrFit,lsrMix,lsrDoubleCol,lsrPairNB,lsrDot,lsrTwoX,Fin.sum_univ_succ]
  · have hc := lsrPNCorr
    rw [lsrZeroFit,sub_zero] at hc
    rw [hc]
    exact ⟨fun _ => by simp,0,by simp⟩

lemma lsrFullFit {X : lsrX n m} (h : Function.Injective (lsrFit X)) : lsrFull X := by
  intro A p q he j hj
  let z := fun v : lsrV m => fun i => if i ∈ A then v i else 0
  have e (v : lsrV m) : lsrFit X (z v) = lsrMix X A v := by
    funext i
    unfold lsrFit lsrMix
    rw [←sum_subset (subset_univ A) (fun j _ hj => by simp [z,hj])]
    exact sum_congr rfl fun j hj => by simp [z,hj]
  have eq := h (show lsrFit X (z p) = lsrFit X (z q) by rw [e,e,he])
  simpa [z,hj] using congrFun eq j
lemma lsrLassoCert {X : lsrX n m} {y : lsrV n} {b : lsrV m} {t C : ℝ}
    (hc : lsrSup (lsrCorr X (y-lsrFit X b)) C) (hp : 0 ≤ C)
    (hb : lsrL b = t) (he : lsrDot (lsrFit X b) (y-lsrFit X b) = C*t) :
    lsrLasso X y t b := by
  refine ⟨hb.le,fun p hq => ?_⟩
  have hh := (lsrFitBound hc p).trans (mul_le_mul_of_nonneg_left hq hp)
  let z := lsrFit X p - lsrFit X b
  let r := y-lsrFit X b
  have hz : lsrDot r z ≤ 0 := by
    rw [lsrDotComm]
    unfold z r
    rw [lsrDotSubL,he]
    exact sub_nonpos.mpr hh
  have he' : y-lsrFit X p = r-z := (sub_sub_sub_cancel_right _ _ _).symm
  rw [he',lsrLossEq r z]
  change lsrLoss r ≤ _
  linarith [lsrZero z]
noncomputable def lsrThreeX : lsrX 6 3 := fun j =>
  if j.val = 0 then lsrTwoX 0 else if j.val = 1 then lsrTwoX 1 else fun i =>
    if i.val = 0 ∨ i.val = 3 then 0 else if i.val < 3 then 1/2 else -1/2
noncomputable def lsrThreeB : lsrV 3 := fun j => if j.val = 0 then 3 else if j.val = 1 then 4 else 2
noncomputable def lsrThreeY := lsrFit lsrThreeX lsrThreeB
noncomputable def lsrThreeT (t : ℝ) : lsrV 3 := fun j => if j.val < 2 then t/2 else 0
noncomputable def lsrThreeQ : lsrV 3 := fun j => if j.val = 0 then 3 else if j.val = 1 then 4 else -2
noncomputable def lsrThreeC : lsrV 3 := fun j => if j.val < 2 then 1 else -1
lemma lsrThreeFull : lsrDesign lsrThreeX := by
  refine ⟨by decide,?_,lsrFullFit ?_⟩
  · intro j
    fin_cases j <;> norm_num [lsrCen,lsrLoss,lsrDot,lsrThreeX,lsrTwoX,Fin.sum_univ_succ]
  · intro p q he
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    have h3 := congrFun he 3
    norm_num [lsrFit,lsrMix,lsrThreeX,lsrTwoX,Fin.sum_univ_succ] at h0 h1 h3
    funext j
    fin_cases j <;> norm_num <;> linarith
lemma lsrThreeCen : lsrCen lsrThreeY := by
  norm_num [lsrThreeY,lsrFit,lsrMix,lsrCen,lsrThreeB,lsrThreeX,lsrTwoX,Fin.sum_univ_succ]
lemma lsrThreeCorr : lsrCorr lsrThreeX (lsrThreeY-lsrFit lsrThreeX 0) = lsrThreeC := by
  rw [lsrZeroFit,sub_zero]
  funext j
  fin_cases j <;> norm_num [lsrCorr,lsrDot,lsrThreeY,lsrFit,lsrMix,lsrThreeB,lsrThreeC,
    lsrThreeX,lsrTwoX,Fin.sum_univ_succ]
lemma lsrThreeKink : lsrKink lsrThreeX lsrThreeY 0 0 1 {0,1} := by
  have ho : lsrOLS lsrThreeX lsrThreeY lsrThreeB := by
    intro j
    unfold lsrThreeY
    rw [sub_self]
    simp [lsrCorr,lsrDot]
  have h0 : lsrThreeT 0 = 0 := by ext j;simp [lsrThreeT]
  have he : lsrSup (lsrCorr lsrThreeX (lsrThreeY-lsrFit lsrThreeX 0)) 1 := by
    rw [lsrThreeCorr]
    exact ⟨fun j => by fin_cases j <;> norm_num [lsrThreeC],0,by norm_num [lsrThreeC]⟩
  refine ⟨he,lsrThreeT,1,⟨le_rfl,one_pos,⟨lsrThreeB,ho,
    by norm_num [lsrL,lsrThreeB,Fin.sum_univ_succ]⟩,?_,?_⟩,h0,Or.inl rfl⟩
  · rintro t ⟨ht,ht'⟩
    have hc (j : Fin 3) : lsrCorr lsrThreeX (lsrThreeY-lsrFit lsrThreeX (lsrThreeT t)) j =
        if j.val < 2 then 1-t/4 else -1+3*t/8 := by
      fin_cases j <;> norm_num [lsrCorr,lsrDot,lsrThreeY,lsrFit,lsrMix,lsrThreeB,lsrThreeT,
        lsrThreeX,lsrTwoX,Fin.sum_univ_succ] <;> ring
    refine lsrLassoCert (C := 1-t/4) ?_ (by linarith) ?_ ?_
    · refine ⟨fun j => ?_,0,?_⟩
      · rw [hc,abs_le]
        split <;> constructor <;> linarith
      · rw [hc,if_pos (by decide : (0:Fin 3).val < 2),abs_of_nonneg (by linarith : 0 ≤ 1-t/4)]
    · norm_num [lsrL,lsrThreeT,Fin.sum_univ_succ,abs_of_nonneg (by linarith : 0 ≤ t/2),abs_mul,abs_of_nonneg ht]
      <;> ring
    · unfold lsrFit
      rw [lsrDotMix]
      change ∑ j, lsrThreeT t j * lsrCorr lsrThreeX (lsrThreeY-lsrFit lsrThreeX (lsrThreeT t)) j = _
      simp_rw [hc]
      norm_num [lsrThreeT,Fin.sum_univ_succ]
      <;> ring
  · intro t ht
    have ht' : t ≠ 0 := ht.1.ne'
    ext j
    fin_cases j <;> norm_num [lsrSupport,lsrThreeT,ht']

lemma lsrFaceSign {X : lsrX n m} {A : lsrA m} {c g : lsrV m}
    (ha : lsrFace (lsrFlip X (lsrSigns c)) A g) {j : Fin m} (hj : j ∈ A) :
    |lsrSigns c j| = 1 := by
  have h := ha.gram j hj
  change lsrDot (lsrScale (lsrSigns c j) (X j)) _ = 1 at h
  rw [lsrDotScale] at h
  have h' : lsrSigns c j ≠ 0 := by intro hz;rw [hz,zero_mul] at h;norm_num at h
  unfold lsrSigns lsrSign at h' ⊢
  split_ifs at h' ⊢ <;> simp_all
lemma lsrFaceUnit {X : lsrX n m} {A : lsrA m} {c g : lsrV m}
    (hx : lsrDesign X) (ha : lsrFace (lsrFlip X (lsrSigns c)) A g) {j : Fin m}
    (hj : j ∈ A) : lsrLoss (lsrFlip X (lsrSigns c) j) = 1 := by
  rw [lsrFlip,lsrScaleLoss,(hx.2.1 j).2,←sq_abs,lsrFaceSign ha hj]
  norm_num
lemma lsrFaceInject {X : lsrX n m} {A : lsrA m} {c g : lsrV m}
    (hx : lsrDesign X) (ha : lsrFace (lsrFlip X (lsrSigns c)) A g)
    {p q : lsrV m} (he : lsrMix (lsrFlip X (lsrSigns c)) A p =
      lsrMix (lsrFlip X (lsrSigns c)) A q) :
    ∀ j ∈ A, p j = q j := by
  let v := fun b : lsrV m => fun i => lsrSigns c i*b i
  have h (b : lsrV m) : lsrMix X A (v b) = lsrMix (lsrFlip X (lsrSigns c)) A b := by
    funext i
    apply sum_congr rfl
    intro j _
    unfold v lsrFlip lsrScale
    ring
  have eq := hx.2.2 A (v p) (v q) ((h p).trans (he.trans (h q).symm))
  intro j hj
  have hs : lsrSigns c j ≠ 0 := by
    intro hz
    have hp := lsrFaceSign ha hj
    rw [hz,abs_zero] at hp
    norm_num at hp
  exact mul_left_cancel₀ hs (eq j hj)
lemma lsrGramUnique {X : lsrX n m} {A : lsrA m} {c g p : lsrV m}
    (hx : lsrDesign X) (ha : lsrFace (lsrFlip X (lsrSigns c)) A g)
    (hp : lsrFace (lsrFlip X (lsrSigns c)) A p) :
    ∀ j ∈ A, g j = p j := by
  apply lsrFaceInject hx ha
  exact lsrSpanUnique ⟨_,rfl⟩ ⟨_,rfl⟩ fun j hj =>
    (ha.gram j hj).trans (hp.gram j hj).symm
lemma lsrTwoPositive {X : lsrX n 2} {A : lsrA 2} {c g : lsrV 2}
    (hx : lsrDesign X) (ha : lsrFace (lsrFlip X (lsrSigns c)) A g) :
    ∀ j ∈ A, 0 < g j := by
  have hp := lsrFacePos ha
  have casesA : A = {0} ∨ A = {1} ∨ A = univ := by
    have hh : ∀ B : lsrA 2, B.Nonempty → B = {0} ∨ B = {1} ∨ B = univ := by decide
    exact hh A ha.ne
  rcases casesA with rfl|rfl|rfl
  · simpa using hp
  · simpa using hp
  let Y := lsrFlip X (lsrSigns c)
  let p : lsrV 2 := fun i => if i.val = 0 then g 1 else g 0
  have z0 : lsrDot (Y 0) (Y 0) = 1 := lsrFaceUnit hx ha (mem_univ 0)
  have z1 : lsrDot (Y 1) (Y 1) = 1 := lsrFaceUnit hx ha (mem_univ 1)
  have ze (j : Fin 2) : lsrDot (lsrMix Y univ g) (Y j) = 1 :=
    (lsrDotComm _ _).trans (ha.gram _ (mem_univ j))
  have e0 := ze 0
  have e1 := ze 1
  rw [lsrDotMix] at e0 e1
  norm_num [Fin.sum_univ_succ,z0,z1,lsrDotComm (Y 1) (Y 0)] at e0 e1
  have hs : lsrFace Y univ p := by
    refine ⟨univ_nonempty,?_⟩
    intro j _
    rw [lsrDotComm,lsrDotMix]
    fin_cases j <;> norm_num [p,Fin.sum_univ_succ,z0,z1,lsrDotComm (Y 1) (Y 0)] <;> linarith
  have eq : g 0 = g 1 := lsrGramUnique hx ha hs 0 (mem_univ _)
  norm_num [Fin.sum_univ_succ] at hp
  intro j _
  fin_cases j <;> norm_num <;> linarith
lemma lsrTwoChooses {X : lsrX n 2} {y : lsrV n} {P : lsrTrack n 2} {k : ℕ}
    (hx : lsrDesign X) (h : lsrChoose lsrMode.stage X y P k) : P.B k = P.A k := by
  obtain ⟨_,_,_,_,h⟩ := h
  rw [if_pos rfl] at h
  obtain ⟨g,p,ha,hp⟩ := h
  let Y := lsrFlip X (lsrSigns (lsrCC X y P k))
  let A := P.A k
  let u := lsrDir Y A g
  have hw : ∀ j ∈ A, 0 < lsrW A g j :=
    fun j hj => mul_pos (lsrGaugePos ha) (lsrTwoPositive hx ha j hj)
  have hu : lsrCone Y A u := ⟨lsrW A g,fun j hj => (hw j hj).le,rfl⟩
  have he : lsrLoss (u-lsrMix Y A p) ≤ lsrLoss (u-u) := hp.2.2.2 u hu
  rw [sub_self,show lsrLoss (0:lsrV n) = 0 by simp [lsrLoss,lsrDot]] at he
  have hz := sub_eq_zero.mp (lsrLossZero _ (le_antisymm he (lsrZero _)))
  have hv : ∀ j ∈ A, lsrW A g j = p j := lsrFaceInject hx ha hz
  rw [hp.2.1]
  exact filter_true_of_mem fun j hj => (hv j hj) ▸ hw j hj

def lsrClean (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) :=
  P.b 0 = 0 ∧ lsrOLS X y (P.b P.L) ∧ ∀ k, k < P.L →
    lsrAt X y (P.b k) (P.A k) (P.C k) (P.g k) ∧ P.B k = P.A k ∧
    lsrNext X (lsrCC X y P k) (P.A k) (P.C k) (P.g k) (P.t k) ∧
    P.b (k+1) = lsrRay (P.b k) (P.t k) (lsrDrift X y P k)
lemma lsrSupUnique {c : lsrV m} {C D : ℝ} (h : lsrSup c C) (h' : lsrSup c D) : C = D := by
  obtain ⟨i,hi⟩ := h.2
  obtain ⟨j,hj⟩ := h'.2
  exact le_antisymm (hi ▸ h'.1 i) (hj ▸ h.1 j)
lemma lsrCleanOfRun {X : lsrX n m} {y : lsrV n} {P : lsrTrack n m} {f : lsrMode}
    (h : lsrRun f X y P) (hh : f ≠ lsrMode.lasso)
    (he : ∀ k, k < P.L → P.B k = P.A k) : lsrClean X y P := by
  refine ⟨h.1.1,h.2,?_⟩
  intro k hk
  have hA : ∃ M, lsrSup (lsrCC X y P k) M ∧ P.A k = lsrActive (lsrCC X y P k) M := by
    cases k with
    | zero => exact h.1.2.1
    | succ l =>
      obtain ⟨_,_,_,_,hl⟩ := (h.1.2.2 l (Nat.lt_of_succ_lt hk)).2
      exact (hl.resolve_right (fun h => hh h.1)).2.2
  obtain ⟨M,hs,hz⟩ := hA
  obtain ⟨⟨hp,hc,_,hg,_⟩,_,hb,t,ht,ht'⟩ := h.1.2.2 k hk
  have e := he k hk
  rw [e] at hg ht
  rw [lsrSupUnique hs hc] at hz
  rw [← (ht'.resolve_right (fun h => hh h.1)).1] at ht
  exact ⟨⟨⟨hp,hc,hz⟩,hg⟩,e,ht,hb⟩
lemma lsrNextUnique {X : lsrX n m} {c : lsrV m} {A : lsrA m} {C : ℝ} {g : lsrV m}
    {t u : ℝ} (ht : lsrNext X c A C g t) (hu : lsrNext X c A C g u) : t = u := by
  rcases ht with ⟨⟨i,hi⟩,hl⟩|⟨hn,h⟩ <;> rcases hu with ⟨⟨j,hj⟩,hl'⟩|⟨hn',h'⟩
  · exact le_antisymm (hl _ _ hj) (hl' _ _ hi)
  · exact False.elim (hn' _ _ hi)
  · exact False.elim (hn _ _ hj)
  · exact h.trans h'.symm
lemma lsrCleanStep {X : lsrX n m} {y : lsrV n} {P Q : lsrTrack n m}
    (hx : lsrDesign X) (hp : lsrClean X y P) (hq : lsrClean X y Q) {k : ℕ}
    (hk : k < P.L) (hk' : k < Q.L) (hb : P.b k = Q.b k) :
    P.t k = Q.t k ∧ lsrDrift X y P k = lsrDrift X y Q k ∧ P.b (k+1) = Q.b (k+1) := by
  obtain ⟨ha,he,hn,hu⟩ := hp.2.2 k hk
  obtain ⟨ha',he',hn',hu'⟩ := hq.2.2 k hk'
  have hc : lsrCC X y P k = lsrCC X y Q k := by unfold lsrCC; rw [hb]
  rw [hb] at ha
  have hC := lsrSupUnique ha.1.2.1 ha'.1.2.1
  have hA : P.A k = Q.A k := by rw [ha.1.2.2,ha'.1.2.2,hC]
  rw [hA] at ha
  have gg := lsrGramUnique hx ha.2 ha'.2
  have hG : lsrGauge (Q.A k) (P.g k) = lsrGauge (Q.A k) (Q.g k) := by
    unfold lsrGauge
    rw [sum_congr rfl gg]
  have hD : lsrD (lsrSigns (lsrCC X y Q k)) (Q.A k) (P.g k) =
      lsrD (lsrSigns (lsrCC X y Q k)) (Q.A k) (Q.g k) := by
    funext j
    by_cases hj : j ∈ Q.A k
    · simp [lsrD,hj,lsrW,lsrScale,hG,gg j hj]
    · simp [lsrD,hj]
  have hU : lsrStepDir X (lsrCC X y Q k) (Q.A k) (P.g k) =
      lsrStepDir X (lsrCC X y Q k) (Q.A k) (Q.g k) := by
    unfold lsrStepDir
    rw [←lsrFitD,←lsrFitD,hD]
  rw [hc,hA,hC] at hn
  have heq : lsrNext X (lsrCC X y Q k) (Q.A k) (Q.C k) (Q.g k) (P.t k) := by
    simpa only [lsrNext,lsrHit,hG,hU] using hn
  have ht := lsrNextUnique heq hn'
  have hd : lsrDrift X y P k = lsrDrift X y Q k := by
    unfold lsrDrift
    rw [hc,he,he',hA,hD]
  exact ⟨ht,hd,by rw [hu,hu',hb,ht,hd]⟩
lemma lsrCleanCoeff {X : lsrX n m} {y : lsrV n} {P Q : lsrTrack n m}
    (hx : lsrDesign X) (hp : lsrClean X y P) (hq : lsrClean X y Q) (k : ℕ)
    (hk : k ≤ P.L) (hk' : k ≤ Q.L) : P.b k = Q.b k := by
  induction k with
  | zero => exact hp.1.trans hq.1.symm
  | succ k ih => exact (lsrCleanStep hx hp hq hk hk'
      (ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hk'))).2.2
lemma lsrCleanLen {X : lsrX n m} {y : lsrV n} {P Q : lsrTrack n m}
    (hx : lsrDesign X) (hp : lsrClean X y P) (hq : lsrClean X y Q) : P.L ≤ Q.L := by
  by_contra! he
  have hf := (hp.2.2 Q.L he).1.1
  obtain ⟨j,hj⟩ := hf.2.1.2
  rw [lsrCleanCoeff hx hp hq Q.L he.le le_rfl,hq.2.1 j,abs_zero] at hj
  exact hf.1.ne hj
lemma lsrCleanAlong {X : lsrX n m} {y : lsrV n} {P Q : lsrTrack n m}
    (hx : lsrDesign X) (hp : lsrClean X y P) (hq : lsrClean X y Q) {b : lsrV m}
    (hb : lsrAlong X y P b) : lsrAlong X y Q b := by
  have hl := lsrCleanLen hx hp hq
  rcases hb with he|⟨k,hk,t,ht,rfl⟩
  · left
    rw [he,lsrCleanCoeff hx hp hq P.L le_rfl hl,le_antisymm hl (lsrCleanLen hx hq hp)]
  · have hq' := hk.trans_le hl
    have hb' := lsrCleanCoeff hx hp hq k hk.le hq'.le
    obtain ⟨ht',hd,_⟩ := lsrCleanStep hx hp hq hk hq' hb'
    exact Or.inr ⟨k,hq',t,ht' ▸ ht,by rw [hd,hb']⟩
theorem prove_claim_41 : claim_41 := by
  rintro n X y hx _ P Q ⟨hp,_⟩ ⟨hq,_⟩ b
  have h1 := lsrCleanOfRun hp (by decide)
    (fun k hk => (hp.1.2.2 k hk).1.2.2.2.2)
  have h2 := lsrCleanOfRun hq (by decide)
    (fun k hk => lsrTwoChooses hx (hq.1.2.2 k hk).1)
  exact ⟨lsrCleanAlong hx h1 h2,lsrCleanAlong hx h2 h1⟩

lemma lsrBasisFit (x : lsrV n) : lsrFit (lsrBasis n) x = x := by
  funext i
  simp [lsrFit,lsrMix,lsrBasis]
lemma lsrBasisDot (x : lsrV n) (j : Fin n) : lsrDot (lsrBasis n j) x = x j := by
  simp [lsrDot,lsrBasis]
lemma lsrBasisCC (x b : lsrV n) : lsrCorr (lsrBasis n) (x-lsrFit (lsrBasis n) b) = x-b := by
  rw [lsrBasisFit]
  exact funext fun j => lsrBasisDot _ j
lemma lsrBasisSup {x b : lsrV n} {A : lsrA n} {C : ℝ} {g : lsrV n}
    (h : lsrAt (lsrBasis n) x b A C g) :
    lsrInitial (x-b) C A ∧ ∀ j ∈ A, g j = 1 := by
  unfold lsrAt at h
  rw [lsrBasisCC] at h
  refine ⟨h.1,?_⟩
  intro j hj
  have hs := lsrFaceSign h.2 hj
  have he := h.2.gram j hj
  rw [lsrFlip,lsrDotScale,lsrBasisDot] at he
  have hm : lsrMix (lsrFlip (lsrBasis n) (lsrSigns (x-b))) A g j =
      g j*lsrSigns (x-b) j := by
    unfold lsrMix
    rw [sum_eq_single_of_mem _ hj]
    · simp [lsrFlip,lsrScale,lsrBasis]
    · intro i _ hij
      simp [lsrFlip,lsrScale,lsrBasis,hij]
  rw [hm] at he
  have hz : lsrSigns (x-b) j ^ 2 = 1 := by rw [←sq_abs,hs,one_pow]
  linear_combination he - g j*hz
lemma lsrSignedAbs (x : ℝ) : ∃ s : ℝ, |s| = 1 ∧ s*x = |x| := by
  by_cases h : 0 ≤ x
  · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg h]⟩
  · exact ⟨-1,by simp,by rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]⟩
lemma lsrBasisHit {c : lsrV n} {A : lsrA n} {C : ℝ} {g : lsrV n} {j : Fin n}
    (hj : j ∉ A) (z : ℝ) :
    lsrHit (lsrBasis n) c A C g j z ↔ 0 < z ∧ ∃ s : ℝ, |s| = 1 ∧
      lsrGauge A g ≠ 0 ∧ z = (C-s*c j)/lsrGauge A g := by
  have h : lsrDot (lsrBasis n j) (lsrStepDir (lsrBasis n) c A g) = 0 := by
    rw [lsrStepDir,←lsrFitD,lsrBasisDot,lsrBasisFit]
    simp [lsrD,hj]
  simp [lsrHit,hj,h]
lemma lsrBasisNext {c : lsrV n} {A : lsrA n} {C : ℝ} {g : lsrV n} {t : ℝ}
    (hi : lsrInitial c C A) (hp : 0 < lsrGauge A g) (ht : 0 < t)
    (hn : lsrNext (lsrBasis n) c A C g t) :
    let D := C-t*lsrGauge A g
    0 ≤ D ∧ D < C ∧ (∀ j, j ∉ A → |c j| ≤ D) ∧
      (D = 0 ∨ ∃ j, j ∉ A ∧ |c j| = D) := by
  let D := C-t*lsrGauge A g
  have hj (j : Fin n) (h : j ∉ A) :
      lsrHit (lsrBasis n) c A C g j ((C-|c j|)/lsrGauge A g) := by
    obtain ⟨s,hs,he⟩ := lsrSignedAbs (c j)
    have hh : |c j| < C := lt_of_le_of_ne (hi.2.1.1 j) fun hz =>
      h (hi.2.2.symm ▸ mem_filter.mpr ⟨mem_univ _,hz⟩)
    exact (lsrBasisHit h _).mpr ⟨div_pos (sub_pos.mpr hh) hp,s,hs,hp.ne',by rw [he]⟩
  have hb (j : Fin n) (h : j ∉ A) : |c j| ≤ D := by
    have he : t ≤ (C-|c j|)/lsrGauge A g := by
      rcases hn with hq|hq
      · exact hq.2 j _ (hj j h)
      · exact (hq.1 j _ (hj j h)).elim
    unfold D
    linarith [(le_div_iff₀ hp).mp he]
  have hd : D < C := sub_lt_self _ (mul_pos ht hp)
  rcases hn with ⟨⟨j,hj'⟩,_⟩|⟨_,h⟩
  · have hj := hj'.1
    obtain ⟨_,s,hs,_,he⟩ := (lsrBasisHit hj t).mp hj'
    have hh := hb j hj
    have he' : D = s*c j := by unfold D;rw [he,div_mul_cancel₀ _ hp.ne'];ring
    have hle : D ≤ |c j| := by
      rw [he']
      simpa [abs_mul,hs] using le_abs_self (s*c j)
    exact ⟨(abs_nonneg _).trans hh,hd,hb,Or.inr ⟨j,hj,le_antisymm hh hle⟩⟩
  · have he : D = 0 := by unfold D;rw [h,div_mul_cancel₀ _ hp.ne',sub_self]
    exact ⟨he.ge,hd,hb,Or.inl he⟩
lemma lsrOrderedSize {x : lsrV n} {π : Equiv.Perm (Fin n)} {k : ℕ} {A : lsrA n} {C : ℝ}
    (hp : Antitone (fun i => |x (π i)|)) (hk : k ≤ n) (hc : 0 < C)
    (ha : ∀ i, i ∈ A ↔ C ≤ |x i|) :
    A.card ≤ k ↔ lsrThresh x π k < C := by
  by_cases h : k < n
  · let t : Fin n := ⟨k,h⟩
    have he : lsrThresh x π k = |x (π t)| := by simp [lsrThresh,h,t]
    rw [he]
    constructor
    · intro hs
      by_contra! e
      have hj : (Iic t).map π.toEmbedding ⊆ A := by
        intro j hj
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
        exact (ha _).mpr (e.trans (hp (mem_Iic.mp hi)))
      have hf := (card_le_card hj).trans hs
      rw [card_map,Fin.card_Iic] at hf
      exact (Nat.not_succ_le_self k) hf
    · intro he'
      have hj : A ⊆ (Iio t).map π.toEmbedding := by
        intro j hj
        have hi : π.symm j < t := by
          by_contra! hh
          have h' := hp hh
          simp only [π.apply_symm_apply] at h'
          exact he'.not_ge (((ha j).mp hj).trans h')
        exact mem_map.mpr ⟨π.symm j,mem_Iio.mpr hi,π.apply_symm_apply j⟩
      have hf := card_le_card hj
      rw [card_map,Fin.card_Iio] at hf
      exact hf
  · have he : A.card ≤ k := by
      have h' := card_le_univ A
      rw [Fintype.card_fin] at h'
      omega
    simp [he,lsrThresh,h,hc]

lemma lsrSoftSmall {x C : ℝ} (h : |x| ≤ C) : lsrSoft x C = 0 := by
  exact if_neg (not_lt.mpr (abs_le.mp h).2) |>.trans (if_neg (not_lt.mpr (abs_le.mp h).1))
lemma lsrSoftClip (x : ℝ) {C : ℝ} (h : 0 ≤ C) : |x-lsrSoft x C| = min |x| C := by
  by_cases hs : |x| ≤ C
  · rw [lsrSoftSmall hs,sub_zero,min_eq_left hs]
  rw [min_eq_right (le_of_not_ge hs)]
  by_cases hx : C < x
  · rw [lsrSoft,if_pos hx,sub_sub_cancel,abs_of_nonneg h]
  have h' : x < -C := lt_of_not_ge fun hg => hs (abs_le.mpr ⟨hg,le_of_not_gt hx⟩)
  rw [lsrSoft,if_neg hx,if_pos h',show x-(x+C) = -C by ring,abs_neg,abs_of_nonneg h]
lemma lsrSoftGrow {x C D : ℝ} (hc : 0 < C) (hn : 0 ≤ D) (hd : D < C) (ha : C ≤ |x|) :
    lsrSoft x C + (C-D)*lsrSign (x-lsrSoft x C) = lsrSoft x D := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at ha
    have hb : lsrSoft x C = x-C := by
      unfold lsrSoft
      split_ifs <;> linarith
    rw [hb,sub_sub_cancel,lsrSign,if_neg (not_lt.mpr hc.le),if_pos hc,
      lsrSoft,if_pos (hd.trans_le ha)]
    ring
  · rw [abs_of_nonpos hx] at ha
    have hb : lsrSoft x C = x+C := by
      unfold lsrSoft
      split_ifs <;> linarith
    have ht : x < -D := by linarith
    have hu : ¬D < x := by linarith
    rw [hb,show x-(x+C) = -C by ring,lsrSign,if_pos (neg_lt_zero.mpr hc),
      lsrSoft,if_neg hu,if_pos ht]
    ring
noncomputable def lsrTop (P : lsrTrack n n) (j : ℕ) : ℝ :=
  if j < P.L then P.C j else 0
lemma lsrTopSup {P : lsrTrack n n} {x : lsrV n}
    (h : lsrClean (lsrBasis n) x P) (hn : 0 < n) (j : ℕ) (hj : j ≤ P.L) :
    lsrSup (x-P.b j) (lsrTop P j) := by
  rcases hj.eq_or_lt with rfl|hl
  · have hz (i : Fin n) : (x-P.b P.L) i = 0 := by
      have e := h.2.1 i
      rw [lsrBasisCC] at e
      exact e
    simp only [lsrTop,lt_self_iff_false,if_false]
    exact ⟨fun i => by rw [hz,abs_zero],⟨0,hn⟩,by rw [hz,abs_zero]⟩
  · rw [lsrTop,if_pos hl]
    exact (lsrBasisSup (h.2.2 j hl).1).1.2.1
lemma lsrBasisProgress {P : lsrTrack n n} {x : lsrV n}
    (h : lsrClean (lsrBasis n) x P) (hn : 0 < n) (k : ℕ) (hk : k < P.L)
    (ht : 0 < P.t k) (hb : ∀ i, P.b k i = lsrSoft (x i) (lsrTop P k)) :
    (∀ i, i ∈ P.A k ↔ lsrTop P k ≤ |x i|) ∧ 0 ≤ lsrTop P (k+1) ∧
    lsrTop P (k+1) < lsrTop P k ∧
    (∀ i, i ∉ P.A k → |x i| ≤ lsrTop P (k+1)) ∧
    (∀ i, P.b (k+1) i = lsrSoft (x i) (lsrTop P (k+1))) := by
  obtain ⟨ha,hB,hstep,he⟩ := h.2.2 k hk
  rw [lsrTop,if_pos hk] at hb ⊢
  obtain ⟨hi,hg⟩ := lsrBasisSup ha
  have hA (i : Fin n) : i ∈ P.A k ↔ P.C k ≤ |x i| := by
    rw [hi.2.2,lsrActive,mem_filter,Pi.sub_apply,hb,lsrSoftClip _ hi.1.le]
    simp
  have hh : lsrCC (lsrBasis n) x P k = x-P.b k := lsrBasisCC x (P.b k)
  rw [hh] at hstep
  let G := lsrGauge (P.A k) (P.g k)
  let D := P.C k - P.t k*G
  obtain ⟨hd,hl,hi',_⟩ := lsrBasisNext hi (lsrGaugePos ha.2) ht hstep
  have hn' (i : Fin n) (h : i ∉ P.A k) : P.b k i = 0 := by
    rw [hb]
    exact lsrSoftSmall (le_of_not_ge (fun he => h ((hA i).mpr he)))
  have hz (i : Fin n) (h : i ∉ P.A k) : |x i| ≤ D := by
    simpa only [Pi.sub_apply,hn' i h,sub_zero] using hi' i h
  have hsoft (i : Fin n) : P.b (k+1) i = lsrSoft (x i) D := by
    rw [he,lsrDrift,hB,hh]
    change P.b k i + P.t k*lsrD _ _ _ i = _
    by_cases hj : i ∈ P.A k
    · have hh := lsrSoftGrow hi.1 hd hl ((hA i).mp hj)
      simp only [lsrD,if_pos hj,lsrW,lsrScale,hg i hj,mul_one,lsrSigns,
        Pi.sub_apply,hb]
      convert hh using 1
      <;> ring
    · rw [hn' i hj,lsrSoftSmall (hz i hj)]
      simp [lsrD,hj]
  have hsup : lsrSup (x-P.b (k+1)) D := by
    refine ⟨fun i => ?_,?_⟩
    · rw [Pi.sub_apply,hsoft,lsrSoftClip _ hd]
      exact min_le_right _ _
    · obtain ⟨i,hi⟩ := ha.2.ne
      exact ⟨i,by rw [Pi.sub_apply,hsoft,lsrSoftClip _ hd,min_eq_right (hl.le.trans ((hA i).mp hi))]⟩
  have ht' := lsrSupUnique (lsrTopSup h hn (k+1) hk) hsup
  rw [ht']
  exact ⟨hA,hd,hl,hz,hsoft⟩

noncomputable def lsrTally (P : lsrTrack n n) (k j : ℕ) :=
  ((range j).filter fun i => (P.A i).card ≤ k).card
lemma lsrTallyStep (P : lsrTrack n n) (k j : ℕ) :
    lsrTally P k (j+1) = if (P.A j).card ≤ k then lsrTally P k j + 1 else lsrTally P k j := by
  unfold lsrTally
  rw [range_add_one,filter_insert]
  split <;> simp
lemma lsrSoftOutput {P : lsrTrack n n} {x : lsrV n} {π : Equiv.Perm (Fin n)} {k : ℕ}
    (hp : lsrRun lsrMode.ordinary (lsrBasis n) x P) (hn : 0 < n)
    (hπ : Antitone (fun i => |x (π i)|)) (hk : k ≤ n) :
    ∀ i, P.b (lsrTally P k P.L) i = lsrSoft (x i) (lsrThresh x π k) := by
  have h := lsrCleanOfRun hp (by decide)
    (fun j hj => (hp.1.2.2 j hj).1.2.2.2.2)
  let z := lsrThresh x π k
  have hz : z = 0 ∨ ∃ i, z = |x i| := by
    unfold z lsrThresh
    split
    · exact Or.inr ⟨_,rfl⟩
    · exact Or.inl rfl
  have hpos : 0 ≤ z := by
    rcases hz with he|⟨i,he⟩
    · exact he.ge
    · rw [he];exact abs_nonneg _
  have hinit : ∀ i, |x i| ≤ lsrTop P 0 := by
    have hh := (lsrTopSup h hn 0 (Nat.zero_le _)).1
    rw [h.1,sub_zero] at hh
    exact hh
  have hz0 : z ≤ lsrTop P 0 := by
    rcases hz with he|⟨i,he⟩
    · rw [he];exact (abs_nonneg _).trans (hinit ⟨0,hn⟩)
    · rw [he];exact hinit i
  have inv (s : ℕ) (hs : s ≤ P.L) :
      (∀ i, P.b s i = lsrSoft (x i) (lsrTop P s)) ∧
      ((lsrTally P k s = s ∧ z ≤ lsrTop P s) ∨
       (lsrTop P s ≤ z ∧ ∀ i, P.b (lsrTally P k s) i = lsrSoft (x i) z)) := by
    induction s with
    | zero =>
      refine ⟨?_,Or.inl ⟨by simp [lsrTally],hz0⟩⟩
      intro i
      rw [h.1,lsrSoftSmall (hinit i)]
      rfl
    | succ s ih =>
      have hs' : s < P.L := hs
      obtain ⟨hb,hb'⟩ := ih hs'.le
      obtain ⟨ha,hd,hl,hh,he⟩ := lsrBasisProgress h hn s hs' (hp.1.2.2 s hs').2.1 hb
      have hpc : 0 < lsrTop P s := hd.trans_lt hl
      have hsize := lsrOrderedSize hπ hk hpc ha
      refine ⟨he,?_⟩
      rw [lsrTallyStep]
      by_cases hle : (P.A s).card ≤ k
      · rw [if_pos hle]
        have hlt : z < lsrTop P s := hsize.mp hle
        have heq := (hb'.resolve_right fun hu => hlt.not_ge hu.1).1
        refine Or.inl ⟨by rw [heq],?_⟩
        rcases hz with he|⟨i,he⟩
        · rw [he];exact hd
        · rw [he]
          exact hh i fun hi => hlt.not_ge (((ha i).mp hi).trans he.ge)
      · rw [if_neg hle]
        have hgt : lsrTop P s ≤ z := le_of_not_gt fun e => hle (hsize.mpr e)
        refine Or.inr ⟨hl.le.trans hgt,?_⟩
        rcases hb' with ⟨hu,hu'⟩|hu
        · rw [hu,le_antisymm hu' hgt]
          exact hb
        · exact hu.2
  obtain ⟨he,hf⟩ := inv P.L le_rfl
  rcases hf with ⟨h1,h2⟩|h3
  · have heq : z = lsrTop P P.L := le_antisymm h2 (by simpa [lsrTop] using hpos)
    change ∀ i, P.b (lsrTally P k P.L) i = lsrSoft (x i) z
    rw [h1,heq]
    exact he
  · exact h3.2
theorem prove_claim_5 : claim_5 := by
  rintro n x k v π hn hk ⟨P,hp,l,hl,rfl⟩ hπ
  rw [lsrBasisFit]
  change l = lsrTally P k P.L at hl
  rw [hl]
  exact lsrSoftOutput hp hn hπ hk

def pcRaw (j x : ℕ) : ℕ := (x / 10000000 ^ j) % 10000000
def pcColumn (j : ℕ) := (lsrArchive.map (pcRaw j)).sum
def pcProd (j k : ℕ) := (lsrArchive.map (fun x => pcRaw j x * pcRaw k x)).sum
set_option maxRecDepth 9000 in
set_option maxHeartbeats 5000000 in
theorem pcData :
    pcColumn 4 = 836000000 ∧ pcColumn 5 = 510241000 ∧ pcColumn 6 = 220065000 ∧
    pcProd 4 4 = 1634032000000000 ∧ pcProd 4 5 = 1006691530000000 ∧
    pcProd 4 6 = 417248550000000 ∧ pcProd 5 5 = 629808361000000 ∧
    pcProd 5 6 = 250633125000000 ∧ pcProd 6 6 = 116944625000000 := by
  decide

lemma pcSumAux (xs : List ℕ) (f : ℕ → ℕ) (r : ℕ) (hr : xs.length = r) :
    (xs.map f).sum = ∑ i : Fin r, f (xs[i.val]?.getD 0) := by
  subst r
  conv_lhs => rw [← List.ofFn_get xs, List.map_ofFn, List.sum_ofFn]
  apply sum_congr rfl
  intro i _
  simp [List.getElem?_eq_getElem i.isLt]
set_option maxRecDepth 2500 in
lemma pcLen : lsrArchive.length = 442 := by decide
lemma pcSum (j : ℕ) : ∑ i : Fin 442, (lsrCell i.val j : ℝ) = pcColumn j := by
  unfold pcColumn
  rw [pcSumAux _ _ 442 pcLen, Nat.cast_sum]
  rfl
lemma pcMulSum (j k : ℕ) : (∑ i : Fin 442, (lsrCell i.val j : ℝ)*lsrCell i.val k) =
    pcProd j k := by
  unfold pcProd
  rw [pcSumAux _ _ 442 pcLen, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_mul]; rfl

noncomputable def pcVec (j : ℕ) : lsrV 442 :=
  lsrCenter fun i => (lsrCell i.val j : ℝ)/10000
lemma pcCenter (j k : ℕ) :
    lsrDot (pcVec j) (pcVec k) =
      ((442:ℝ)*pcProd j k - (pcColumn j : ℝ)*pcColumn k) / 44200000000 := by
  unfold lsrDot pcVec lsrCenter
  simp only [← sum_div,pcSum]
  simp_rw [sub_mul,mul_sub,sum_sub_distrib,← mul_sum,← sum_mul]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_div,pcSum]
  simp_rw [div_mul_div_comm,← sum_div,pcMulSum]
  ring

lemma pcNorm (i j : Fin 10) :
    lsrDot (lsrDiab i) (lsrDiab j) =
      lsrDot (pcVec i.val) (pcVec j.val) / (Real.sqrt (lsrLoss (pcVec i.val)) *
        Real.sqrt (lsrLoss (pcVec j.val))) := by
  change lsrDot (lsrScale (Real.sqrt (lsrLoss (pcVec i.val)))⁻¹ (pcVec i.val)) (lsrScale (Real.sqrt (lsrLoss (pcVec j.val)))⁻¹ (pcVec j.val)) = _
  simp only [lsrDot,lsrScale]
  rw [div_eq_mul_inv,mul_inv, mul_comm (∑ _ : Fin 442, _), mul_sum]
  apply sum_congr rfl
  intro x _
  ring

lemma pcBound {x z w a b : ℝ} (hz : 0 < z) (hw : 0 < w) (hx : 0 < x)
    (ha : 0 < a) (hb : 0 < b)
    (hl : a^2*(z*w) < x^2) (hr : x^2 < b^2*(z*w)) :
    a < x/(Real.sqrt z * Real.sqrt w) ∧ x/(Real.sqrt z * Real.sqrt w) < b := by
  have hp : 0 < Real.sqrt z * Real.sqrt w := by positivity
  have h : (Real.sqrt z * Real.sqrt w)^2 = z*w := by
    rw [mul_pow,Real.sq_sqrt hz.le,Real.sq_sqrt hw.le]
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  rw [←h,←mul_pow] at hl hr
  constructor <;> nlinarith [mul_pos ha hp,mul_pos hb hp]

lemma pcGram :
    lsrDot (lsrDiab 4) (lsrDiab 4) = 1 ∧
    lsrDot (lsrDiab 5) (lsrDiab 5) = 1 ∧
    lsrDot (lsrDiab 6) (lsrDiab 6) = 1 ∧
    (89/100 < lsrDot (lsrDiab 4) (lsrDiab 5) ∧ lsrDot (lsrDiab 4) (lsrDiab 5) < 90/100) ∧
    (5/100 < lsrDot (lsrDiab 4) (lsrDiab 6) ∧ lsrDot (lsrDiab 4) (lsrDiab 6) < 6/100) ∧
    (19/100 < -lsrDot (lsrDiab 5) (lsrDiab 6) ∧ -lsrDot (lsrDiab 5) (lsrDiab 6) < 20/100) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := pcData
  simp only [pcNorm,lsrLoss,pcCenter,show (4 : Fin 10).val = 4 from rfl,
    show (5 : Fin 10).val = 5 from rfl,show (6 : Fin 10).val = 6 from rfl,
    h1,h2,h3,h4,h5,h6,h7,h8,h9]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  · rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  · rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  · apply pcBound <;> norm_num
  · apply pcBound <;> norm_num
  · rw [←neg_div,←neg_div]
    apply pcBound <;> norm_num

lemma pcSolve {x z w : ℝ} (hx : 89/100 < x ∧ x < 90/100)
    (hz : 5/100 < z ∧ z < 6/100) (hw : 19/100 < w ∧ w < 20/100) :
    ∃ p q r : ℝ, p < 0 ∧ p+q*x+r*z = 1 ∧ p*x+q-r*w = 1 ∧ p*z-q*w+r = 1 := by
  let D := 1-x^2-z^2-w^2-2*x*z*w
  have h1 : x*z ≤ 90/100*(6/100) := mul_le_mul hx.2.le hz.2.le (by linarith [hz.1]) (by norm_num)
  have h2 : x*z*w ≤ 90/100*(6/100)*(20/100) :=
    mul_le_mul h1 hw.2.le (by linarith [hw.1]) (by norm_num)
  have hD : 0 < D := by
    unfold D
    nlinarith [hx.1,hx.2,hz.1,hz.2,hw.1,hw.2]
  refine ⟨(1+w)*(1-w-x-z)/D, (1-z)*(1+z-x+w)/D, (1-x)*(1+x-z+w)/D,?_,?_,?_,?_⟩
  · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [hw.1])
       (by linarith [hx.1,hz.1,hw.1])) hD
  all_goals field_simp; unfold D; ring

lemma pcViolate : ¬lsrPC lsrDiab := by
  intro h
  obtain ⟨d4,d5,d6,hx,hz,hw⟩ := pcGram
  obtain ⟨p,q,r,hp,h1,h2,h3⟩ := pcSolve hx hz hw
  let g : lsrV 10 := fun j => if j = 4 then p else if j = 5 then q else r
  let A : lsrA 10 := {4,5,6}
  let s : lsrV 10 := fun _ => 1
  have hf : lsrFlip lsrDiab s = lsrDiab := by
    funext j i; simp [lsrFlip,lsrScale,s]
  have hh : lsrFace (lsrFlip lsrDiab s) A g := by
    rw [hf]
    refine ⟨⟨4,by decide⟩,?_⟩
    intro j hj
    rw [lsrDotComm,lsrDotMix]
    simp only [A,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    all_goals
      norm_num [A,g,d4,d5,d6]
      try rw [lsrDotComm (lsrDiab 5) (lsrDiab 4)]
      try rw [lsrDotComm (lsrDiab 6) (lsrDiab 4)]
      try rw [lsrDotComm (lsrDiab 6) (lsrDiab 5)]
      linarith
  have hz := h A s g (by intro j _;simp [s]) hh 4 (by decide)
  exact lt_asymm (show 0 < p from hz) hp

lemma pcFlipDot (X : lsrX n m) (s : lsrV m) (i j : Fin m) :
    lsrDot (lsrFlip X s i) (lsrFlip X s j) = s i * s j * lsrDot (X i) (X j) := by
  unfold lsrFlip
  rw [lsrDotScale,lsrDotComm,lsrDotScale,lsrDotComm,mul_assoc]

lemma pcOrth {X : lsrX n m} (h : lsrDesign X) (o : lsrOrth X) : lsrPC X := by
  intro A s g hs hf j hj
  have he := hf.gram j hj
  rw [lsrDotComm,lsrDotMix,sum_eq_single_of_mem j hj,pcFlipDot] at he
  · have hu : lsrDot (X j) (X j) = 1 := (h.2.1 j).2
    have ht := hs j hj
    rw [hu,←sq,←sq_abs,ht] at he
    linarith
  · intro i _ hi
    rw [pcFlipDot,o i j hi]
    ring

lemma pcTwo : lsrPC lsrTwoX := by
  intro A s g hs h
  have he (j : Fin 2) (hj : j ∈ A) :
      lsrFlip lsrTwoX (lsrSigns s) j = lsrFlip lsrTwoX s j := by
    have hsg : lsrSigns s j = s j := by
      have hp := hs j hj
      rcases le_total 0 (s j) with hl|hl
      · rw [abs_of_nonneg hl] at hp
        norm_num [lsrSigns,lsrSign,hp]
      · rw [abs_of_nonpos hl] at hp
        have hn : s j = -1 := by linarith
        norm_num [lsrSigns,lsrSign,hn]
    simp only [lsrFlip,hsg]
  apply lsrTwoPositive lsrTwoFull (c:=s)
  refine ⟨h.ne,?_⟩
  intro j hj
  rw [he j hj,←h.gram j hj]
  congr 1
  funext i
  apply sum_congr rfl
  intro k hk
  rw [he k hk]

theorem prove_claim_63 : claim_63 := by
  refine ⟨fun _ _ _ h o => pcOrth h o,⟨6,2,lsrTwoX,lsrTwoFull,?_,pcTwo⟩,pcViolate⟩
  intro h
  have hn := h 0 1 (by decide)
  norm_num [lsrDot,lsrTwoX,Fin.sum_univ_succ] at hn

-- Section 5, Lemma 8, (5.28) and (5.29) over all solutions of (1.5).
def claim_12 : Prop :=
  ∀ (n m : ℕ) (X : LX n m) (y : LV n) (b : LV m) (t C : ℝ),
    lrDesign X → lrCentered y → lrLasso X y t b →
    lrMax (lrC X y (lrFit X b)) C →
    (∀ j, b j ≠ 0 → lrC X y (lrFit X b) j = C * lrSign (b j)) ∧
    (∀ j, b j ≠ 0 → lrSign (b j) = lrSign (lrC X y (lrFit X b) j))

theorem refute_claim_12 : ¬ claim_12 := by
  intro h
  let w : LV 2 := ![2, 1]
  have hw : lrLasso lrX lrY 3 w := by
    constructor
    · norm_num [w, lrT, Fin.sum_univ_succ]
    · intro z _
      rw [lrLossX, lrLossX]
      norm_num [w]
      positivity
  have hc : lrC lrX lrY (lrFit lrX w) = 0 := by
    funext j
    fin_cases j <;> norm_num [w, lrC, lrFit, lrDot, lrX, lrY, Fin.sum_univ_succ]
  have hm : lrMax (lrC lrX lrY (lrFit lrX w)) 0 := by
    rw [hc]
    exact ⟨fun _ => by simp, ⟨0, by simp⟩⟩
  have hn := (h 4 2 lrX lrY w 3 0 lrXDesign lrYcenter hw hm).2 0 (by norm_num [w])
  rw [hc] at hn
  norm_num [lrSign,w] at hn

def lrLemma8BelowOls : Prop :=
  ∀ (n m : ℕ) (X : LX n m) (y : LV n) (b w : LV m) (t C : ℝ),
    lrDesign X → lrCentered y → lrOLS X y univ w → t ∈ Set.Ico (0:ℝ) (lrT w) → lrLasso X y t b → lrMax (lrC X y (lrFit X b)) C →
    (∀ j, b j ≠ 0 → lrC X y (lrFit X b) j = C * lrSign (b j)) ∧
    (∀ j, b j ≠ 0 → lrSign (b j) = lrSign (lrC X y (lrFit X b) j))
theorem lrLemma8BelowOls_proof : lrLemma8BelowOls := by
  intro n m X y b w t C hx _ hw ht hb hm
  have hC := lrBelowOLS hx hb hw ht.2 hm
  have he (j : Fin m) (hj : b j ≠ 0) :
      lrC X y (lrFit X b) j = C * lrSign (b j) := by
    have eq := lrKKT hb hm j
    apply mul_right_cancel₀ hj
    rw [eq,mul_assoc]
    rcases lt_or_gt_of_ne hj with hl|hl
    · simp [lrSign,hl,not_lt.mpr hl.le,abs_of_neg hl]
    · simp [lrSign,hl,abs_of_pos hl]
  refine ⟨he,?_⟩
  intro j hj
  rw [he j hj]
  rcases lt_or_gt_of_ne hj with hl|hl
  · simp [lrSign,hl,not_lt.mpr hl.le,hC,not_lt.mpr hC.le]
  · simp [lrSign,hl,hC]

def claim_30 : Prop :=
  ∀ (n m k : ℕ) (X : LX n m) (y μ : LV n) (I : Finset (Fin m)) (s z : LV m)
    (C a : ℝ), lrDesign X → lrCentered y → k < m → lrAt X y k μ →
    lrCurrent X y μ I s z C a →
    ∀ g : ℝ, 0 < g →
    let u := lrDir X s z a
    (∀ j, lrC X y (lrPlus μ g u) j = lrC X y μ j - g*lrDot (X j) u) ∧
    (g ≤ C/a → ∀ j ∈ I, |lrC X y (lrPlus μ g u) j| = C - g*a)
theorem prove_claim_30 : claim_30 := by
  intro n m k X y μ I s z C a _ _ _ _ h g _ u
  exact ⟨lrLineC X y μ u g,fun hg _ hj => lrAbsC h hj hg⟩

noncomputable def rrOrientation (c : lsrV m) (j : Fin m) : ℝ :=
  if c j < 0 then -1 else 1
noncomputable def rrSum (c d : lsrV m) : ℝ :=
  ∑ j, rrOrientation c j * d j
def lsrNormalizedCurvature74 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (y : lsrV n) (b d : lsrV m)
    (t C : ℝ) (A : lsrA m) (g : lsrV m), lsrDesign X → lsrCen y → lsrKink X y b t C A →
  let c := lsrCorr X (y-lsrFit X b)
  let v := lsrD (lsrSigns c) A g
  let L := rrSum c d
  let K := lsrGauge A g
  (∀ j ∈ A, lsrA10 b c C j) → lsrFace (lsrFlip X (lsrSigns c)) A g →
  (∀ j, b j = 0 → 0 ≤ rrOrientation c j * d j) → 0 < L →
  (lsrSupport d ⊆ A → ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Set.Ioo (0:ℝ) ε,
    let D := lsrL (lsrRay b z d)-lsrL b
    let S := lsrRisk X y (lsrRay b z d)-lsrRisk X y b
    (-2*C*D+K^2*D^2 ≤ S ∧ (d = v → S = -2*C*D+K^2*D^2))) ∧
  ((∃ j ∈ lsrSupport d, ¬lsrA10 b c C j) → -2*C < lsrSder X y b d/L) ∧
  ((∀ j ∈ lsrSupport d, lsrA10 b c C j) → lsrSder X y b d/L = -2*C ∧
    ((¬∃ a : ℝ, ∀ j ∈ A, d j = a*v j) → 2*K < 2*lsrLoss (lsrScale L⁻¹ (lsrFit X d))))
theorem lsrNormalizedCurvature74_refutation : ¬lsrNormalizedCurvature74 := by
  intro h
  let d : lsrV 2 := fun j => if j.val = 0 then 2 else 1
  have hc : lsrCorr lsrTwoX (lsrTwoY-lsrFit lsrTwoX 0) = fun _ => 1 := by
    rw [lsrZeroFit,sub_zero]
    exact funext lsrTwoGram
  have e : lsrFlip lsrTwoX (lsrSigns (fun _ => 1)) = lsrTwoX := by
    ext j i;norm_num [lsrFlip,lsrSigns,lsrSign,lsrScale]
  have hd : rrSum (lsrCorr lsrTwoX (lsrTwoY-lsrFit lsrTwoX 0)) d = 3 := by
    rw [hc]
    norm_num [rrSum,rrOrientation,d,Fin.sum_univ_succ]
  have hs : ∀ i, lsrA10 0 (lsrCorr lsrTwoX (lsrTwoY-lsrFit lsrTwoX 0)) 1 i := by
    rw [hc]
    simp [lsrA10]
  have he := (h 6 2 _ _ _ d _ _ _ lsrDoubleCol lsrTwoFull lsrTwoCen lsrPairKink
    (fun j _ => hs j) (by rw [hc,e];exact lsrTwoFace)
    (by rw [hc];intro j _;fin_cases j <;> norm_num [rrOrientation,d])
    (by rw [hd]; norm_num)).2.2
    (fun j _ => hs j)
  have hn := he.2 (by
    rw [hc]
    rintro ⟨a,ha⟩
    have h0 := ha 0 (mem_univ _)
    have h1 := ha 1 (mem_univ _)
    norm_num [d,lsrScale,lsrD,lsrSigns,lsrSign,lsrW,lsrDoubleCol] at h0 h1
    linarith)
  rw [hd,lsrTwoGauge] at hn
  norm_num [lsrLoss,lsrScale,lsrDot,lsrFit,lsrMix,d,lsrTwoX,Fin.sum_univ_succ] at hn

def rrAdmiss (b c : LV m) (C : ℝ) (I : Finset (Fin m)) (z : LV m) (a : ℝ) :=
  (∀ j, b j ≠ 0 → j ∈ I) ∧
  (∀ j ∈ I, b j = 0 → |c j| = C) ∧
  (∀ j ∈ I, b j = 0 → 0 < a*z j)

def claim_77 : Prop :=
  ∀ (n m : ℕ) (X : LX n m) (y : LV n) (b : ℝ → LV m) (I : Finset (Fin m))
    (L R C : ℝ), lrKnot X y b I L R → lrMax (lrC X y (lrFit X (b L))) C →
    ∀ (s z : LV m) (a : ℝ), lrOrient X y (b L) I s → lrAngle X I s z a →
    ∀ j ∈ I, b L j = 0 → |lrC X y (lrFit X (b L)) j| = C →
      0 < a*z j ∧ lrSign (lrSlope s z a j) = lrSign (lrC X y (lrFit X (b L)) j)
theorem prove_claim_77 : claim_77 := by
  intro n m X y b I L R C hk _ s z a hs ha j hj hz _
  rw [← hs j hj]
  exact lrStartSign hk.1 hs ha hj hz

def claim_78 : Prop :=
  ∀ (n m : ℕ) (X : LX n m) (y : LV n) (b : ℝ → LV m) (I : Finset (Fin m))
    (L R C : ℝ), lrKnot X y b I L R →
    let c := lrC X y (lrFit X (b L))
    let s := fun j => lrSign (c j)
    lrMax c C → ∀ z a, lrAngle X I s z a →
      rrAdmiss (b L) c C I z a ∧
      ∀ J w e, lrAngle X J s w e → rrAdmiss (b L) c C J w e → a ≤ e
theorem prove_claim_78 : claim_78 := by
  intro n m X y b I L R C hk c s hm z a ha
  have hs : lrOrient X y (b L) I s := fun _ _ => rfl
  have hl : L ∈ Set.Ico L R := ⟨le_rfl,hk.1.span⟩
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · obtain ⟨t,h1,h2⟩ := exists_between hk.1.span
    exact fun _ h => lrInitialSupport hk.1 ⟨h1,h2⟩
      (lrOrientSame hk.1 hl ⟨h1.le,h2⟩ hs) ha h
  · exact fun _ hj _ => lrFaceExtreme hk.1 hl hm hj
  · exact fun _ hj hz => (lrStartSign hk.1 hs ha hj hz).1
  · rintro J w e he ⟨h1,h2,h3⟩
    exact auxprove_Display78 n m X y b L R C I J s z w a e hk hm hs ha
      (fun _ _ => rfl) he h1 h2 h3

lemma rrSameDirection {X : LX n m} {I D : Finset (Fin m)}
    {s z w : LV m} {a e : ℝ} (ha : lrAngle X I s z a)
    (he : lrAngle X D s w e) (hsub : I ⊆ D) (hmin : a ≤ e) :
    lrDir X s z a = lrDir X s w e := by
  let u := lrDir X s z a
  let v := lrDir X s w e
  have hprod : a * lrDot u v = e := by
    have h : lrDot u v = ∑ j, a*z j*e := by
      unfold u lrDir
      rw [lrAdj]
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∈ I
      · rw [show lrDot (lrSigned X s j) v = e from lrAngleEq he (hsub hj)]
        rfl
      · simp [lrMul,ha.off j hj]
    rw [h,← sum_mul,← mul_sum,show a*(a*(∑ j,z j)*e) = (a^2*(∑ j,z j))*e by ring,
      ha.scale,one_mul]
  have hd : 1 ≤ lrDot u v := by
    apply le_of_mul_le_mul_left _ ha.pos
    simpa only [hprod,mul_one] using (show a*1 ≤ a*lrDot u v by rw [hprod,mul_one];exact hmin)
  have hu : lrSq u = 1 := lrAngleUnit ha
  have hv : lrSq v = 1 := lrAngleUnit he
  change u = v
  apply sub_eq_zero.mp
  apply lrVanish
  have hn := lrNonneg (u-v)
  unfold lrSq at hu hv hn ⊢
  rw [lrDotSub,lrDotComm (u-v),lrDotComm (u-v),lrDotSub,lrDotSub,lrDotComm v u] at hn ⊢
  linarith

def rrBothNew (X : LX n m) (y : LV n) (b : ℝ → LV m) (L : ℝ)
    (S : Finset (Fin m)) (i j : Fin m) : Prop :=
  L = 0 ∨ ∃ p, 0 ≤ p ∧ p < L ∧ (∀ t ∈ Set.Ico p L, lrLasso X y t (b t)) ∧
    (∀ t ∈ Set.Ioo p L, ∀ k, k ∈ S ↔ b t k ≠ 0) ∧
    (∀ t ∈ Set.Ioo p L, ∃ C, lrMax (lrC X y (lrFit X (b t))) C ∧
      |lrC X y (lrFit X (b t)) i| < C ∧ |lrC X y (lrFit X (b t)) j| < C)

lemma rrChange {X : LX n m} {y : LV n} {b : ℝ → LV m}
    {I : Finset (Fin m)} {L R : ℝ} {i j : Fin m}
    (hk : lrKnot X y b I L R) (hne : I.Nonempty)
    (hn : rrBothNew X y b L (univ.filter (fun k => b L k ≠ 0)) i j) :
    I ≠ univ.filter (fun k => b L k ≠ 0) := by
  intro h
  by_cases hz : L = 0
  · obtain ⟨k,hk'⟩ := hne
    rw [h] at hk'
    have hp := abs_pos.mpr (mem_filter.mp hk').2
    have he : |b L k| ≤ lrT (b L) :=
      single_le_sum (f:=fun j => |b L j|) (fun j _ => abs_nonneg _) (mem_univ k)
    have hh := (hk.1.feasible L ⟨le_rfl,hk.1.span⟩).1
    linarith
  obtain ⟨p,hp,hpl,hf,hs,_⟩ := hn.resolve_left hz
  have hc := hk.1
  apply hk.2.resolve_left hz
  refine ⟨p,hpl,b,hc.design,hc.cy,hp,hpl.trans hc.span,hc.effective,?_,?_⟩
  · intro t ht
    by_cases htl : t < L
    · exact hf t ⟨ht.1,htl⟩
    · exact hc.feasible t ⟨le_of_not_gt htl,ht.2⟩
  · intro t ht k
    rcases lt_trichotomy t L with htl|htl|htl
    · rw [h]; exact hs t ⟨ht.1,htl⟩ k
    · simp [h,htl]
    · exact hc.support t ⟨htl,ht.2⟩ k

def claim_79 : Prop :=
  ∀ (n m : ℕ) (X : LX n m) (y : LV n) (b : ℝ → LV m) (I : Finset (Fin m))
    (L R C : ℝ) (i j : Fin m), lrKnot X y b I L R →
    let c := lrC X y (lrFit X (b L))
    let s := fun k => lrSign (c k)
    let S := univ.filter (fun k => b L k ≠ 0)
    let D := S ∪ {i,j}
    lrMax c C → i ≠ j → univ.filter (fun k => b L k = 0 ∧ |c k| = C) = {i,j} →
    rrBothNew X y b L S i j →
    ∀ z a w e, lrAngle X I s z a → lrAngle X D s w e →
    (rrAdmiss (b L) c C D w e → I = D) ∧ (¬rrAdmiss (b L) c C D w e →
    (I = insert i S ∨ I = insert j S) ∧ rrAdmiss (b L) c C I z a ∧
    ∀ J q r, (J = insert i S ∨ J = insert j S) → lrAngle X J s q r →
      rrAdmiss (b L) c C J q r → a ≤ r)
theorem prove_claim_79 : claim_79 := by
  intro n m X y b I L R C i j hk c s S D hm _ hpair hn z a w e ha he
  have h := prove_claim_78 n m X y b I L R C hk hm z a ha
  have hSI : S ⊆ I := fun k h' => h.1.1 k (mem_filter.mp h').2
  have hID : I ⊆ D := by
    intro k h'
    by_cases hb : b L k = 0
    · apply mem_union_right
      rw [← hpair]
      exact mem_filter.mpr ⟨mem_univ _,hb,h.1.2.1 _ h' hb⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hb⟩)
  constructor
  · intro hp
    have heq := rrSameDirection ha he hID (h.2 D w e he hp)
    have hs : lrSlope s z a = lrSlope s w e := by
      apply lrFitInj hk.1.design
      rw [lrSlopeFit,lrSlopeFit,heq]
    apply Subset.antisymm hID
    intro k hd
    by_contra hi
    have hz : b L k = 0 := not_ne_iff.mp (fun hx => hi (h.1.1 _ hx))
    have hw := hp.2.2 _ hd hz
    have ht := congrFun hs k
    simp only [lrSlope,ha.off k hi,mul_zero] at ht
    rcases he.signs k hd with hl|hl <;> rw [hl] at ht <;> linarith
  · intro hp
    have hne : I ≠ S := rrChange hk ha.nonempty hn
    have hnd : I ≠ D := by
      intro h'
      rw [←h'] at he hp
      exact hp (prove_claim_78 n m X y b I L R C hk hm w e he).1
    refine ⟨?_,h.1,fun J q r _ => h.2 J q r⟩
    have hmem (k : Fin m) (hk' : k ∈ I) : k ∈ S ∨ k = i ∨ k = j := by
      simpa only [D,mem_union,mem_insert,mem_singleton] using hID hk'
    by_cases hi : i ∈ I
    · have hj : j ∉ I := by
        intro hj
        apply hnd
        exact Subset.antisymm hID (by intro k h';simp only [D,mem_union,mem_insert,mem_singleton] at h';rcases h' with h'|rfl|rfl
                                      · exact hSI h'
                                      · exact hi
                                      · exact hj)
      left
      ext k
      simp only [mem_insert]
      exact ⟨fun h' => (hmem k h').elim Or.inr (fun h'' =>
        Or.inl (h''.resolve_right (fun he' => hj (he' ▸ h')))),
        fun h' => h'.elim (fun e' => e'.symm ▸ hi) (fun a' => hSI a')⟩
    · have hj : j ∈ I := by
        by_contra hj
        apply hne
        apply Subset.antisymm _ hSI
        intro k h'
        exact (hmem k h').resolve_right (fun h'' =>
          h''.elim (fun e' => hi (e' ▸ h')) (fun e' => hj (e' ▸ h')))
      right
      ext k
      simp only [mem_insert]
      exact ⟨fun h' => (hmem k h').elim Or.inr (fun h'' =>
        Or.inl (h''.resolve_left (fun he' => hi (he' ▸ h')))),
        fun h' => h'.elim (fun e' => e'.symm ▸ hj) (fun a' => hSI a')⟩

lemma rrGramEnter {Y : lsrX n m} {I : lsrA m} {p q : lsrV m} {j : Fin m}
    (hj : j ∉ I) (h : lsrFace Y (insert j I) q)
    (hp : ∀ i ∈ I, lsrDot (Y i) (lsrMix Y I p) = 1)
    (hd : lsrDot (Y j) (lsrMix Y I p) < 1) : 0 < q j := by
  let w := lsrMix Y (insert j I) q - lsrMix Y I p
  have h0 (i : Fin m) (hi : i ∈ I) : lsrDot (Y i) w = 0 := by
    unfold w
    rw [lsrDotSub,h.gram _ (mem_insert_of_mem hi),hp _ hi,sub_self]
  have h1 : 0 < lsrDot (Y j) w := by
    unfold w
    rw [lsrDotSub,h.gram _ (mem_insert_self _ _)]
    exact sub_pos.mpr hd
  have hw : 0 < lsrLoss w := by
    apply lt_of_le_of_ne (lsrZero w)
    intro e
    rw [lsrLossZero _ e.symm] at h1
    simp [lsrDot] at h1
  have he : lsrLoss w = q j * lsrDot (Y j) w := by
    change lsrDot (lsrMix Y (insert j I) q - lsrMix Y I p) w = _
    rw [lsrDotSubL,lsrDotMix,lsrDotMix,sum_insert hj,
        sum_eq_zero (f:=fun i => q i * lsrDot (Y i) w) (fun i hi => by simp [h0 i hi]),
        sum_eq_zero (f:=fun i => p i * lsrDot (Y i) w) (fun i hi => by simp [h0 i hi])]
    ring
  exact pos_of_mul_pos_left (he ▸ hw) h1.le

def rrOrdTrace (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) : Prop :=
  lsrPrefix lsrMode.ordinary X y P ∧
  (∀ k, k < P.L → P.A k = lsrActive (lsrCC X y P k) (P.C k)) ∧
  (∀ k, k+1 < P.L →
    P.A k ⊆ P.A (k+1) ∧
    (∀ i ∈ P.A k, lsrSigns (lsrCC X y P k) i = lsrSigns (lsrCC X y P (k+1)) i) ∧
    P.C (k+1) = P.C k - P.t k * lsrGauge (P.A k) (P.g k))

lemma rrOutsideZero {X : lsrX n m} {y : lsrV n} {P : lsrTrack n m}
    (h : rrOrdTrace X y P) {k : ℕ} (hk : k < P.L) {j : Fin m} (hj : j ∉ P.A k) :
    P.b (k+1) j = 0 := by
  induction k with
  | zero =>
    have he : P.B 0 = P.A 0 := (h.1.2.2 0 hk).1.2.2.2.2
    rw [(h.1.2.2 0 hk).2.2.1]
    simp [lsrRay,lsrScale,h.1.1,lsrDrift,lsrD,he,hj]
  | succ k ih =>
    have hi := ih (Nat.lt_of_succ_lt hk) (fun hi => hj ((h.2.2 k hk).1 hi))
    have he : P.B (k+1) = P.A (k+1) := (h.1.2.2 _ hk).1.2.2.2.2
    rw [(h.1.2.2 _ hk).2.2.1]
    simp [lsrRay,lsrScale,hi,lsrDrift,lsrD,he,hj]

lemma rrSignDot (a : ℝ) : lsrSign a * a = |a| := by
  rcases lt_trichotomy a 0 with h|h|h
  · simp [lsrSign,h,abs_of_neg h]
  · simp [h,lsrSign]
  · simp [lsrSign,h,not_lt.mpr h.le,abs_of_pos h]

lemma rrEntering {X : lsrX n m} {y : lsrV n} {P : lsrTrack n m}
    (h : rrOrdTrace X y P) {k : ℕ} (hk : k+1 < P.L)
    {j : Fin m} (hj : j ∉ P.A k) (hnew : P.A (k+1) = insert j (P.A k)) :
    0 < P.g (k+1) j := by
  let I := P.A k
  let Y := lsrFlip X (lsrSigns (lsrCC X y P (k+1)))
  let Z := lsrFlip X (lsrSigns (lsrCC X y P k))
  let p := P.g k
  let s := lsrSign (lsrCC X y P (k+1) j)
  let a := lsrGauge I p
  have ho := h.1.2.2 k (Nat.lt_of_succ_lt hk)
  have hn := h.1.2.2 (k+1) hk
  have he : P.B k = I := ho.1.2.2.2.2
  have hf : P.B (k+1) = P.A (k+1) := hn.1.2.2.2.2
  have ham : lsrFace Z I p := by rw [← he]; exact ho.1.2.2.2.1
  have ha : lsrFace Y (insert j (P.A k)) (P.g (k+1)) := by
    rw [←hnew,←hf]; exact hn.1.2.2.2.1
  have hfix (i : Fin m) (hi : i ∈ I) : Z i = Y i := by
    unfold Z Y lsrFlip
    rw [(h.2.2 _ hk).2.1 _ hi]
  have hmix : lsrMix Z I p = lsrMix Y I p := by
    funext i
    exact sum_congr rfl fun l hl => by rw [hfix l hl]
  apply rrGramEnter (p:=p) hj ha
  · intro i hi
    rw [← hmix,←hfix i hi]; exact ham.gram i hi
  have hhead : |lsrCC X y P (k+1) j| = P.C (k+1) := by
    have ht : j ∈ P.A (k+1) := hnew.symm ▸ mem_insert_self _ _
    rw [h.2.1 _ hk] at ht
    exact (mem_filter.mp ht).2
  have htail : |lsrCC X y P k j| < P.C k := by
    apply lt_of_le_of_ne (ho.1.2.1.1 j)
    intro hz
    apply hj
    rw [h.2.1 _ (Nat.lt_of_succ_lt hk)]
    exact mem_filter.mpr ⟨mem_univ _,hz⟩
  have hs : |s| = 1 := lsrFaceSign ha (mem_insert_self _ _)
  have hleft : s * lsrCC X y P k j < P.C k := by
    apply (le_abs_self _).trans_lt
    rw [abs_mul,hs,one_mul]; exact htail
  have hstep : lsrFit X (lsrDrift X y P k) = lsrScale a (lsrMix Y I p) := by
    rw [lsrDrift,lsrFitD,he,lsrDir,lsrW,lsrMixScale,←hmix]
  have hc : lsrCC X y P (k+1) j =
      lsrCC X y P k j - P.t k * (a*lsrDot (X j) (lsrMix Y I p)) := by
    unfold lsrCC lsrCorr
    rw [ho.2.2.1,lsrFitRay,hstep,lsrRay,← sub_sub,lsrDotSub,lsrDotScaleR,lsrDotScaleR]
  have hd : s * lsrCC X y P (k+1) j = P.C k - P.t k*a :=
    (rrSignDot _).trans (hhead.trans (h.2.2 _ hk).2.2)
  rw [hc] at hd
  change lsrDot (lsrScale s (X j)) _ < 1
  rw [lsrDotScale]
  have hm : 0 < P.t k*a := mul_pos ho.2.1 (lsrGaugePos ham)
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith

def claim_8 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m),
  lsrDesign X → lsrCen y → rrOrdTrace X y P → ∀ k, k < P.L →
  let last := if k = 0 then ∅ else P.A (k-1)
  ∀ j, j ∉ last → P.A k = insert j last →
  let c := lsrCC X y P k j
  let signed := lsrSign c * c
  lsrSign (lsrW (P.A k) (P.g k) j) = lsrSign signed ∧
    lsrSign (P.b (k+1) j) = lsrSign c
theorem prove_claim_8 : claim_8 := by
  intro n m X y P _ _ h k hk last j hj hnew c signed
  have ht := h.1.2.2 _ hk
  have he : P.B k = P.A k := ht.1.2.2.2.2
  have ha := ht.1.2.2.2.1
  rw [he] at ha
  have hj' : j ∈ P.A k := hnew.symm ▸ mem_insert_self _ _
  have hc : 0 < |c| := by rw [(mem_filter.mp (ht.1.2.2.1 hj')).2];exact ht.1.1
  have hpair : 0 < P.g k j ∧ P.b k j = 0 := by
    cases k with
    | zero =>
      change P.A 0 = insert j ∅ at hnew
      rw [hnew] at ha
      refine ⟨rrGramEnter (p:=0) (notMem_empty _) ha (by simp) ?_,by simp [h.1.1]⟩
      simp [lsrDot,lsrMix]
    | succ k =>
      have hj0 : j ∉ P.A k := by simpa [last] using hj
      have hf : P.A (k+1) = insert j (P.A k) := by simpa [last] using hnew
      exact ⟨rrEntering h hk hj0 hf,rrOutsideZero h (Nat.lt_of_succ_lt hk) hj0⟩
  have hp : 0 < lsrW (P.A k) (P.g k) j := mul_pos (lsrGaugePos ha) hpair.1
  have hs : 0 < signed := by unfold signed;rw [rrSignDot];exact hc
  constructor
  · simp [lsrSign,hp,hs,not_lt.mpr hp.le,not_lt.mpr hs.le]
  have hstep : P.b (k+1) j = (P.t k*lsrW (P.A k) (P.g k) j)*lsrSign c := by
    rw [ht.2.2.1]
    simp only [lsrRay,Pi.add_apply,lsrScale,hpair.2,zero_add,lsrDrift,lsrD,he,if_pos hj',lsrSigns]
    unfold c
    ring
  rw [hstep]
  have hp' := mul_pos ht.2.1 hp
  rcases lt_or_gt_of_ne (abs_pos.mp hc) with hl|hl
  · simp [lsrSign,hl,hp']
  · simp [lsrSign,hl,hp',not_lt.mpr hl.le,not_lt.mpr hp'.le]

lemma rrFirstHit {X : lsrX n m} {y : lsrV n} {P : lsrTrack n m} {k : ℕ}
    (ht : 0 < P.t k) (he : P.B k = P.A k)
    (hb : P.b (k+1) = lsrRay (P.b k) (P.t k) (lsrDrift X y P k))
    (ha : P.A k = lsrActive (lsrCC X y P k) (P.C k))
    (hs : lsrSup (lsrCC X y P k) (P.C k))
    (hp : lsrSup (lsrCC X y P (k+1)) (P.C (k+1)))
    (hd : P.C (k+1) = P.C k - P.t k*lsrGauge (P.A k) (P.g k))
    (hn : P.A k = univ ∨ ∃ i, i ∉ P.A k ∧ lsrCC X y P (k+1) i = P.C (k+1))
    (hf : P.A k = univ → P.t k = P.C k/lsrGauge (P.A k) (P.g k)) :
    lsrNext X (lsrCC X y P k) (P.B k) (P.C k) (P.g k) (P.t k) := by
  rw [he]
  let c := lsrCC X y P k
  let u := lsrStepDir X c (P.A k) (P.g k)
  let a := lsrGauge (P.A k) (P.g k)
  have hc (j) : lsrCC X y P (k+1) j = c j - P.t k * lsrDot (X j) u := by
    unfold lsrCC lsrCorr
    rw [hb,lsrFitRay,lsrDrift,lsrFitD,he,lsrRay,←sub_sub,lsrDotSub,lsrDotScaleR]
    rfl
  have hi (i) (h : i ∉ P.A k) : |c i| < P.C k :=
    lt_of_le_of_ne (hs.1 i) (fun hz => h (ha.symm ▸ mem_filter.mpr ⟨mem_univ _,hz⟩))
  rcases hn with h|⟨i,hi',hv⟩
  · right
    exact ⟨fun j _ h' => h'.1 (h.symm ▸ mem_univ j),hf h⟩
  left
  constructor
  · refine ⟨i,hi',ht,1,by norm_num,?_⟩
    change a - 1*lsrDot (X i) u ≠ 0 ∧ P.t k = (P.C k-1*c i)/(a-1*lsrDot (X i) u)
    rw [hc,hd] at hv
    have hl := (abs_lt.mp (hi i hi')).2
    have heq : P.t k*(a-1*lsrDot (X i) u) = P.C k-1*c i := by unfold a;linarith
    have hd' : a-1*lsrDot (X i) u ≠ 0 := by
      intro e;rw [e,mul_zero] at heq;linarith
    exact ⟨hd',(eq_div_iff hd').mpr heq⟩
  · rintro j z ⟨hj,hz,s,hs',hd',hze⟩
    let d := a - s*lsrDot (X j) u
    have hv : z*d = P.C k-s*c j := (eq_div_iff hd').mp hze
    have hs0 (x : ℝ) : s*x ≤ |x| := by simpa [abs_mul,hs'] using le_abs_self (s*x)
    have hl := (hs0 (c j)).trans_lt (hi j hj)
    have hpos : 0 < d := pos_of_mul_pos_right (by rw [hv];linarith : 0 < z*d) hz.le
    have hu := (hs0 _).trans (hp.1 j)
    rw [hc,hd] at hu
    apply le_of_mul_le_mul_right _ hpos
    rw [hv]
    unfold d a
    linarith

noncomputable def rrX : lsrX 8 4 := fun j i =>
  if j = 0 then
    if i = 0 then 2/3 else if i = 3 then -2/3 else
    if i = 4 ∨ i = 5 then 1/6 else if i = 6 ∨ i = 7 then -1/6 else 0
  else if j = 1 then
    if i = 0 ∨ i = 1 then 1/2 else if i = 2 ∨ i = 3 then -1/2 else 0
  else if j = 2 then
    if i = 0 ∨ i = 2 then 1/2 else if i = 1 ∨ i = 3 then -1/2 else 0
  else
    if i = 4 ∨ i = 6 then 1/2 else if i = 5 ∨ i = 7 then -1/2 else 0
noncomputable def rrY : lsrV 8 := fun i =>
  if i = 0 then 11/2 else if i = 1 then 1/2 else if i = 2 then -1/2 else
  if i = 3 then -11/2 else if i = 5 then -1 else if i = 6 then 1 else 0
def rrA (k : ℕ) : lsrA 4 :=
  if k = 0 then {0} else if k = 1 then {0,1} else if k = 2 then {0,1,2} else univ
noncomputable def rrB (k : ℕ) : lsrV 4 := fun j =>
  if k = 0 then 0 else if k = 1 then (if j = 0 then 3 else 0)
  else if k = 2 then (if j = 0 then 4 else if j = 1 then 1 else 0)
  else if k = 3 then (if j = 1 then 5 else if j = 2 then 4 else 0)
  else if j = 0 then -3 else if j = 1 then 8 else if j = 2 then 7 else 1
noncomputable def rrG (k : ℕ) : lsrV 4 := fun j =>
  if k = 0 then 1 else if k = 1 then 3/5 else
  if j = 0 then -3 else if j = 3 then 1 else 3
noncomputable def rrC (k : ℕ) : ℝ :=
  if k = 0 then 7 else if k = 1 then 4 else if k = 2 then 7/3 else if k = 3 then 1 else 0
noncomputable def rrCorr (k : ℕ) : lsrV 4 := fun j =>
  if k = 0 then (if j = 0 then 7 else if j = 1 then 6 else if j = 2 then 5 else 1)
  else if k = 1 then (if j = 2 then 3 else if j = 3 then 1 else 4)
  else if k = 2 then (if j = 3 then 1 else 7/3)
  else if k = 3 then 1 else 0
noncomputable def rrT (k : ℕ) := (rrC k-rrC (k+1))/lsrGauge (rrA k) (rrG k)
noncomputable def rrP : lsrTrack 8 4 := ⟨4,rrB,rrA,rrA,rrC,rrG,rrT⟩
set_option maxHeartbeats 4000000 in
lemma rrFull : lsrDesign rrX := by
  refine ⟨by decide,?_,lsrFullFit ?_⟩
  · intro j
    fin_cases j <;> norm_num [lsrCen,lsrLoss,lsrDot,rrX,Fin.sum_univ_succ]
  · intro p q he
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    have h4 := congrFun he 4
    have h5 := congrFun he 5
    norm_num [lsrFit,lsrMix,rrX,Fin.sum_univ_succ] at h0 h1 h4 h5
    funext j
    fin_cases j <;> norm_num <;> linarith
set_option maxHeartbeats 8000000 in
lemma rrCC (k : ℕ) (hk : k ≤ 4) : lsrCC rrX rrY rrP k = rrCorr k := by
  funext j
  have ht : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases ht with rfl|rfl|rfl|rfl|rfl <;> fin_cases j <;>
    norm_num [lsrCC,lsrCorr,lsrDot,rrP,rrX,rrY,rrB,lsrFit,lsrMix,rrCorr,Fin.sum_univ_succ]
set_option maxHeartbeats 8000000 in
lemma rrFace (k : ℕ) (hk : k < 4) : lsrFace rrX (rrA k) (rrG k) := by
  have ht : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  refine ⟨⟨0,by rcases ht with rfl|rfl|rfl|rfl <;> decide⟩,?_⟩
  intro j hj
  rcases ht with rfl|rfl|rfl|rfl <;> fin_cases j <;> norm_num [rrA] at hj <;>
    norm_num [rrA,rrG,rrX,lsrDot,lsrMix,Fin.sum_univ_succ]
lemma rrActive (k : ℕ) (hk : k ≤ 4) :
    lsrSup (lsrCC rrX rrY rrP k) (rrP.C k) ∧
    rrP.A k = lsrActive (lsrCC rrX rrY rrP k) (rrP.C k) := by
  rw [rrCC k hk]
  have ht : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  refine ⟨⟨?_,⟨0,?_⟩⟩,?_⟩
  · intro j
    rcases ht with rfl|rfl|rfl|rfl|rfl <;> fin_cases j <;> norm_num [rrCorr,rrP,rrC]
  · rcases ht with rfl|rfl|rfl|rfl|rfl <;> norm_num [rrCorr,rrP,rrC]
  · ext j
    rcases ht with rfl|rfl|rfl|rfl|rfl <;> fin_cases j <;> norm_num [lsrActive,rrA,rrCorr,rrP,rrC]

lemma rrPos (k : ℕ) (hk : k < 4) (j : Fin 4) :
    lsrSigns (lsrCC rrX rrY rrP k) j = 1 := by
  rw [rrCC k hk.le]
  have ht : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases ht with rfl|rfl|rfl|rfl <;> fin_cases j <;>
    norm_num [lsrSigns,lsrSign,rrCorr]
lemma rrRun : lsrRun lsrMode.ordinary rrX rrY rrP := by
  refine ⟨⟨?_,⟨rrP.C 0,rrActive 0 (by decide)⟩,?_⟩,?_⟩
  · funext j; simp [rrP,rrB]
  · intro k hk
    change k < 4 at hk
    have h := rrFace k hk
    have h₀ := rrActive k hk.le
    have h₁ := rrActive (k+1) hk
    have hen : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    have hp : 0 < rrP.C k := by rcases hen with rfl|rfl|rfl|rfl <;> norm_num [rrP,rrC]
    have hz : 0 < rrC k-rrC (k+1) := by rcases hen with rfl|rfl|rfl|rfl <;> norm_num [rrC]
    have ht : 0 < rrP.t k := div_pos hz (lsrGaugePos h)
    have hh : rrP.t k*lsrGauge (rrA k) (rrG k) = rrC k-rrC (k+1) :=
      div_mul_cancel₀ _ (lsrGaugePos h).ne'
    have hd : rrP.C (k+1) = rrP.C k-rrP.t k*lsrGauge (rrP.A k) (rrP.g k) := by
      change rrC (k+1) = rrC k-rrP.t k*lsrGauge (rrA k) (rrG k)
      rw [hh]; ring
    have hf : lsrFlip rrX (lsrSigns (lsrCC rrX rrY rrP k)) = rrX := by
      ext j i
      simp [lsrFlip,lsrScale,rrPos k hk]
    have hb : rrP.b (k+1) = lsrRay (rrP.b k) (rrP.t k) (lsrDrift rrX rrY rrP k) := by
      funext j
      change rrB (k+1) j = rrB k j + rrP.t k *
        lsrD (lsrSigns (lsrCC rrX rrY rrP k)) (rrA k) (rrG k) j
      simp only [lsrD,rrPos k hk,one_mul,lsrW,lsrScale]
      split_ifs with hi
      · rw [←mul_assoc,hh]
        rcases hen with rfl|rfl|rfl|rfl <;> fin_cases j <;> norm_num [rrA] at hi <;> norm_num [rrA,rrB,rrC,rrG]
      · rcases hen with rfl|rfl|rfl|rfl <;> fin_cases j <;> norm_num [rrA] at hi <;> norm_num [rrA,rrB]
    refine ⟨⟨hp,h₀.1,h₀.2.subset,?_,rfl⟩,ht,hb,rrP.t k,?_,
      Or.inl ⟨rfl,by simp,rrP.C (k+1),h₁⟩⟩
    · rw [hf]; exact h
    · apply rrFirstHit ht rfl hb h₀.2 h₀.1 h₁.1 hd
      · rw [rrCC _ hk]
        rcases hen with rfl|rfl|rfl|rfl
        · exact Or.inr ⟨1,by decide,by norm_num [rrP,rrCorr,rrC]⟩
        · exact Or.inr ⟨2,by decide,by norm_num [rrP,rrCorr,rrC]⟩
        · exact Or.inr ⟨3,by decide,by norm_num [rrP,rrCorr,rrC]⟩
        · exact Or.inl rfl
      · intro hu
        rcases hen with rfl|rfl|rfl|rfl
        · exact ((by decide : rrP.A 0 ≠ univ) hu).elim
        · exact ((by decide : rrP.A 1 ≠ univ) hu).elim
        · exact ((by decide : rrP.A 2 ≠ univ) hu).elim
        · norm_num [rrP,rrT,rrC]
  · intro j
    change lsrCC rrX rrY rrP 4 j = 0
    rw [rrCC _ le_rfl]; simp [rrCorr]

def rrSingleEntry (P : lsrTrack n m) :=
  (P.L = 0 ∨ (P.A 0).card = 1) ∧
  ∀ k, k+1 < P.L → ∃ j, j ∉ P.A k ∧ P.A (k+1) = insert j (P.A k)
def claim_27 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m),
  lsrDesign X → lsrCen y → lsrRun lsrMode.ordinary X y P → rrSingleEntry P →
  ∀ k, k < P.L → (P.A k).card = k+1 ∧ (lsrSupport (P.b (k+1))).card = k+1
theorem refute_claim_27 : ¬claim_27 := by
  intro h
  have h1 : rrSingleEntry rrP := by
    refine ⟨Or.inr (by decide),?_⟩
    intro k hk
    change k+1 < 4 at hk
    have hen : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hen with rfl|rfl|rfl
    · exact ⟨1,by decide,by decide⟩
    · exact ⟨2,by decide,by decide⟩
    · exact ⟨3,by decide,by decide⟩
  have hy : lsrCen rrY := by norm_num [lsrCen,rrY,Fin.sum_univ_succ]
  have hc := (h 8 4 rrX rrY rrP rrFull hy rrRun h1 2 (by decide)).2
  have hs : lsrSupport (rrP.b (2+1)) = {1,2} := by
    ext j
    fin_cases j <;> norm_num [lsrSupport,rrP,rrB]
  rw [hs] at hc
  exact (by decide : ({1,2} : Finset (Fin 4)).card ≠ 2+1) hc

def rrPlusPost (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) :=
  (P.L = 0 ∨ (P.A 0).card = 1) ∧
  (∀ k, k < P.L →
    let c := lsrCC X y P k
    (univ.filter (fun j => P.b k j = 0 ∧ c j = P.C k)).card = 1) ∧
  (∀ k, k < P.L →
    let E := (P.A (k+1) \ P.A k) ∪
      univ.filter (fun j => lsrCross (P.b k) (lsrPlusD P k) j (P.t k))
    E.card ≤ 1)
noncomputable def rrPlusP : lsrTrack 6 2 :=
  ⟨1,fun k => if k = 0 then 0 else fun j => if j.val = 0 then 4/3 else 0,
    fun k => if k = 0 then {0} else univ,fun _ => {0},fun _ => 1,fun _ _ => 1,fun _ => 4/3⟩
lemma rrPlusExample :
    lsrPlusRun lsrTwoX lsrPosY rrPlusP ∧ rrPlusPost lsrTwoX lsrPosY rrPlusP := by
  have hc : lsrCC lsrTwoX lsrPosY rrPlusP 0 = lsrPosC := by
    rw [lsrCC,show rrPlusP.b 0 = 0 from rfl,lsrZeroFit,sub_zero,lsrPosCorr]
  have hd : lsrCC lsrTwoX lsrPosY rrPlusP 1 = fun _ => -1/3 := by
    funext j
    fin_cases j <;> norm_num [lsrCC,lsrCorr,lsrDot,lsrFit,lsrMix,lsrTwoX,rrPlusP,lsrPosY,Fin.sum_univ_succ]
  have he : lsrFace lsrTwoX {0} (fun _ => 1) := by
    refine ⟨singleton_nonempty _,?_⟩
    intro j hj
    rw [mem_singleton.mp hj]
    norm_num [lsrTwoX,lsrMix,lsrDot,Fin.sum_univ_succ]
  have hx (j : Fin 2) (u : ℝ) : ¬lsrCross (rrPlusP.b 0) (lsrPlusD rrPlusP 0) j u := by
    rintro ⟨_,hu,hp⟩
    simp [lsrBreak,rrPlusP] at hu
    linarith
  constructor
  · refine ⟨rfl,?_,?_,?_⟩
    · rw [hc]
      intro j
      rw [show rrPlusP.A 0 = {0} from rfl]
      fin_cases j
      · exact iff_of_true (by decide) (by intro i;fin_cases i <;> norm_num [lsrPosC])
      · exact iff_of_false (by decide) (by intro h;have ht := h 0;norm_num [lsrPosC] at ht)
    · intro j
      change lsrCC lsrTwoX lsrPosY rrPlusP 1 j ≤ 0
      rw [hd];norm_num
    intro k hk
    change k < 1 at hk
    obtain rfl : k = 0 := by omega
    dsimp only
    rw [hc]
    refine ⟨one_pos,?_,?_,he,by norm_num [rrPlusP],?_,4/3,?_,Or.inl ⟨rfl,?_,?_⟩⟩
    · intro j;fin_cases j <;> norm_num [rrPlusP,lsrPosC]
    · intro j hj
      change j ∈ ({0} : Finset (Fin 2)) at hj
      rw [mem_singleton.mp hj];rfl
    · funext j;fin_cases j <;> norm_num [rrPlusP,lsrPlusD,lsrD,lsrW,lsrScale,lsrRay,lsrGauge]
    · exact Or.inl ⟨(lsrPositiveSoon he _).mpr rfl,fun _ hz => le_of_eq ((lsrPositiveSoon he _).mp hz).symm⟩
    · exact fun j u hu => False.elim (hx j u hu)
    · rw [hd];simp [lsrPlusA,rrPlusP]
  · refine ⟨Or.inr (by decide),?_,?_⟩
    · intro k hk
      change k < 1 at hk
      obtain rfl : k = 0 := by omega
      dsimp only
      rw [hc]
      have hh : univ.filter (fun j => rrPlusP.b 0 j = 0 ∧ lsrPosC j = rrPlusP.C 0) = {0} := by
        ext j;fin_cases j <;> norm_num [rrPlusP,lsrPosC]
      rw [hh];simp
    · intro k hk
      change k < 1 at hk
      obtain rfl : k = 0 := by omega
      dsimp only
      rw [filter_eq_empty_iff.mpr (fun j _ => hx j _),union_empty]
      decide
def claim_49 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (y : lsrV n), lsrDesign X → lsrCen y →
  (∃ Q, lsrPlusRun X y Q ∧ rrPlusPost X y Q) →
  ∃ P, lsrPlusRun X y P ∧ rrPlusPost X y P ∧
    (∀ t : ℝ, 0 ≤ t → ∃ b, lsrPlusLasso X y t b ∧ lsrPlusAlong P b) ∧
    ∀ b, lsrPlusAlong P b → lsrPlusLasso X y (lsrL b) b
theorem refute_claim_49 : ¬ claim_49 := by
  intro h
  obtain ⟨P,hP,_,_,h'⟩ := h 6 2 lsrTwoX lsrPosY lsrTwoFull lsrPosCen ⟨rrPlusP,rrPlusExample⟩
  obtain ⟨hz,ha,ht,hstep⟩ := hP
  have hc : lsrCC lsrTwoX lsrPosY P 0 = lsrPosC := by
    rw [lsrCC,hz,lsrZeroFit,sub_zero,lsrPosCorr]
  have hn : 0 < P.L := by
    by_contra! he
    have ht' := ht 0
    rw [Nat.eq_zero_of_le_zero he,hc] at ht'
    norm_num [lsrPosC] at ht'
  have hA : P.A 0 = {0} := by
    rw [hc] at ha
    ext j
    rw [ha j]
    fin_cases j
    · refine ⟨fun _ => by decide,?_⟩
      intro _ i
      fin_cases i <;> norm_num [lsrPosC]
    · constructor
      · intro hh
        have hh' := hh 0
        norm_num [lsrPosC] at hh'
      · intro hj
        exact False.elim ((by decide : (1 : Fin 2) ∉ ({0} : lsrA 2)) hj)
  have hk := hstep 0 hn
  dsimp only at hk
  rw [hA,hc,hz] at hk
  obtain ⟨_,_,hmax,hf,_,hb,γ,hg,he⟩ := hk
  have hC : P.C 0 = 1 := (hmax 0 (mem_singleton_self 0)).symm
  rw [hC] at hg
  have hg' : γ = 4/3 := by
    rcases hg with h|h
    · exact (lsrPositiveSoon hf γ).mp h.1
    · exact False.elim (h.1 _ ((lsrPositiveSoon hf (4/3)).mpr rfl))
  have he' : P.t 0 = 4/3 := by
    rcases he with h|⟨_,j,hj,_⟩
    · exact h.1.trans hg'
    · obtain ⟨⟨_,e,ht'⟩,_⟩ := hj
      simp [lsrBreak] at e
      linarith
  let b : lsrV 2 := fun j => if j.val = 0 then 4/3 else 0
  have hbb : lsrRay (P.b 0) (P.t 0) (lsrPlusD P 0) = b := by
    rw [hz,he']
    obtain ⟨h0,hg0,_⟩ := lsrFirstPositive hf
    funext j
    fin_cases j <;> norm_num [b,lsrRay,lsrD,lsrScale,lsrPlusD,lsrW,hA,h0,hg0]
  have hal : lsrPlusAlong P b := Or.inr ⟨0,hn,P.t 0,⟨by rw [he'];norm_num,le_rfl⟩,hbb.symm⟩
  let q : lsrV 2 := fun j => if j.val = 0 then 1 else 0
  have hq := (h' b hal).2.2 q (by intro j;fin_cases j <;> norm_num [q])
    (by norm_num [lsrL,b,q,Fin.sum_univ_succ])
  norm_num [lsrLoss,lsrDot,lsrPosY,lsrFit,lsrMix,lsrTwoX,b,q,Fin.sum_univ_succ] at hq

theorem refute_claim_17 : ¬ claim_17 := by
  intro h
  obtain ⟨G,P,hG⟩ := h 4 1 lsrOne lsrSingle
  obtain ⟨y,hy⟩ := (hG 1 le_rfl).1.2.exists
  have hP := ((hG 1 le_rfl).2.2 y hy).1
  have he (i : ℕ) (hi : i ≤ (P y).L) : (P y).A i = univ := by
    have hs : ∃ C, lsrSup (lsrCC lsrOne y (P y) i) C ∧
        (P y).A i = lsrActive (lsrCC lsrOne y (P y) i) C := by
      cases i with
      | zero => exact hP.1.2.1
      | succ k =>
        obtain ⟨_,_,γ,_,ht⟩ := (hP.1.2.2 k hi).2
        rcases ht with h1|h2
        · exact h1.2.2
        · cases h2.1
    obtain ⟨C,⟨_,j,hj⟩,ha⟩ := hs
    ext l
    rw [ha,show l = j from Subsingleton.elim _ _]
    simp [lsrActive,hj]
  have hg (k : ℕ) : (P y).A (lsrCut (P y) k) = univ :=
    he _ (le_trans (card_filter_le _ _) (card_range _).le)
  have hc := ((hG 1 le_rfl).2.2 y hy).2.2.2.1
  simp [lsrEntry,hg] at hc

def claim_39 : Prop :=
  rqPath lsrMode.lasso lsrDiab lsrResp fun P =>
  rqPath lsrMode.ordinary lsrDiab lsrResp fun Q =>
  rqPath lsrMode.lasso lsrQuad lsrResp fun R =>
  rqPath lsrMode.ordinary lsrQuad lsrResp fun S =>
    P.L = 12 ∧ Q.L = 10 ∧ R.L = 103 ∧ S.L = 64 ∧
    (∀ k, k+1 < P.L → (P.A (k+1) ⊂ P.A k ↔ k = 9)) ∧
    P.A 9 = univ ∧ P.A 10 = univ.erase 6 ∧ P.A 11 = univ ∧
    {v : ℝ × ℝ | ∃ b, lsrAlong lsrDiab lsrResp P b ∧ v = (lsrL b,b 7)} ≠
    {v : ℝ × ℝ | ∃ b, lsrAlong lsrDiab lsrResp Q b ∧ v = (lsrL b,b 7)}
def claim_44 : Prop :=
  (∀ n m (X : lsrX n m) y, lsrDesign X → lsrCen y →
    (rqPath lsrMode.ordinary X y fun P => P.L ≤ m ∧ lsrOLS X y (P.b P.L)) ∧
    (rqPath lsrMode.lasso X y fun P => lsrOLS X y (P.b P.L)) ∧
    (rqPath lsrMode.stage X y fun P => lsrOLS X y (P.b P.L))) ∧
  rqPath lsrMode.stage lsrDiab lsrResp fun P =>
  rqPath lsrMode.stage lsrQuad lsrResp fun Q =>
    P.L = 13 ∧ Q.L = 255 ∧
    ∃ k, k < P.L ∧ P.A k = {2,8,3,6,1,9,4,7} ∧ P.B k = P.A k \ {2,6}
def claim_46 : Prop := lsrPairs.length = 45 ∧ lsrSquares.length = 9 ∧
  10 + lsrPairs.length + lsrSquares.length = 64 ∧
  (∀ j : Fin 10, lsrQuad ⟨j.val,by omega⟩ = lsrDiab j) ∧
  rqPath lsrMode.ordinary lsrDiab lsrResp fun P =>
  rqPath lsrMode.lasso lsrDiab lsrResp fun Q =>
  rqPath lsrMode.stage lsrDiab lsrResp fun R =>
    10 ≤ P.L ∧ 10 ≤ Q.L ∧ 10 ≤ R.L ∧
    let μ := lsrFit lsrDiab (P.b 10)
    let ε := lsrResp - μ
    let d := lsrLoss μ + lsrLoss ε
    μ = lsrFit lsrDiab (Q.b 10) ∧ μ = lsrFit lsrDiab (R.b 10) ∧ 0 < d ∧
      lsrLoss μ / d ∈ Set.Ico (4155/10000 : ℝ) (4165/10000)

def claim_45 : Prop :=
  (∀ n m (X : lsrX n m) y P, lsrDesign X → lsrCen y → rqRun lsrMode.stage X y P →
    (∀ k, k < P.L →
      let c := lsrCC X y P k
      let u := lsrStepDir X c (P.B k) (P.g k)
      lsrFit X (P.b (k+1)) - lsrFit X (P.b k) = lsrScale (P.t k) u ∧
      (∀ j ∈ P.B k, 0 ≤ lsrW (P.B k) (P.g k) j ∧
        lsrSign (P.b (k+1) j-P.b k j) = lsrSign (c j))) ∧
    (∀ i j, i < j → j < P.L → ∀ l,
      (P.b (i+1) l-P.b i l) * (P.b (j+1) l-P.b j l) < 0 →
      (∀ k, i < k → k < j → P.b (k+1) l = P.b k l) →
      i+1 < j ∧ lsrCC X y P i l * lsrCC X y P j l < 0)) ∧
  rqPath lsrMode.stage lsrDiab lsrResp fun P =>
    P.b 8 6 = P.b 9 6 ∧ (P.b 8 6-P.b 7 6)*(P.b 10 6-P.b 9 6) < 0

def claim_72 : Prop := rqPath lsrMode.lasso lsrDiab lsrResp fun P => P.L = 12 ∧
  ∃ b : ℝ → lsrV 10, (∀ t : ℝ, 0 ≤ t → lsrLasso lsrDiab lsrResp t (b t)) ∧
    (∀ k, k ≤ 12 → b (lsrL (P.b k)) = P.b k) ∧
    lsrL (b 1000) = 1000 ∧ lsrSpline lsrDiab lsrResp b (lsrL (P.b 12)) ∧
    ∃ C, lsrSup (lsrCorr lsrDiab (lsrResp-lsrFit lsrDiab (b 1000))) C ∧ 0 < C ∧
      HasDerivAt (fun t => lsrRisk lsrDiab lsrResp (b t)) (-2*C) 1000
def claim_99 : Prop :=
  (∀ (n m : ℕ) (X : lsrX n m) (P : lsrV n → lsrTrack n m)
    (U : Set (lsrV n)), IsOpen U → lsrDesign X →
    (∀ y ∈ U, rqRun lsrMode.ordinary X y (P y)) → ∀ k, k+1 ≤ m →
      (∀ᵐ y ∂((volume : Measure (lsrV n)).restrict U), ¬lsrMultiple P k y) ∧
      (lsrPC X → ∀ y ∈ U, ∀ i j, lsrDouble P k y i j → ContinuousAt (lsrEst X P (k+1)) y)) ∧
  ∃ (n m : ℕ) (X : lsrX n m) (P : lsrV n → lsrTrack n m) (U : Set (lsrV n)),
    IsOpen U ∧ lsrDesign X ∧ (∀ y ∈ U, rqRun lsrMode.ordinary X y (P y)) ∧
    ∃ k y i j, y ∈ U ∧ k+1 ≤ m ∧ lsrDouble P k y i j ∧
      ¬ContinuousAt (lsrEst X P (k+1)) y
def rrXb (X : lsrX n m) (A : lsrA m) (X_b : lsrX n m) :=
  ∀ v, lsrSpans X_b univ v ↔ lsrSpans X A v
def rrXbNormal (X_b : lsrX n m) (z w v : lsrV n) :=
  lsrLoss v = 1 ∧ (∀ j, lsrDot (X_b j) v = 0) ∧ ∃ a : ℝ, 0 < a ∧ w-z = lsrScale a v
def claim_67 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (P : lsrV n → lsrTrack n m),
  lsrDesign X → lsrField X P → ∀ k, 1 ≤ k → k < m → ∀ y,
  let A := lsrEntry P k y
  let B := lsrEntry P (k+1) y
  let u := lsrU X P k y
  let c := lsrCot u (lsrU X P (k+1) y)
  A.card = k → B.card = k+1 → A ⊆ B →
  ∀ X_b, rrXb X A X_b → ∀ z w v Z, lsrProj X A y z → lsrProj X B y w → rrXbNormal X_b z w v → lsrDual X A Z →
  (∀ᶠ t in 𝓝 y, lsrEntry P k t = A ∧
    ∃ z' w', lsrProj X A t z' ∧ lsrProj X (lsrEntry P (k+1) t) t w' ∧ rrXbNormal X_b z' w' v) →
  ∀ᶠ t in 𝓝 y, lsrEst X P k t = lsrEst X P k y + lsrMat (lsrLocalM X A Z c u v) (t-y)

def rqWide (X : lsrX n m) : Prop :=
  2 ≤ n ∧ n < m ∧ lsrWide X ∧ lsrRankCentered X ∧
    ∀ v C, 0 < C → lsrSup (lsrCorr X v) C →
      (lsrActive (lsrCorr X v) C).card ≤ n-1

noncomputable def rqB (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m)
    (k : ℕ) (t : ℝ) := lsrRay (P.b k) t (lsrDrift X y P k)
-- Segment conventions (2.15-16), first joining time (2.13), first
-- crossing (3.5-6) and initial direction in Constraint 3.
def rqBreaks (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) :=
  rqRun lsrMode.lasso X y P ∧ rqSingle X y P ∧
  ∀ k, k < P.L →
    let c := lsrCC X y P k
    (∀ j, j ∉ P.A k → P.b k j = 0) ∧
    (∀ j ∈ P.A k, P.b k j = 0 → 0 < lsrW (P.A k) (P.g k) j) ∧
    ∀ t ∈ Set.Icc (0:ℝ) (P.t k),
      let b := rqB X y P k t
      let c' := lsrCorr X (y-lsrFit X b)
      let C' := P.C k - t * lsrGauge (P.A k) (P.g k)
      lsrSup c' C' ∧
      ∀ j ∈ P.A k, c' j = C' * lsrSign (c j) ∧ 0 ≤ P.b k j * b j

lemma rqMatch (x a b : ℝ) (h : x*a = |a|) (ha : a ≠ 0) (hab : 0 ≤ a*b) :
    x*b = |b| := by
  rcases lt_or_gt_of_ne ha with hn|hp
  · rw [abs_of_neg hn] at h
    have hh : x = -1 := mul_right_cancel₀ ha (h.trans (neg_one_mul a).symm)
    rw [hh,neg_one_mul,abs_of_nonpos (show b ≤ 0 by nlinarith)]
  · rw [abs_of_pos hp] at h
    have hh : x = 1 := mul_right_cancel₀ ha (h.trans (one_mul a).symm)
    rw [hh,one_mul,abs_of_nonneg (show 0 ≤ b by nlinarith)]

lemma rqSegment {X : lsrX n m} {y : lsrV n} {P : lsrTrack n m}
    (hr : rqBreaks X y P) (k : ℕ) (hk : k < P.L)
    (hs : ∀ j, lsrCC X y P k j * P.b k j = P.C k * |P.b k j|)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (P.t k)) :
    let b := rqB X y P k t
    let H := P.C k - t * lsrGauge (P.A k) (P.g k)
    lsrSup (lsrCorr X (y-lsrFit X b)) H ∧
    (∀ j, lsrCorr X (y-lsrFit X b) j * b j = H * |b j|) ∧
    (∀ j, lsrCC X y P k j * b j = P.C k * |b j|) := by
  intro b H
  obtain ⟨ho,hw,hh⟩ := hr.2.2 k hk
  obtain ⟨hm,hu⟩ := hh t ht
  have hc := (hr.1.1.1.2.2 k hk).1
  have he : P.B k = P.A k := by simpa using hc.2.2.2.2
  let c := lsrCC X y P k
  have hz (j : Fin m) (hj : j ∉ P.A k) : b j = 0 := by
    simp [b,rqB,lsrRay,lsrScale,lsrDrift,lsrD,he,hj,ho j hj]
  have hi (j : Fin m) (hj : j ∈ P.A k) :
      c j = P.C k * lsrSign (c j) ∧ lsrSign (c j) * b j = |b j| := by
    have hx : |c j| = P.C k := (mem_filter.mp (hc.2.2.1 hj)).2
    have hpos : 0 < P.C k := hc.1
    have hn := abs_pos.mp (hx.symm ▸ hpos : 0 < |c j|)
    have hsg : c j = P.C k * lsrSign (c j) := by
      rw [← hx]
      rcases lt_or_gt_of_ne hn with hl|hl
      · simp [lsrSign,hl,abs_of_neg hl]
      · simp [lsrSign,hl,not_lt.mpr hl.le,abs_of_pos hl]
    refine ⟨hsg,?_⟩
    by_cases ha : P.b k j = 0
    · have hp := mul_nonneg ht.1 (hw j hj ha).le
      have hb : b j = lsrSign (c j) * (t * lsrW (P.A k) (P.g k) j) := by
        simp [b,rqB,lsrRay,lsrDrift,lsrD,lsrSigns,he,hj,ha,c,lsrScale]
        <;> ring
      rw [hb]
      rcases lt_or_gt_of_ne hn with hl|hl
      · simp [lsrSign,hl,abs_of_nonneg hp]
      · simp [lsrSign,hl,not_lt.mpr hl.le,abs_of_nonneg hp]
    · refine rqMatch _ (P.b k j) _ ?_ ha (hu j hj).2
      have h := hs j
      change c j * _ = _ at h
      rw [hsg,mul_assoc] at h
      exact mul_left_cancel₀ hpos.ne' h
  refine ⟨hm,?_,?_⟩
  · intro j
    by_cases hj : j ∈ P.A k
    · have hj' : lsrCorr X (y-lsrFit X b) j = H * lsrSign (c j) := (hu j hj).1
      rw [hj',mul_assoc,(hi j hj).2]
    · rw [hz j hj];simp
  · intro j
    change c j * b j = _
    by_cases hj : j ∈ P.A k
    · rw [(hi j hj).1,mul_assoc,(hi j hj).2]
    · rw [hz j hj];simp

lemma rqStart {X : lsrX n m} {y : lsrV n} {P : lsrTrack n m}
    (hr : rqBreaks X y P) (k : ℕ) (hk : k < P.L) :
    ∀ j, lsrCC X y P k j * P.b k j = P.C k * |P.b k j| := by
  induction k with
  | zero => simp [hr.1.1.1.1]
  | succ k ih =>
    have hl : k < P.L := by omega
    have hh := (hr.1.1.1.2.2 k hl).2
    have hb : P.b (k+1) = rqB X y P k (P.t k) := hh.2.1
    have hs := rqSegment hr k hl (ih hl) (P.t k) ⟨hh.1.le,le_rfl⟩
    have hmax := (hr.1.1.1.2.2 (k+1) hk).1.2.1
    change lsrSup (lsrCorr X (y-lsrFit X (P.b (k+1)))) (P.C (k+1)) at hmax
    rw [hb] at hmax
    rw [lsrSupUnique hmax hs.1]
    unfold lsrCC
    rw [hb]
    exact hs.2.1

lemma rqDualEq {X : lsrX n m} {r : lsrV n} {C : ℝ} {b : lsrV m}
    (h : ∀ j, lsrCorr X r j * b j = C*|b j|) :
    lsrDot (lsrFit X b) r = C*lsrL b := by
  unfold lsrFit lsrL
  rw [lsrDotMix,mul_sum]
  exact sum_congr rfl fun j _ => (mul_comm _ _).trans (h j)

lemma rqLast {X : lsrX n m} {y : lsrV n} {P : lsrTrack n m}
    (hr : rqBreaks X y P) (hl : 0 < P.L) :
    ∃ r C, 0 < C ∧ lsrSup (lsrCorr X r) C ∧
      lsrDot (lsrFit X (P.b P.L)) r = C*lsrL (P.b P.L) := by
  let k := P.L-1
  have hk : k < P.L := by dsimp [k];omega
  have h1 := (hr.1.1.1.2.2 k hk).1
  have h2 := (hr.1.1.1.2.2 k hk).2
  have hb : P.b P.L = rqB X y P k (P.t k) :=
    (congrArg P.b (show P.L = k+1 by dsimp [k];omega)).trans h2.2.1
  refine ⟨y-lsrFit X (P.b k),P.C k,h1.1,h1.2.1,rqDualEq ?_⟩
  have he := (rqSegment hr k hk (rqStart hr k hk) (P.t k) ⟨h2.1.le,le_rfl⟩).2.2
  intro j
  rw [hb]
  exact he j

lemma rqTight {X : lsrX n m} {r : lsrV n} {C : ℝ} {b : lsrV m}
    (h : lsrSup (lsrCorr X r) C) (hd : C*lsrL b ≤ lsrDot (lsrFit X b) r) :
    lsrSupport b ⊆ lsrActive (lsrCorr X r) C := by
  intro j hj
  have hn : b j ≠ 0 := (mem_filter.mp hj).2
  have hv (i : Fin m) : 0 ≤ C * |b i| - b i * lsrDot (X i) r := by
    apply sub_nonneg.mpr
    apply (le_abs_self _).trans
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (h.1 i) (abs_nonneg _)
  have hh := single_le_sum (s:=univ) (f:=fun i => C * |b i| - b i * lsrDot (X i) r)
     (fun i _ => hv i) (mem_univ j)
  unfold lsrFit lsrL at hd
  rw [lsrDotMix,mul_sum] at hd
  rw [sum_sub_distrib] at hh
  have ht := le_antisymm (hh.trans (sub_nonpos.mpr hd)) (hv j)
  have he := congrArg abs (sub_eq_zero.mp ht)
  rw [abs_mul,abs_mul,abs_abs,abs_of_nonneg ((abs_nonneg _).trans (h.1 j)),mul_comm |b j|] at he
  exact mem_filter.mpr ⟨mem_univ _,mul_right_cancel₀ (abs_pos.mpr hn).ne' he.symm⟩

lemma rqSat {X : lsrX n m} {y : lsrV n} {P : lsrTrack n m}
    (hx : rqWide X) (hy : lsrCen y) (hr : rqBreaks X y P) :
    lsrFit X (P.b P.L) = y := by
  obtain ⟨z,hz⟩ := hx.2.2.2.1 y hy
  let r := y-lsrFit X (P.b P.L)
  have h0 (b : lsrV m) : lsrDot (lsrFit X b) r = 0 := by
    rw [lsrFit,lsrDotMix]
    exact sum_eq_zero fun j _ => mul_eq_zero_of_right _ (hr.1.1.2 j)
  apply Eq.symm
  apply sub_eq_zero.mp
  apply lsrLossZero
  change lsrDot (y-lsrFit X (P.b P.L)) r = 0
  rw [lsrDotSubL,h0,← hz,h0,sub_zero]

def lsrSelectedLasso95 : Prop :=
  ∀ (n m : ℕ) (X : lsrX n m) (y : lsrV n), rqWide X → lsrCen y →
    ∀ P, rqBreaks X y P →
      (∀ b, lsrAlong X y P b → lsrLasso X y (lsrL b) b) ∧
      (∀ t b, (∀ z, lsrFit X z = y → t ≤ lsrL z) → lsrLasso X y t b →
        (lsrSupport b).card ≤ n-1) ∧
      (∀ b, lsrAlong X y P b → (lsrSupport b).card ≤ n-1)

theorem lsrSelectedLasso95_proof : lsrSelectedLasso95 := by
  intro n m X y hx hy P hr
  have hP := rqSat hx hy hr
  have hs : ∀ b, lsrAlong X y P b → lsrLasso X y (lsrL b) b := by
    rintro b (rfl|⟨k,hk,t,ht,rfl⟩)
    · refine ⟨le_rfl,fun p _ => ?_⟩
      rw [hP,sub_self]
      simpa [lsrLoss,lsrDot] using lsrZero (y-lsrFit X p)
    · have h := rqSegment hr k hk (rqStart hr k hk) t ht
      obtain ⟨j,hj⟩ := h.1.2
      exact lsrLassoCert h.1 ((abs_nonneg _).trans hj.le) rfl (rqDualEq h.2.1)
  have hbound (t : ℝ) (b : lsrV m) (ht : t ≤ lsrL (P.b P.L))
      (hb : lsrLasso X y t b) : (lsrSupport b).card ≤ n-1 := by
    have hn := hx.1
    have hm := hx.2.1
    obtain ⟨C,hc⟩ := lrMaxExists (lsrCorr X (y-lsrFit X b)) ⟨0,by omega⟩
    by_cases hp : 0 < C
    · refine le_trans (card_le_card ?_) (hx.2.2.2.2 _ C hp hc)
      intro j hj
      exact mem_filter.mpr ⟨mem_univ j,lrSaturated (X:=X) (y:=y) (t:=t) (b:=b)
        hb hc (mem_filter.mp hj).2⟩
    have hf : lsrFit X b = y := by
      let r := y-lsrFit X b
      have h0 (p : lsrV m) : lsrDot (lsrFit X p) r = 0 := by
        rw [lsrFit,lsrDotMix]
        refine sum_eq_zero fun j _ => mul_eq_zero_of_right _ ?_
        exact abs_nonpos_iff.mp ((hc.1 j).trans (le_of_not_gt hp))
      apply Eq.symm
      apply sub_eq_zero.mp
      apply lsrLossZero
      change lsrDot (y-lsrFit X b) r = 0
      rw [lsrDotSubL,h0,← hP,h0,sub_zero]
    by_cases hl : 0 < P.L
    · obtain ⟨r,D,hD,hmx,he⟩ := rqLast hr hl
      refine le_trans (card_le_card (rqTight hmx ?_)) (hx.2.2.2.2 r D hD hmx)
      rw [hf,← hP,he]
      exact mul_le_mul_of_nonneg_left (hb.1.trans ht) hD.le
    have h0 := hb.1.trans ht
    rw [Nat.eq_zero_of_not_pos hl,hr.1.1.1.1] at h0
    have hh : lsrSupport b = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      have h1 : |b j| ≤ lsrL b :=
        single_le_sum (f:=fun i => |b i|) (fun i _ => abs_nonneg _) (mem_univ j)
      exact (mem_filter.mp hj).2 (abs_nonpos_iff.mp (by simpa [lsrL] using h1.trans h0))
    simp [hh]
  refine ⟨hs,fun t b ht hb => hbound t b (ht _ hP) hb,?_⟩
  rintro b (rfl|⟨k,hk,t,ht,rfl⟩)
  · exact hbound _ _ le_rfl (hs _ (Or.inl rfl))
  · have ha : lsrSupport (rqB X y P k t) ⊆ P.A k := by
      intro j hj
      by_contra he
      have h0 := (hr.2.2 k hk).1 j he
      have hB : P.B k = P.A k := by simpa using (hr.1.1.1.2.2 k hk).1.2.2.2.2
      apply (mem_filter.mp hj).2
      simp [rqB,lsrRay,h0,lsrDrift,lsrD,hB,he,lsrScale]
    have hm := (hr.1.1.1.2.2 k hk).1
    exact le_trans (card_le_card (ha.trans hm.2.2.1)) (hx.2.2.2.2 _ _ hm.1 hm.2.1)

def rqGramWork : Prop :=
  (∀ (n m : ℕ) (X : lsrX n m) (r : lsrV n) (d : lsrV m) (γ : ℝ) (j : Fin m),
    lsrCorr X (r-lsrScale γ (lsrFit X d)) j =
      lsrCorr X r j - γ*(∑ i, d i*lsrDot (X j) (X i))) ∧
  (∃ K N : ℕ, 0 < K ∧ ∀ m k i : ℕ, N ≤ m → 1 ≤ i → i ≤ k → k ≤ m →
    lsrDeleteCost k i ≤ K*m^2)
lemma rqGramWorkProof : rqGramWork := by
  constructor
  · intro n m X r d γ j
    unfold lsrCorr lsrFit
    rw [lsrDotSub,lsrDotScaleR,lsrDotComm (X j) (lsrMix X univ d),lsrDotMix]
    simp_rw [fun i => lsrDotComm (X i) (X j)]
  · refine ⟨16,1,by decide,?_⟩
    intro m k i hm _ _ hk
    calc
      lsrDeleteCost k i ≤ ∑ _ ∈ range (k-i), 16*m := by
        refine sum_le_sum fun j _ => ?_
        have hw := Nat.sub_le k j
        omega
      _ = (k-i)*(16*m) := by simp
      _ ≤ m*(16*m) := Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans hk)
      _ = _ := by ring

-- Count the dense inner products and triangular work of Section 7.
-- For an ordered deletion use its one-based position in the remaining factor.
def rqWork (mode : lsrMode) (P : lsrTrack n m) :=
  ∑ k ∈ range P.L,
    let A := P.A k
    let B := P.B k
    let D := if mode = lsrMode.stage then A \ B else
      if mode = lsrMode.lasso then A \ P.A (k+1) else ∅
    lsrDenseStep n m A.card +
    (if mode = lsrMode.stage then A.card else 0) +
    ∑ j ∈ D, lsrDeleteCost (A.card - (D.filter (fun i => i < j)).card)
      (1 + (A.filter (fun i => i < j ∧ i ∉ D)).card)
def claim_93 : Prop :=
  rqGramWork ∧
  (∀ n m (X : lsrX n m) y P, lsrDesign X → lsrCen y →
    rqRun lsrMode.stage X y P → ∀ k, k < P.L →
    let A := P.A k
    let B := P.B k
    let Y := lsrFlip X (lsrSigns (lsrCC X y P k))
    ∀ g, lsrFace Y A g →
      ((∀ j ∈ A, 0 < lsrW A g j) → B = A) ∧
      ((∃ j ∈ A, lsrW A g j ≤ 0) → B ⊂ A ∧ ∃ p, lsrHat Y A B g p))

theorem prove_claim_93 : claim_93 := by
  refine ⟨rqGramWorkProof,?_⟩
  intro n m X y P hx _ hr k hk A B Y g hg
  have mode := (hr.1.1.2.2 k hk).1
  obtain ⟨_,_,_,hB,sel⟩ := mode
  rw [if_pos rfl] at sel
  obtain ⟨g₀,p,hg₀,hp⟩ := sel
  change lsrHat Y A B g₀ p at hp
  change lsrFace Y A g₀ at hg₀
  change lsrFace Y B (P.g k) at hB
  have eq : ∀ j ∈ A, g₀ j = g j := lsrGramUnique hx hg₀ hg
  have sumEq : (∑ j ∈ A,g₀ j) = ∑ j ∈ A,g j := sum_congr rfl eq
  have weq (j : Fin m) (hj : j ∈ A) : lsrW A g₀ j = lsrW A g j := by
    unfold lsrW lsrScale lsrGauge
    rw [sumEq,eq j hj]
  constructor
  · intro pos
    have hw (j : Fin m) (hj : j ∈ A) : 0 < lsrW A g₀ j := by rw [weq j hj];exact pos j hj
    let u := lsrDir Y A g₀
    have hc : lsrCone Y A u := ⟨lsrW A g₀,fun j hj => (hw j hj).le,rfl⟩
    have he : lsrLoss (u-lsrMix Y A p) ≤ lsrLoss (u-u) := hp.2.2.2 u hc
    rw [sub_self,show lsrLoss (0:lsrV n) = 0 by simp [lsrLoss,lsrDot]] at he
    have hz := sub_eq_zero.mp (lsrLossZero _ (le_antisymm he (lsrZero _)))
    have hv : ∀ j ∈ A, lsrW A g₀ j = p j := lsrFaceInject hx hg₀ hz
    rw [hp.2.1]
    exact filter_true_of_mem fun j hj => (hv j hj) ▸ hw j hj
  · rintro ⟨j,hj,hn⟩
    have hsub : B ⊆ A := by rw [hp.2.1];exact filter_subset _ _
    refine ⟨lt_of_le_of_ne hsub ?_,⟨p,?_⟩⟩
    · intro hEq
      have hface : lsrFace Y A (P.g k) := by rw [←hEq];exact hB
      have geq : ∀ i ∈ A, g i = P.g k i := lsrGramUnique hx hg hface
      have hs : (∑ i ∈ A,g i) = ∑ i ∈ A,P.g k i := sum_congr rfl geq
      have hmem : j ∈ B := hEq.symm ▸ hj
      have hpos : 0 < lsrW B (P.g k) j := (hr.2 k hk).2.1 rfl j hmem
      have hw : lsrW A g j = lsrW B (P.g k) j := by
        unfold lsrW lsrScale lsrGauge
        rw [geq j hj,hs,hEq]
      exact (not_lt_of_ge hn) (hw.symm ▸ hpos)
    · refine ⟨hp.1,hp.2.1,?_⟩
      have hd : lsrDir Y A g₀ = lsrDir Y A g := by
        unfold lsrDir
        funext i
        exact sum_congr rfl (fun j hj => by rw [weq j hj])
      rw [←hd]
      exact hp.2.2
def claim_94 : Prop :=
  ∀ (n m : ℕ → ℕ), Tendsto n atTop atTop →
    Tendsto (fun j => (m j : ℝ) / n j) atTop atTop →
    ∀ᶠ j in atTop,
      ∀ (X : lsrX (n j) (m j)) (y : lsrV (n j)) (mode : lsrMode), lsrWide X → lsrCen y →
        rqPath mode X y fun P =>
          lsrProj X univ y (lsrFit X (P.b P.L)) ∧
          ((range P.L).biUnion P.A).card = n j - 1
noncomputable def lateCenteredAxis : lsrV 2 := fun i =>
  if i.val = 0 then (Real.sqrt 2)⁻¹ else -(Real.sqrt 2)⁻¹

lemma lateCenteredAxisCen : lsrCen lateCenteredAxis := by
  simp [lsrCen,Fin.sum_univ_succ,lateCenteredAxis]

lemma lateCenteredAxisNorm : lsrLoss lateCenteredAxis = 1 := by
  have hs : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  change lsrDot lateCenteredAxis lateCenteredAxis = 1
  simp [lsrDot,lateCenteredAxis,Fin.sum_univ_succ]
  field_simp [hn]
  nlinarith

noncomputable def lateRepeated (m : ℕ) : lsrX 2 m := fun _ => lateCenteredAxis

lemma lateRepeatedFit {m : ℕ} (b : lsrV m) :
    lsrFit (lateRepeated m) b = lsrScale (∑ j, b j) lateCenteredAxis := by
  funext i
  simp [lsrFit,lsrMix,lateRepeated,lsrScale,sum_mul]

lemma lateRepeatedRank {m : ℕ} (hm : 0 < m) : lsrRankCentered (lateRepeated m) := by
  intro y hy
  let k : Fin m := ⟨0,hm⟩
  have hs : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (by norm_num)).ne'
  refine ⟨fun j => if j = k then y 0 / (Real.sqrt 2)⁻¹ else 0,?_⟩
  symm
  rw [lateRepeatedFit]
  simp only [sum_ite_eq', mem_univ, if_true]
  funext i
  fin_cases i
  · simp [lsrScale,lateCenteredAxis,div_mul_cancel₀ _ hs]
  · have hsum : y 0 + y 1 = 0 := by simpa [lsrCen,Fin.sum_univ_succ] using hy
    simp [lsrScale,lateCenteredAxis,div_mul_cancel₀ _ hs]
    linarith

lemma lateCounter95 (m : ℕ) (hm : 2 < m) :
    ∃ (X : lsrX 2 m) (y : lsrV 2) (b : lsrV m),
      lsrWide X ∧ lsrRankCentered X ∧ lsrCen y ∧
      (∀ z, lsrFit X z = y → (1 : ℝ) ≤ lsrL z) ∧
      lsrLasso X y 1 b ∧ m = (lsrSupport b).card := by
  let X := lateRepeated m
  let y := lsrScale 2 lateCenteredAxis
  let b : lsrV m := fun _ => (m : ℝ)⁻¹
  have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hf : lsrFit X b = lateCenteredAxis := by
    rw [lateRepeatedFit]
    funext i
    simp [b,lsrScale,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']
  have hl : lsrL b = 1 := by
    simp [lsrL,b,abs_of_pos (inv_pos.2 hp),nsmul_eq_mul,mul_inv_cancel₀ hp.ne']
  have hr : y - lsrFit X b = lateCenteredAxis := by
    rw [hf]
    funext i
    change 2 * lateCenteredAxis i - lateCenteredAxis i = lateCenteredAxis i
    ring
  have hdot : lsrDot lateCenteredAxis lateCenteredAxis = 1 := lateCenteredAxisNorm
  have hc : lsrSup (lsrCorr X (y-lsrFit X b)) 1 := by
    rw [hr]
    have e (j : Fin m) : lsrCorr X lateCenteredAxis j = 1 := hdot
    refine ⟨fun j => by rw [e,abs_one],⟨⟨0,by omega⟩,by rw [e,abs_one]⟩⟩
  have hy : lsrCen y := by
    change ∑ i, 2 * lateCenteredAxis i = 0
    rw [←mul_sum,show ∑ i, lateCenteredAxis i = 0 from lateCenteredAxisCen,mul_zero]
  refine ⟨X,y,b,fun _ => ⟨lateCenteredAxisCen,lateCenteredAxisNorm⟩,
    lateRepeatedRank (by omega),hy,?_,?_,?_⟩
  · intro z hz
    have e := congrArg (fun a => lsrDot a lateCenteredAxis) hz
    change lsrDot (lsrFit (lateRepeated m) z) lateCenteredAxis =
      lsrDot (lsrScale 2 lateCenteredAxis) lateCenteredAxis at e
    rw [lateRepeatedFit,lsrDotScale,lsrDotScale,hdot,mul_one,mul_one] at e
    have h : ∑ j, z j ≤ lsrL z := sum_le_sum fun j _ => le_abs_self (z j)
    linarith
  · apply lsrLassoCert (C := 1) hc zero_le_one hl
    rw [hr,hf,hdot,one_mul]
  · simp [lsrSupport,b,hp.ne']

lemma lateBreakPathOptimality {X : lsrX n m} {y : lsrV n} {P : lsrTrack n m}
    (hm : 0 < m) (hr : rqBreaks X y P) :
    ∀ b, lsrAlong X y P b → lsrLasso X y (lsrL b) b := by
  rintro b (rfl|⟨k,hk,t,ht,rfl⟩)
  · have hz := hr.1.1.2
    have hp : lsrSup (lsrCorr X (y-lsrFit X (P.b P.L))) 0 := by
      refine ⟨fun j => ?_,⟨⟨0,hm⟩,?_⟩⟩
      · change |lsrCorr X (y-lsrFit X (P.b P.L)) j| ≤ 0
        rw [show lsrCorr X (y-lsrFit X (P.b P.L)) j = 0 from hz j,abs_zero]
      · rw [show lsrCorr X (y-lsrFit X (P.b P.L)) ⟨0,hm⟩ = 0 from hz _,abs_zero]
    apply lsrLassoCert (C := 0) hp le_rfl rfl
    rw [lsrFit,lsrDotMix,zero_mul]
    exact sum_eq_zero fun j _ => (mul_eq_zero_of_right _ (hz j))
  · have h := rqSegment hr k hk (rqStart hr k hk) t ht
    obtain ⟨j,hj⟩ := h.1.2
    exact lsrLassoCert h.1 ((abs_nonneg _).trans hj.le) rfl (rqDualEq h.2.1)

lemma lateMeanCenteringDoesNotImplyFullCenteredRank (m : ℕ) :
    let X : lsrX 4 m := fun _ => lsrCol
    lsrWide X ∧ ¬lsrRankCentered X := by
  let X : lsrX 4 m := fun _ => lsrCol
  let y : lsrV 4 := fun i => if i.val = 0 then 1 else if i.val = 1 then -1 else 0
  have hy : lsrCen y := by norm_num [lsrCen,y,Fin.sum_univ_succ]
  refine ⟨fun _ => ⟨lsrCentered,lsrSingleUnit⟩,?_⟩
  intro h
  obtain ⟨z,hz⟩ := h y hy
  have eq : lsrFit X z 0 = lsrFit X z 1 := by simp [lsrFit,lsrMix,X,lsrCol]
  rw [hz] at eq
  norm_num [y] at eq


def claim_95 : Prop :=
  ∀ (n m : ℕ → ℕ), Tendsto n atTop atTop →
    Tendsto (fun j => (m j : ℝ) / n j) atTop atTop →
    ∀ᶠ j in atTop,
      ∀ (X : lsrX (n j) (m j)) (y : lsrV (n j)), lsrWide X → lsrCen y →
        ∀ P, lsrRun lsrMode.lasso X y P →
          (∀ b, lsrAlong X y P b → lsrLasso X y (lsrL b) b) ∧
          (lsrSupport (P.b P.L)).card ≤ n j - 1
def lsrUnrestrictedLassoSupport : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ n m : ℕ, 2 ≤ n → n < m → D*n < m →
    ∀ (X : lsrX n m) (y : lsrV n), lsrWide X → lsrCen y →
    (∀ P, rqBreaks X y P → ∀ b, lsrAlong X y P b → lsrLasso X y (lsrL b) b) ∧
    (∀ t b, (∀ z, lsrFit X z = y → t ≤ lsrL z) → lsrLasso X y t b →
      (lsrSupport b).card ≤ n-1)

theorem lsrUnrestrictedLassoSupport_refutation : ¬lsrUnrestrictedLassoSupport := by
  rintro ⟨D,_,hur⟩
  let m := 2*D+3
  obtain ⟨X,y,b,hw,_,hc,hfit,hs,he⟩ := lateCounter95 m (by omega)
  have h := (hur 2 m (by decide) (by omega) (by omega) X y hw hc).2 1 b hfit hs
  omega

def claim_102 : Prop :=
  ∀ n m, 2 ≤ n → n < m →
    ∀ X : lsrX n m, lsrWide X → lsrRankCentered X

theorem refute_claim_102 : ¬claim_102 := by
  intro h
  let X : lsrX 4 5 := fun _ => lsrCol
  obtain ⟨hwide, hnot⟩ := lateMeanCenteringDoesNotImplyFullCenteredRank 5
  exact hnot (h 4 5 (by decide) (by decide) X hwide)

def claim_14 : Prop := ∀ (n m : ℕ) (X : LX n m) (y : LV n)
    (b : ℝ → LV m) (I : Finset (Fin m)) (L R C : ℝ) (d : LV m),
    lrKnot X y b I L R → lrMax (lrC X y (lrFit X (b L))) C →
    let D := lrDT (b L) d
    let v := -lrDS X y (b L) d / D
    0 < D → v ≤ 2*C ∧ (v = 2*C →
      (∀ j, b L j = 0 → |lrC X y (lrFit X (b L)) j| ≠ C → d j = 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Set.Ioo (0:ℝ) δ,
        let w := lrPlus (b L) γ d
        let ΔT := lrT w - lrT (b L)
        lrLoss y (lrFit X w) - lrLoss y (lrFit X (b L)) =
          -2*C*ΔT + lrSq (lrMul D⁻¹ (lrFit X d))*ΔT^2)


theorem prove_claim_14 : claim_14 := by
  intro n m X y b I L R C d hKnot hMax
  exact lrForward14 d hKnot hMax

def claim_61 : Prop :=
  ∀ (n m : ℕ) (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) (k : ℕ),
    lsrRun lsrMode.ordinary X y P → k ≤ P.L →
    let variance := lsrLoss (y-lsrFit X (P.b P.L)) / ((n:ℝ)-m-1)
    0 < variance →
    lsrCpPath X y P k = lsrCp y (lsrFit X (P.b k)) variance (k : ℝ) ∧
    ∀ (μ : Measure (lsrV n)) u v, lsrModel μ u v →
      ∀ (A : lsrA m) Z, A.card = k → lsrDual X A Z →
        lsrCp y (lsrMat (lsrHatM X A Z) y) variance (lsrDf μ u v (lsrMat (lsrHatM X A Z))) =
          lsrCp y (lsrMat (lsrHatM X A Z) y) variance (k : ℝ)

theorem prove_claim_61 : claim_61 := by
  intro n m X y P k _ _
  dsimp only
  intro _
  refine ⟨rfl, ?_⟩
  intro μ u v hModel A Z hCard hDual
  rw [prove_claim_58 n μ u v _ hModel, lsrHatTrace hDual, hCard]

def claim_80 : Prop :=
  ∀ (n m : ℕ) (X : lsrX n m) (r : lsrV n) (A B : lsrA m) (C : ℝ) (g p q : lsrV m),
    lsrDesign X → lsrResidue X r A C →
    lsrFace X A g → lsrHat X A B g p → lsrFace X B q →
    let v := lsrNear X B q
    lsrSimplex X A v ∧
      ∀ γ : ℝ, 0 < γ → (lsrSimplex X A v ↔ lsrCone X A (lsrScale γ v))

theorem prove_claim_80 : claim_80 := by
  intro n m X r A B C g p q hDesign _ hFace hHat hSubFace
  have hSimplex := (lsrHatConstr hDesign hFace hSubFace hHat).1
  refine ⟨hSimplex, fun γ hγ => ⟨?_, fun _ => hSimplex⟩⟩
  rintro ⟨w, hw, _, hMix⟩
  exact lsrConeScale ⟨w, hw, hMix⟩ hγ.le

def claim_74 : Prop := ∀ (n m : ℕ) (X : lsrX n m) (y : lsrV n) (b d : lsrV m)
    (t C : ℝ) (A : lsrA m) (g : lsrV m), lsrDesign X → lsrCen y → lsrKink X y b t C A →
  let c := lsrCorr X (y-lsrFit X b)
  let v := lsrD (lsrSigns c) A g
  let L := rrSum c d
  let K := lsrGauge A g
  (∀ j ∈ A, lsrA10 b c C j) → lsrFace (lsrFlip X (lsrSigns c)) A g →
  (∀ j, b j = 0 → 0 ≤ rrOrientation c j * d j) → 0 < L →
  ((∀ j ∈ lsrSupport d, lsrA10 b c C j) →
    K ≤ Real.sqrt (lsrLoss (lsrScale L⁻¹ (lsrFit X d))) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Set.Ioo (0:ℝ) ε,
      let D := lsrL (lsrRay b z d)-lsrL b
      let S := lsrRisk X y (lsrRay b z d)-lsrRisk X y b
      (-2*C*D+K^2*D^2 ≤ S ∧ (d = v → S = -2*C*D+K^2*D^2))) ∧
  ((∃ j ∈ lsrSupport d, ¬lsrA10 b c C j) → -2*C < lsrSder X y b d) ∧
  ((∀ j ∈ lsrSupport d, lsrA10 b c C j) → lsrSder X y b d = -2*C ∧
    ((¬∃ a : ℝ, ∀ j ∈ A, d j = a*v j) → 2*K < 2*lsrLoss (lsrFit X d)))

theorem refute_claim_74 : ¬claim_74 := by
  intro h
  let d : lsrV 2 := fun j => if j.val = 0 then 2 else 1
  have hc : lsrCorr lsrTwoX (lsrTwoY-lsrFit lsrTwoX 0) = fun _ => 1 := by
    rw [lsrZeroFit,sub_zero]
    exact funext lsrTwoGram
  have e : lsrFlip lsrTwoX (lsrSigns (fun _ => 1)) = lsrTwoX := by
    ext j i
    norm_num [lsrFlip,lsrSigns,lsrSign,lsrScale]
  have hd : rrSum (lsrCorr lsrTwoX (lsrTwoY-lsrFit lsrTwoX 0)) d = 3 := by
    rw [hc]
    norm_num [rrSum,rrOrientation,d,Fin.sum_univ_succ]
  have hs : ∀ i, lsrA10 0 (lsrCorr lsrTwoX (lsrTwoY-lsrFit lsrTwoX 0)) 1 i := by
    rw [hc]
    simp [lsrA10]
  have he := (h 6 2 _ _ _ d _ _ _ lsrDoubleCol lsrTwoFull lsrTwoCen lsrPairKink
    (fun j _ => hs j) (by rw [hc,e];exact lsrTwoFace)
    (by rw [hc];intro j _;fin_cases j <;> norm_num [rrOrientation,d])
    (by rw [hd]; norm_num)).2.2 (fun j _ => hs j)
  have hSlope := he.1
  unfold lsrSder at hSlope
  rw [hc] at hSlope
  norm_num [lsrDot,d,Fin.sum_univ_succ] at hSlope

end Audit.A4038
