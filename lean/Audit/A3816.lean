import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.FunProp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816

abbrev HlBits := List Bool

def hlBitPrefix (b : HlBits) : HlBits := List.replicate b.length true ++ false :: b

def hlEncodePair (x : HlBits × HlBits) : HlBits := hlBitPrefix x.1 ++ x.2

def hlEncodeNatural (n : ℕ) : HlBits :=
  (Nat.digits 2 n).map fun d => d != 0

def hlEncodeInteger (z : ℤ) : HlBits :=
  decide (z < 0) :: hlEncodeNatural z.natAbs

def hlEncodeRat (q : ℚ) : HlBits :=
  hlBitPrefix (hlEncodeInteger q.num) ++ hlBitPrefix (hlEncodeNatural q.den)

def hlSizeBounded (f : HlBits → HlBits) : Prop :=
  ∃ p : Polynomial ℕ, ∀ s, (f s).length ≤ p.eval s.length

def hlP (L : Set HlBits) : Prop :=
  ∃ f : HlBits → Bool, Nonempty (Turing.TM2ComputableInPolyTime id (fun b => [b]) f) ∧
     ∀ s, f s = true ↔ s ∈ L

def hlNP (L : Set HlBits) : Prop :=
  ∃ V : HlBits × HlBits → Bool, ∃ p : Polynomial ℕ,
    Nonempty (Turing.TM2ComputableInPolyTime hlEncodePair (fun b => [b]) V) ∧
      ∀ s, s ∈ L ↔ ∃ cert : HlBits, cert.length ≤ p.eval s.length ∧ V (s,cert) = true

def hlKarpReduce (L Q : Set HlBits) : Prop :=
  ∃ f : HlBits → HlBits, Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
    ∀ s, s ∈ L ↔ f s ∈ Q

def hlOracleReplyCode : (HlBits ⊕ Bool) → HlBits
  | .inl q => false::q
  | .inr b => [true,b]

def hlOracleRun {Input : Type} (next : Input × HlBits → HlBits ⊕ Bool) (Q : HlBits → Bool)
    (x : Input) : ℕ → HlBits → Option Bool
  | 0,_ => none
  | k+1,trace =>
    match next (x,trace) with
    | .inl query => hlOracleRun next Q x k (trace ++ [Q query])
    | .inr done => some done

def hlCookReduce (L Q : Set HlBits) : Prop :=
  ∃ next : HlBits × HlBits → HlBits ⊕ Bool, ∃ oracle : HlBits → Bool, ∃ p : Polynomial ℕ,
    (∀ query, oracle query=true ↔ query∈Q) ∧
    Nonempty (Turing.TM2ComputableInPolyTime hlEncodePair hlOracleReplyCode next) ∧
    (∀ s ans : HlBits, ans.length ≤ p.eval s.length →
      ∀ q, next (s,ans) = .inl q → q.length ≤ p.eval s.length) ∧
    ∀ s : HlBits, ∃ out, hlOracleRun next oracle s (p.eval s.length+1) [] = some out ∧
      (out=true ↔ s∈L)

def hlCookHard (Q : Set HlBits) : Prop := ∀ L : Set HlBits, hlNP L → hlCookReduce L Q

def hlPEqualsNP : Prop := ∀ L : Set HlBits, hlNP L → hlP L

lemma hlKarpNoEmpty (L : Set HlBits) (h : ∃ s, s∈L) : ¬hlKarpReduce L ∅ := by
  rintro ⟨f,_,hf⟩
  obtain ⟨s,hs⟩ := h
  exact (hf s).mp hs

lemma hlCookExt {L Q R : Set HlBits} (eq : Q=R) :
    hlCookReduce L Q ↔ hlCookReduce L R := by rw [eq]

theorem hlCookToEmptyUsesNoPositiveReplies (L : Set HlBits) :
    hlCookReduce L ∅ ↔
      ∃ next : HlBits × HlBits → HlBits ⊕ Bool, ∃ p : Polynomial ℕ,
      Nonempty (Turing.TM2ComputableInPolyTime hlEncodePair hlOracleReplyCode next) ∧
      (∀ s ans : HlBits, ans.length ≤ p.eval s.length →
        ∀ q, next (s,ans) = .inl q → q.length ≤ p.eval s.length) ∧
      ∀ s : HlBits, ∃ out, hlOracleRun next (fun _ => false) s (p.eval s.length+1) [] = some out ∧
        (out=true ↔ s∈L) := by
  constructor
  · rintro ⟨next,oracle,p,hQ,htm,hq,hs⟩
    have eq : oracle = fun _ => false := by
      funext q
      cases e : oracle q
      · rfl
      · exact False.elim ((hQ q).mp e)
    rw [eq] at hs
    exact ⟨next,p,htm,hq,hs⟩
  · rintro ⟨next,p,htm,hq,hs⟩
    exact ⟨next,(fun _ => false),p,by simp,htm,hq,hs⟩

def hlRationalMatrixBits {n m : ℕ} (A : Fin n → Fin m → ℚ) : HlBits :=
  hlBitPrefix (hlEncodeNatural n) ++ hlBitPrefix (hlEncodeNatural m) ++
    (List.finRange n).flatMap (fun i => (List.finRange m).flatMap (fun j => hlEncodeRat (A i j)))

def hlRationalTensorBits {l m n : ℕ} (A : Fin l → Fin m → Fin n → ℚ) : HlBits :=
  hlBitPrefix (hlEncodeNatural l) ++ hlBitPrefix (hlEncodeNatural m) ++ hlBitPrefix (hlEncodeNatural n) ++
    (List.finRange l).flatMap fun i =>
      (List.finRange m).flatMap fun j => (List.finRange n).flatMap (fun k => hlEncodeRat (A i j k))

open scoped BigOperators

structure HlFigurePoint where
  a : Fin 4 → ℝ
  b : Fin 4 → ℝ
  c : Fin 4 → ℝ
  d : Fin 4 → ℝ
  u : ℝ
  w : Fin 18 → ℝ

def hlFigureNonzero (p : HlFigurePoint) : Prop :=
  p.a ≠ 0 ∨ p.b ≠ 0 ∨ p.c ≠ 0 ∨ p.d ≠ 0 ∨ p.u ≠ 0 ∨ p.w ≠ 0

def hlFigureVertex (p : HlFigurePoint) (i : Fin 4) : Prop :=
  p.a i*p.c i-p.b i*p.d i-p.u^2=0 ∧
  p.b i*p.c i+p.a i*p.d i=0 ∧
  p.c i*p.u-p.a i^2+p.b i^2=0 ∧
  p.d i*p.u-2*p.a i*p.b i=0 ∧
  p.a i*p.u-p.c i^2+p.d i^2=0 ∧
  p.b i*p.u-2*p.d i*p.c i=0

def hlFigureLeftEdges : List (Fin 4 × Fin 4) := [(0,2),(0,3),(0,1),(1,2),(2,3)]

def hlFigureRealEdge (p : HlFigurePoint) (i j : Fin 4) : ℝ :=
  p.a i^2-p.b i^2+p.a i*p.a j-p.b i*p.b j+p.a j^2-p.b j^2

def hlFigureImagEdge (p : HlFigurePoint) (i j : Fin 4) : ℝ :=
  2*p.a i*p.b i+p.a i*p.b j+p.a j*p.b i+2*p.a j*p.b j

def hlFigurePrintedEdge13 (p : HlFigurePoint) : ℝ :=
  2*p.a 0*p.b 0+p.a 0*p.b 2+p.a 1*p.b 0+2*p.a 2*p.b 2

def hlFigurePrintedLeft (p : HlFigurePoint) : Prop :=
  (∀ i, hlFigureVertex p i) ∧
  (∀ ij ∈ hlFigureLeftEdges, hlFigureRealEdge p ij.1 ij.2 = 0) ∧
  hlFigureImagEdge p 0 1 = 0 ∧ hlFigureImagEdge p 1 2 = 0 ∧
  hlFigurePrintedEdge13 p = 0 ∧ hlFigureImagEdge p 0 3 = 0 ∧
  hlFigureImagEdge p 2 3 = 0 ∧ (∑ i, p.w i^2) = 0

def hlFigurePrintedRight (p : HlFigurePoint) : Prop :=
  hlFigurePrintedLeft p ∧ hlFigureRealEdge p 1 3 = 0 ∧ hlFigureImagEdge p 1 3 = 0

def hlNormalizedLeft (p : HlFigurePoint) : Prop :=
  hlFigurePrintedLeft p ∧ p.u = 1 ∧ p.w = 0

noncomputable def hlPrintedFigRe : Fin 4 → ℝ := ![-(1/2),1,-(1/2),1]
noncomputable def hlPrintedFigIm : Fin 4 → ℝ := ![-Real.sqrt 3/2,0,Real.sqrt 3/2,0]

def hlFigureCubeColors (p : HlFigurePoint) : Prop :=
  (∀ i, (Complex.mk (p.a i) (p.b i))^3=1) ∧
  (∀ ij ∈ hlFigureLeftEdges, (p.a ij.1,p.b ij.1) ≠ (p.a ij.2,p.b ij.2))

def hlPrintedColorFigure : Prop :=
  Nat.card {p : HlFigurePoint // hlNormalizedLeft p} = 6 ∧
  (∀ p, hlNormalizedLeft p → hlFigureCubeColors p) ∧
  (∃ p, hlNormalizedLeft p ∧ p.a = hlPrintedFigRe ∧ p.b = hlPrintedFigIm) ∧
  ¬ ∃ p, hlFigureNonzero p ∧ hlFigurePrintedRight p

theorem hlRefutePrintedColorFigure : ¬ hlPrintedColorFigure := by
  intro h
  obtain ⟨p,hp,ha,hb⟩ := h.2.2.1
  have e := hp.1.2.2.2.2.1
  unfold hlFigurePrintedEdge13 at e
  rw [ha,hb] at e
  norm_num [hlPrintedFigRe,hlPrintedFigIm] at e
  have hpS : 0 < Real.sqrt 3 := Real.sqrt_pos_of_pos (by norm_num)
  linarith

open scoped BigOperators

structure HlSimpleGraph (n : ℕ) where
  adjacent : Fin n → Fin n → Bool
  noLoop : ∀ i, adjacent i i = false
  symm : ∀ i j, adjacent i j = adjacent j i

def hlProperColors {n : ℕ} (G : HlSimpleGraph n) (c : Fin n → Fin 3) : Prop :=
  ∀ i j, G.adjacent i j = true → c i ≠ c j

def hlThreeColorable {n : ℕ} (G : HlSimpleGraph n) : Prop :=
  ∃ c : Fin n → Fin 3, hlProperColors G c

def hlColorPolynomials {n : ℕ} (G : HlSimpleGraph n) (x y : Fin n → ℂ) (z : ℂ) : Prop :=
  (∀ i, x i*y i-z^2=0 ∧ y i*z-(x i)^2=0 ∧ x i*z-(y i)^2=0) ∧
  ∀ i, (∑ j ∈ (Finset.univ.filter fun j => G.adjacent i j = true),
      ((x i)^2+x i*x j+(x j)^2))=0

def hlColorEquations {n : ℕ} (G : HlSimpleGraph n) : Prop :=
  ∃ (x y : Fin n → ℂ) (z : ℂ), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ hlColorPolynomials G x y z

noncomputable def hlColorValue (a : Fin 3) : ℂ :=
  if a.val = 0 then 1 else if a.val=1 then ⟨-1/2,Real.sqrt 3/2⟩
  else ⟨-1/2,-Real.sqrt 3/2⟩

private lemma hlSqrt3Nonzero : Real.sqrt 3 ≠ 0 :=
  (Real.sqrt_pos_of_pos (by norm_num)).ne'

private lemma hlSqrt3Pow : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)

lemma hlColorCubed (a : Fin 3) : hlColorValue a ^ 3 = 1 := by
  fin_cases a <;> apply Complex.ext <;>
    norm_num [hlColorValue,pow_succ,Complex.mul_re,Complex.mul_im] <;>
    ring_nf <;> nlinarith [hlSqrt3Pow, congrArg (fun x : ℝ => Real.sqrt 3*x) hlSqrt3Pow]

lemma hlColorValueInj : Function.Injective hlColorValue := by
  intro a b e
  have ere := congrArg Complex.re e
  have eim := congrArg Complex.im e
  fin_cases a <;> fin_cases b <;>
    norm_num [hlColorValue] at * <;>
    try linarith [Real.sqrt_pos_of_pos (show (0 : ℝ) < 3 by norm_num)]

lemma hlAllCubeRoots (x : ℂ) (hx : x^3 = 1) : ∃ a : Fin 3, hlColorValue a=x := by
  have R : hlColorValue 1 + hlColorValue 2 = -1 := by
    apply Complex.ext <;> norm_num [hlColorValue,Complex.add_re,Complex.add_im] <;> ring
  have M : hlColorValue 1 * hlColorValue 2 = 1 := by
    apply Complex.ext <;> norm_num [hlColorValue,Complex.mul_re,Complex.mul_im] <;>
      nlinarith [hlSqrt3Pow]
  have hfactor :
      (x - hlColorValue 0) * (x - hlColorValue 1) * (x - hlColorValue 2) = x^3-1 := by
    calc
      _ = (x-1)*(x^2-x*(hlColorValue 1+hlColorValue 2)+hlColorValue 1*hlColorValue 2) := by
        have hh : hlColorValue 0 = 1 := by rfl
        rw [hh]
        ring
      _ = _ := by rw [R,M]; ring
  rw [hx,sub_self] at hfactor
  rcases mul_eq_zero.mp hfactor with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact ⟨0,(sub_eq_zero.mp h).symm⟩
    · exact ⟨1,(sub_eq_zero.mp h).symm⟩
  · exact ⟨2,(sub_eq_zero.mp h).symm⟩

lemma hlCubeNonzero {x : ℂ} (h : x^3=1) : x≠0 := by
  intro e
  simp [e] at h

lemma hlDistinctCubeCross {a b : ℂ} (ha : a^3=1) (hb : b^3=1) (h : a≠b) :
    a^2+a*b+b^2=0 := by
  have hmul : (a-b)*(a^2+a*b+b^2)=0 := by
    calc
      _ = a^3-b^3 := by ring
      _ = _ := by rw [ha,hb,sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h)

lemma hlNormalizeColor {n : ℕ} {G : HlSimpleGraph n} {x y : Fin n → ℂ} {z : ℂ}
    (h : hlColorPolynomials G x y z) (hn : z≠0) :
    hlColorPolynomials G (fun i => x i/z) (fun i => y i/z) 1 := by
  constructor
  · intro i
    obtain ⟨h1,h2,h3⟩ := h.1 i
    refine ⟨?_,?_,?_⟩
    · field_simp
      simpa only [mul_zero] using h1
    · field_simp
      simpa only [mul_zero] using h2
    · field_simp
      simpa only [mul_zero] using h3
  · intro i
    have eq (j : Fin n) : (x i/z)^2+x i/z*(x j/z)+(x j/z)^2 =
        ((x i)^2+x i*x j+(x j)^2)/z^2 := by
      field_simp
    simp_rw [eq]
    simp_rw [div_eq_mul_inv]
    rw [←Finset.sum_mul,h.2 i,zero_mul]

def hlColorEncodingCorrect : Prop :=
  ∀ n : ℕ, ∀ G : HlSimpleGraph n, hlColorEquations G ↔ hlThreeColorable G

theorem hlProveColorEncoding : hlColorEncodingCorrect := by
  classical
  intro n G
  constructor
  · rintro ⟨x,y,z,hn,hs⟩
    have hz : z ≠ 0 := by
      intro e
      have hx : x=0 := by
        funext i
        have hi := (hs.1 i).2.1
        rw [e,mul_zero,zero_sub,neg_eq_zero] at hi
        exact (mul_eq_zero.mp (by simpa [pow_two] using hi)).elim id id
      have hy : y=0 := by
        funext i
        have hi := (hs.1 i).2.2
        rw [e,mul_zero,zero_sub,neg_eq_zero] at hi
        exact (mul_eq_zero.mp (by simpa [pow_two] using hi)).elim id id
      simp [e,hx,hy] at hn
    let u (i : Fin n) := x i/z
    let v (i : Fin n) := y i/z
    have h := hlNormalizeColor hs hz
    change hlColorPolynomials G u v 1 at h
    have hCub (i : Fin n) : (u i)^3=1 := by
      obtain ⟨hh1,hh2,_⟩ := h.1 i
      have a : u i*v i=1 := by linear_combination hh1
      have b : v i=(u i)^2 := by simpa [sub_eq_zero] using hh2
      calc
        _ = u i * (u i)^2 := by ring
        _ = _ := by rw [←b,a]
    choose color hc using fun i => hlAllCubeRoots (u i) (hCub i)
    refine ⟨color,?_⟩
    intro i j hij hijC
    have e : u j = u i := (hc j).symm.trans ((congrArg hlColorValue hijC).symm.trans (hc i))
    let S := Finset.univ.filter (fun j : Fin n => G.adjacent i j = true)
    have hjS : j∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩
    let E := S.filter (fun j : Fin n => u j=u i)
    have hjE : j∈E := Finset.mem_filter.mpr ⟨hjS,e⟩
    have H := h.2 i
    change (∑ j ∈ S, ((u i)^2+u i*u j+(u j)^2))=0 at H
    have eq (j : Fin n) : (u i)^2+u i*u j+(u j)^2 =
        if u j=u i then 3*(u i)^2 else 0 := by
      split
      · rename_i e0
        rw [e0]
        ring
      · rename_i e0
        exact hlDistinctCubeCross (hCub i) (hCub j) (fun ee => e0 ee.symm)
    rw [show (∑ j ∈ S, ((u i)^2+u i*u j+(u j)^2)) =
      ∑ j ∈ S, (if u j=u i then 3*(u i)^2 else 0) by
        exact Finset.sum_congr rfl (fun j _ => eq j)] at H
    rw [←Finset.sum_filter] at H
    change (∑ j ∈ E, 3*(u i)^2)=0 at H
    simp only [Finset.sum_const,nsmul_eq_mul] at H
    have heNe : E.card ≠ 0 := (Finset.card_pos.mpr ⟨j,hjE⟩).ne'
    have heC : (E.card : ℂ) ≠ 0 := by exact_mod_cast heNe
    exact (mul_ne_zero heC (mul_ne_zero (by norm_num) (pow_ne_zero _ (hlCubeNonzero (hCub i))))) H
  · rintro ⟨c,hc⟩
    let x (i : Fin n) := hlColorValue (c i)
    let y (i : Fin n) := (x i)^2
    refine ⟨x,y,1,Or.inr (Or.inr one_ne_zero),?_,?_⟩
    · intro i
      have H : (x i)^3=1 := hlColorCubed (c i)
      refine ⟨?_,?_,?_⟩
      · dsimp only [y]
        calc
          _ = (x i)^3-1 := by ring
          _ = _ := by rw [H,sub_self]
      · simp [y]
      · dsimp only [y]
        calc
          _ = x i - x i * (x i)^3 := by ring
          _ = _ := by simp [H]
    · intro i
      apply Finset.sum_eq_zero
      intro j hj
      have hadj := (Finset.mem_filter.mp hj).2
      exact hlDistinctCubeCross (hlColorCubed _) (hlColorCubed _)
        (fun h => hc i j hadj (hlColorValueInj h))

open scoped BigOperators

abbrev HlVec (F : Type) (n : ℕ) := Fin n → F

def hlQuad {F X : Type} [CommRing F] [Fintype X]
    (A : X → X → F) (x : X → F) : F :=
  ∑ i, ∑ j, A i j * x i * x j

def hlQuadFeasible {F X Y : Type} [CommRing F] [Fintype X]
    (A : Y → X → X → F) : Prop :=
  ∃ x : X → F, x ≠ 0 ∧ ∀ k, hlQuad (A k) x = 0

def hlAffineFeasible {F X Y : Type} [CommRing F] [Fintype X]
    (A : Y → X → X → F) (b : Y → X → F) (c : Y → F) : Prop :=
  ∃ x : X → F, ∀ k, hlQuad (A k) x + (∑ i, b k i * x i) + c k = 0

def hlPrintedHomogenization {F X Y : Type} [CommRing F] [Fintype X]
    (A : Y → X → X → F) (b : Y → X → F) (c : Y → F) : Prop :=
  ∃ x : X → F, ∃ z : F, (x ≠ 0 ∨ z ≠ 0) ∧
    (∀ k, hlQuad (A k) x + (∑ i, b k i * x i) * z + c k * z^2 = 0) ∧
    (∑ i, (x i)^2) - z^2 = 0

def hlPrintedHomogenizationEquiv : Prop :=
  (∀ n m : ℕ, ∀ A : Fin m → Fin n → Fin n → ℚ,
    ∀ b : Fin m → Fin n → ℚ, ∀ c : Fin m → ℚ,
      hlAffineFeasible A b c ↔ hlPrintedHomogenization A b c) ∧
  (∀ n m : ℕ, ∀ A : Fin m → Fin n → Fin n → ℚ,
    ∀ b : Fin m → Fin n → ℚ, ∀ c : Fin m → ℚ,
      hlAffineFeasible (fun k i j => (A k i j : ℝ)) (fun k i => (b k i : ℝ)) (fun k => (c k : ℝ)) ↔
      hlPrintedHomogenization (fun k i j => (A k i j : ℝ)) (fun k i => (b k i : ℝ)) (fun k => (c k : ℝ)))

theorem hlRefuteHomogenizationOver {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ¬ (∀ n m : ℕ, ∀ A : Fin m → Fin n → Fin n → F,
    ∀ b : Fin m → Fin n → F, ∀ c : Fin m → F,
      hlAffineFeasible A b c ↔ hlPrintedHomogenization A b c) := by
  intro H
  have h := H 1 1 (fun _ _ _ => 0) (fun _ _ => 1) (fun _ => -2)
  have hy : hlAffineFeasible (fun _ : Fin 1 => fun _ _ : Fin 1 => (0 : F))
      (fun _ _ => 1) (fun _ => -2) := by
    refine ⟨fun _ => 2, ?_⟩
    intro i
    simp [hlQuad]
  obtain ⟨x,z,hn,hlin,hsq⟩ := h.mp hy
  simp [hlQuad,Fin.sum_univ_one] at hlin
  simp [Fin.sum_univ_one] at hsq
  have hzz := hlin
  have hz : z = 0 := by
    by_contra hne
    have hx : x 0 = 2*z := by
      apply mul_right_cancel₀ hne
      nlinarith [hzz]
    nlinarith [sq_pos_of_ne_zero hne]
  have hx : x 0 = 0 := by nlinarith [hsq]
  rcases hn with hn | hn
  · apply hn
    funext i
    have hi : i=0 := Subsingleton.elim _ _
    simpa [hi] using hx
  · exact hn hz

theorem hlRefutePrintedHomogenization : ¬ hlPrintedHomogenizationEquiv :=
  fun h => hlRefuteHomogenizationOver h.1

def hlBlockReal {m n : ℕ} (A : Fin m → Fin n → Fin n → ℚ) :
    (Fin m ⊕ Fin m) → (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℝ
  | .inl k,.inl i,.inl j => A k i j
  | .inl k,.inr i,.inr j => -(A k i j : ℝ)
  | .inr k,.inl i,.inr j => A k i j
  | .inr k,.inr i,.inl j => A k i j
  | _,_,_ => 0

def hlJoinComplex {X : Type} (x : X ⊕ X → ℝ) (i : X) : ℂ :=
  ⟨x (.inl i),x (.inr i)⟩

def hlSplitComplex {X : Type} (z : X → ℂ) : X ⊕ X → ℝ :=
  Sum.elim (fun i => (z i).re) (fun i => (z i).im)

lemma hlSplitJoinComplex {X : Type} (x : X ⊕ X → ℝ) :
    hlSplitComplex (hlJoinComplex x) = x := by
  funext i
  cases i <;> rfl

lemma hlJoinSplitComplex {X : Type} (z : X → ℂ) :
    hlJoinComplex (hlSplitComplex z) = z := by
  funext i
  apply Complex.ext <;> rfl

lemma hlJoinComplexNonzero {X : Type} (x : X ⊕ X → ℝ) :
    hlJoinComplex x ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro hx h
    exact hx (by subst x; rfl)
  · intro hx h
    apply hx
    rw [←hlSplitJoinComplex x,h]
    funext i
    cases i <;> rfl

lemma hlRealBlockInl {m n : ℕ} (A : Fin m → Fin n → Fin n → ℚ)
    (k : Fin m) (x : Fin n ⊕ Fin n → ℝ) :
    hlQuad (hlBlockReal A (.inl k)) x =
      (hlQuad (fun i j => (A k i j : ℂ)) (hlJoinComplex x)).re := by
  have splitShape (i : Fin n) :
      (∑ j, (A k i j : ℝ) * x (.inl i) * x (.inl j)) +
        (∑ j, -(A k i j : ℝ) * x (.inr i) * x (.inr j)) =
      ∑ j, (((A k i j : ℚ) : ℂ) * hlJoinComplex x i * hlJoinComplex x j).re := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp [hlJoinComplex,Complex.mul_re,Complex.mul_im] <;> ring
  simp only [hlQuad,Fintype.sum_sum_type,hlBlockReal,zero_mul,Finset.sum_const_zero,
    add_zero,zero_add,Complex.re_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact splitShape i

lemma hlRealBlockInr {m n : ℕ} (A : Fin m → Fin n → Fin n → ℚ)
    (k : Fin m) (x : Fin n ⊕ Fin n → ℝ) :
    hlQuad (hlBlockReal A (.inr k)) x =
      (hlQuad (fun i j => (A k i j : ℂ)) (hlJoinComplex x)).im := by
  have splitShape (i : Fin n) :
      (∑ j, (A k i j : ℝ) * x (.inl i) * x (.inr j)) +
        (∑ j, (A k i j : ℝ) * x (.inr i) * x (.inl j)) =
      ∑ j, (((A k i j : ℚ) : ℂ) * hlJoinComplex x i * hlJoinComplex x j).im := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp [hlJoinComplex,Complex.mul_re,Complex.mul_im] <;> ring
  simp only [hlQuad,Fintype.sum_sum_type,hlBlockReal,zero_mul,Finset.sum_const_zero,
    add_zero,zero_add,Complex.im_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact splitShape i

def hlQuadRealification : Prop :=
  ∀ m n : ℕ, ∀ A : Fin m → Fin n → Fin n → ℚ,
    hlQuadFeasible (hlBlockReal A) ↔
      hlQuadFeasible (fun k i j => (A k i j : ℂ))

theorem hlProveQuadRealification : hlQuadRealification := by
  intro m n A
  constructor
  · rintro ⟨x,hx,he⟩
    refine ⟨hlJoinComplex x,(hlJoinComplexNonzero x).mpr hx,?_⟩
    intro k
    apply Complex.ext
    · rw [←hlRealBlockInl]
      exact he (.inl k)
    · rw [←hlRealBlockInr]
      exact he (.inr k)
  · rintro ⟨z,hz,he⟩
    let x := hlSplitComplex z
    have h : hlJoinComplex x=z := hlJoinSplitComplex z
    refine ⟨x,(hlJoinComplexNonzero x).mp (h.symm ▸ hz),?_⟩
    intro i
    cases i with
    | inl k => rw [hlRealBlockInl,h,he]; exact Complex.zero_re
    | inr k => rw [hlRealBlockInr,h,he]; exact Complex.zero_im

abbrev HlPadEquations (m r : ℕ) := Fin m ⊕ (Fin (r-m-1) ⊕ Fin 1)

def hlPadBlock {m n r s : ℕ} (A : Fin m → Fin n → Fin n → ℝ) :
    HlPadEquations m r → (Fin n ⊕ Fin (s-n)) → (Fin n ⊕ Fin (s-n)) → ℝ
  | .inl k,.inl i,.inl j => A k i j
  | .inr (.inr _),.inr i,.inr j => if i=j then 1 else 0
  | _,_,_ => 0

lemma hlQuadPadOriginal {m n r s : ℕ} (A : Fin m → Fin n → Fin n → ℝ) (k : Fin m)
    (x : Fin n ⊕ Fin (s-n) → ℝ) :
    hlQuad (hlPadBlock (r:=r) A (.inl k)) x = hlQuad (A k) (fun i => x (.inl i)) := by
  simp [hlQuad,Fintype.sum_sum_type,hlPadBlock]

lemma hlQuadPadTail {m n r s : ℕ} (A : Fin m → Fin n → Fin n → ℝ)
    (x : Fin n ⊕ Fin (s-n) → ℝ) :
    hlQuad (hlPadBlock (r:=r) A (.inr (.inr 0))) x = ∑ i : Fin (s-n), (x (.inr i))^2 := by
  simp only [hlQuad,Fintype.sum_sum_type,hlPadBlock,zero_mul,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [ite_mul,zero_mul]
  rw [Finset.sum_ite_eq]
  simp [pow_two]

lemma hlSumSqZero {X : Type} [Fintype X] (x : X → ℝ)
    (h : (∑ i, (x i)^2) = 0) (i : X) : x i = 0 := by
  classical
  have hle := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => (x j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [h] at hle
  nlinarith [sq_nonneg (x i)]

def hlQuadPadding : Prop :=
  ∀ m n r s : ℕ, m+1≤r → n≤s → ∀ A : Fin m → Fin n → Fin n → ℝ,
    hlQuadFeasible (hlPadBlock (r:=r) (s:=s) A) ↔ hlQuadFeasible A

theorem hlProveQuadPadding : hlQuadPadding := by
  intro m n r s hr hs A
  constructor
  · rintro ⟨x,hx,he⟩
    have h0 := he (.inr (.inr 0))
    rw [hlQuadPadTail] at h0
    have hz : ∀ i : Fin (s-n), x (.inr i) = 0 := fun i => hlSumSqZero _ h0 i
    refine ⟨fun i => x (.inl i),?_,?_⟩
    · intro h
      apply hx
      funext i
      cases i with
      | inl a => exact congrFun h a
      | inr a => exact hz a
    · intro i
      rw [←hlQuadPadOriginal (r:=r)]
      exact he (.inl i)
  · rintro ⟨x,hx,he⟩
    let y : Fin n ⊕ Fin (s-n) → ℝ := Sum.elim x 0
    refine ⟨y,?_,?_⟩
    · intro hy
      apply hx
      funext i
      exact congrFun hy (.inl i)
    · intro i
      cases i with
      | inl a => rw [hlQuadPadOriginal]; exact he a
      | inr a =>
        cases a with
        | inl a => simp [hlQuad,hlPadBlock]
        | inr a =>
          have ha : a=0 := Subsingleton.elim _ _
          subst a
          rw [hlQuadPadTail]
          simp [y]

open scoped BigOperators

def hlTri {F I J K : Type} [CommRing F] [Fintype I] [Fintype J] [Fintype K]
    (A : I → J → K → F) (x : I → F) (y : J → F) (z : K → F) : F :=
  ∑ i, ∑ j, ∑ k, A i j k * (x i * y j * z k)

def hlTriSlices {F I J K : Type} [CommRing F] [Fintype I] [Fintype J] [Fintype K]
    (A : I → J → K → F) (x : I → F) (y : J → F) (z : K → F) : Prop :=
  (∀ i, (∑ j, ∑ k, A i j k * y j * z k) = 0) ∧
  (∀ j, (∑ i, ∑ k, A i j k * x i * z k) = 0) ∧
  (∀ k, (∑ i, ∑ j, A i j k * x i * y j) = 0)

def hlTriFeasible {F I J K : Type} [CommRing F] [Fintype I] [Fintype J] [Fintype K]
    (A : I → J → K → F) : Prop :=
  ∃ x y z, x≠0 ∧ y≠0 ∧ z≠0 ∧ hlTriSlices A x y z

lemma hlTriFactorFirst {F I J K : Type} [CommRing F] [Fintype I] [Fintype J]
    [Fintype K] (A : I → J → K → F) (x : I → F) (y : J → F) (z : K → F) :
    hlTri A x y z = ∑ i, x i*(∑ j, ∑ k, A i j k * y j * z k) := by
  simp only [hlTri]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma hlTriFactorSecond {F I J K : Type} [CommRing F] [Fintype I] [Fintype J]
    [Fintype K] (A : I → J → K → F) (x : I → F) (y : J → F) (z : K → F) :
    hlTri A x y z = ∑ j, y j*(∑ i, ∑ k, A i j k * x i * z k) := by
  simp only [hlTri]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma hlTriFactorThird {F I J K : Type} [CommRing F] [Fintype I] [Fintype J]
    [Fintype K] (A : I → J → K → F) (x : I → F) (y : J → F) (z : K → F) :
    hlTri A x y z = ∑ k, z k*(∑ i, ∑ j, A i j k * x i * y j) := by
  simp only [hlTri]
  simp_rw [show ∀ i, (∑ j, ∑ k, A i j k *(x i*y j*z k)) =
    ∑ k, ∑ j, A i j k *(x i*y j*z k) by intro i; rw [Finset.sum_comm]]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma hlTriSlicesIff {F I J K : Type} [CommRing F] [Fintype I] [Fintype J]
    [Fintype K] (A : I → J → K → F) (x : I → F) (y : J → F) (z : K → F) :
    hlTriSlices A x y z ↔
      (∀ u, hlTri A u y z=0) ∧ (∀ v, hlTri A x v z=0) ∧ (∀ w, hlTri A x y w=0) := by
  classical
  constructor
  · rintro ⟨h1,h2,h3⟩
    refine ⟨?_,?_,?_⟩
    · intro u
      simp [hlTriFactorFirst,h1]
    · intro v
      simp [hlTriFactorSecond,h2]
    · intro w
      simp [hlTriFactorThird,h3]
  · rintro ⟨h1,h2,h3⟩
    refine ⟨?_,?_,?_⟩
    · intro i
      simpa [hlTriFactorFirst,Pi.single_apply,ite_mul] using h1 (Pi.single i 1)
    · intro j
      simpa [hlTriFactorSecond,Pi.single_apply,ite_mul] using h2 (Pi.single j 1)
    · intro k
      simpa [hlTriFactorThird,Pi.single_apply,ite_mul] using h3 (Pi.single k 1)

def hlTriBlock {I J K : Type} (A : I → J → K → ℝ) :
    I ⊕ I → J ⊕ J → K ⊕ K → ℝ
  | .inl i,.inl j,.inl k => A i j k
  | .inl i,.inr j,.inr k => -A i j k
  | .inr i,.inl j,.inr k => A i j k
  | .inr i,.inr j,.inl k => A i j k
  | _,_,_ => 0

def hlSignedJoin {X : Type} (u : X ⊕ X → ℝ) (i : X) : ℂ :=
  ⟨u (.inl i),-u (.inr i)⟩

def hlSignedSplit {X : Type} (x : X → ℂ) : X ⊕ X → ℝ :=
  Sum.elim (fun i => (x i).re) (fun i => -(x i).im)

lemma hlSignedJoinSplit {X : Type} (x : X → ℂ) : hlSignedJoin (hlSignedSplit x) = x := by
  funext i
  apply Complex.ext <;> simp [hlSignedJoin,hlSignedSplit]

lemma hlSignedSplitJoin {X : Type} (u : X ⊕ X → ℝ) : hlSignedSplit (hlSignedJoin u)=u := by
  funext i
  cases i <;> simp [hlSignedJoin,hlSignedSplit]

lemma hlSignedJoinNonzero {X : Type} (u : X ⊕ X → ℝ) :
    hlSignedJoin u ≠ 0 ↔ u ≠ 0 := by
  constructor
  · intro h e
    apply h
    subst u
    funext i
    apply Complex.ext <;> simp [hlSignedJoin]
  · intro h e
    apply h
    rw [←hlSignedSplitJoin u,e]
    funext i
    cases i <;> simp [hlSignedSplit]

lemma hlTriBlockCorrect {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (A : I → J → K → ℝ) (x : I ⊕ I → ℝ) (y : J ⊕ J → ℝ) (z : K ⊕ K → ℝ) :
    hlTri (hlTriBlock A) x y z =
      (hlTri (fun i j k => (A i j k : ℂ)) (hlSignedJoin x) (hlJoinComplex y) (hlJoinComplex z)).re := by
  simp only [hlTri,Fintype.sum_sum_type,hlTriBlock,zero_mul,Finset.sum_const_zero,
    zero_add,add_zero,Complex.re_sum]
  simp_rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp [hlSignedJoin,hlJoinComplex,Complex.mul_re,Complex.mul_im] <;> ring

lemma hlTriMulFirst {F I J K : Type} [CommRing F] [Fintype I] [Fintype J] [Fintype K]
    (A : I → J → K → F) (x : I → F) (y : J → F) (z : K → F) (c : F) :
    hlTri A (fun i => c*x i) y z = c*hlTri A x y z := by
  simp only [hlTri]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma hlTriMulSecond {F I J K : Type} [CommRing F] [Fintype I] [Fintype J] [Fintype K]
    (A : I → J → K → F) (x : I → F) (y : J → F) (z : K → F) (c : F) :
    hlTri A x (fun j => c*y j) z = c*hlTri A x y z := by
  simp only [hlTri]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma hlTriMulThird {F I J K : Type} [CommRing F] [Fintype I] [Fintype J] [Fintype K]
    (A : I → J → K → F) (x : I → F) (y : J → F) (z : K → F) (c : F) :
    hlTri A x y (fun k => c*z k) = c*hlTri A x y z := by
  simp only [hlTri]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma hlReIMulZero {A : ℂ} (hre : A.re=0) (him : (Complex.I*A).re=0) : A=0 := by
  apply Complex.ext
  · exact hre
  · simpa [Complex.mul_re] using him

def hlTriRealification : Prop :=
  ∀ l m n : ℕ, ∀ A : Fin l → Fin m → Fin n → ℝ,
    hlTriFeasible (hlTriBlock A) ↔ hlTriFeasible (fun i j k => (A i j k : ℂ))

theorem hlProveTriRealification : hlTriRealification := by
  intro l m n A
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,hB⟩
    obtain ⟨h1,h2,h3⟩ := (hlTriSlicesIff _ _ _ _).mp hB
    refine ⟨hlSignedJoin x,hlJoinComplex y,hlJoinComplex z,
      (hlSignedJoinNonzero x).mpr hx,(hlJoinComplexNonzero y).mpr hy,
      (hlJoinComplexNonzero z).mpr hz,(hlTriSlicesIff _ _ _ _).mpr ?_⟩
    refine ⟨?_,?_ ,?_⟩
    · intro u
      have e1 := h1 (hlSignedSplit u)
      have e2 := h1 (hlSignedSplit (fun i => Complex.I*u i))
      rw [hlTriBlockCorrect,hlSignedJoinSplit] at e1
      rw [hlTriBlockCorrect,hlSignedJoinSplit,hlTriMulFirst] at e2
      exact hlReIMulZero e1 e2
    · intro v
      have e1 := h2 (hlSplitComplex v)
      have e2 := h2 (hlSplitComplex (fun i => Complex.I*v i))
      rw [hlTriBlockCorrect,hlJoinSplitComplex] at e1
      rw [hlTriBlockCorrect,hlJoinSplitComplex,hlTriMulSecond] at e2
      exact hlReIMulZero e1 e2
    · intro w
      have e1 := h3 (hlSplitComplex w)
      have e2 := h3 (hlSplitComplex (fun i => Complex.I*w i))
      rw [hlTriBlockCorrect,hlJoinSplitComplex] at e1
      rw [hlTriBlockCorrect,hlJoinSplitComplex,hlTriMulThird] at e2
      exact hlReIMulZero e1 e2
  · rintro ⟨x,y,z,hx,hy,hz,hA⟩
    obtain ⟨h1,h2,h3⟩ := (hlTriSlicesIff _ _ _ _).mp hA
    refine ⟨hlSignedSplit x,hlSplitComplex y,hlSplitComplex z,
      (hlSignedJoinNonzero _).mp (by simpa only [hlSignedJoinSplit] using hx),
      (hlJoinComplexNonzero _).mp (by simpa only [hlJoinSplitComplex] using hy),
      (hlJoinComplexNonzero _).mp (by simpa only [hlJoinSplitComplex] using hz),
        (hlTriSlicesIff _ _ _ _).mpr ?_⟩
    refine ⟨?_,?_,?_⟩
    · intro u
      rw [hlTriBlockCorrect,hlJoinSplitComplex,hlJoinSplitComplex,h1]
      exact Complex.zero_re
    · intro v
      rw [hlTriBlockCorrect,hlSignedJoinSplit,hlJoinSplitComplex,h2]
      exact Complex.zero_re
    · intro w
      rw [hlTriBlockCorrect,hlSignedJoinSplit,hlJoinSplitComplex,h3]
      exact Complex.zero_re

open scoped BigOperators

def hlH3Bilinear {F : Type} [Field F] {n : ℕ}
    (A : Fin n → Fin n → F) (v w : Fin n → F) : F :=
  ∑ j, ∑ k, v j * A j k * w k

def hlH3FirstMinors {F : Type} [Field F] {n : ℕ}
    (u v : Fin (n+1) → F) : Prop :=
  ∀ i : Fin n, u 0 * v i.succ = u i.succ * v 0

def hlH3SPrime {F : Type} [Field F] {n m : ℕ}
    (A : Fin m → Fin (n+1) → Fin (n+1) → F)
    (u v w : Fin (n+1) → F) : Prop :=
  u≠0 ∧ v≠0 ∧ w≠0 ∧ (∀ i, hlH3Bilinear (A i) v w = 0) ∧
  hlH3FirstMinors u v ∧ hlH3FirstMinors u w

def hlH3S {F : Type} [Field F] {n m : ℕ}
    (A : Fin m → Fin (n+1) → Fin (n+1) → F)
    (u v w : Fin (n+1) → F) : Prop :=
  hlH3SPrime A u v w ∧ u 0*v 0=0 ∧ u 0*w 0=0

lemma hlH3MinorsFirstZero {F : Type} [Field F] {n : ℕ}
    {u v : Fin (n+1) → F} (u0 : u 0=0) (hn : u≠0)
    (h : hlH3FirstMinors u v) : v 0=0 := by
  by_contra hnv
  apply hn
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact u0
  · have hh := h j
    rw [u0,zero_mul] at hh
    exact ((mul_eq_zero.mp hh.symm).resolve_right hnv)

theorem hlH3Claim1 {F : Type} [Field F] {n m : ℕ}
    {A : Fin m → Fin (n+1) → Fin (n+1) → F} {u v w : Fin (n+1) → F}
    (h : hlH3S A u v w) : u 0=0 ∧ v 0=0 ∧ w 0=0 := by
  rcases h with ⟨⟨hu,hv,hw,_,hmv,hmw⟩,huv,_⟩
  by_cases hu0 : u 0=0
  · exact ⟨hu0,hlH3MinorsFirstZero hu0 hu hmv,hlH3MinorsFirstZero hu0 hu hmw⟩
  · have hv0 := (mul_eq_zero.mp huv).resolve_left hu0
    have hm' : hlH3FirstMinors v u := by
      intro i
      simpa only [mul_comm] using (hmv i).symm
    exact False.elim (hu0 (hlH3MinorsFirstZero hv0 hv hm'))

lemma hlH3MinorsProportional {F : Type} [Field F] {n : ℕ}
    {u v : Fin (n+1) → F} (h0 : u 0≠0) (hv : v≠0)
    (h : hlH3FirstMinors u v) : ∃ c : F, c≠0 ∧ ∀ i, v i = c * u i := by
  let c := v 0 / u 0
  have hc : c * u 0 = v 0 := div_mul_cancel₀ _ h0
  have hV : ∀ i, v i = c*u i := by
    intro i
    refine Fin.cases hc.symm (fun j => ?_) i
    apply mul_left_cancel₀ h0
    calc
      u 0*v j.succ = u j.succ * v 0 := h j
      _ = u 0*(c*u j.succ) := by rw [←hc]; ring
  refine ⟨c,?_,hV⟩
  intro cz
  apply hv
  ext i
  simp [hV i,cz]

theorem hlH3Claim2Proportional {F : Type} [Field F] {n m : ℕ}
    {A : Fin m → Fin (n+1) → Fin (n+1) → F}
    (hS : ¬ ∃ u v w, hlH3S A u v w)
    {u v w : Fin (n+1) → F} (h : hlH3SPrime A u v w) :
    ∃ c d : F, c≠0 ∧ d≠0 ∧ (∀ i, v i=c*u i) ∧ (∀ i, w i=d*u i) := by
  have hu0 : u 0≠0 := by
    intro he
    exact hS ⟨u,v,w,h,by simp [he],by simp [he]⟩
  rcases h with ⟨_,hv,hw,_,hmv,hmw⟩
  obtain ⟨c,hc,hec⟩ := hlH3MinorsProportional hu0 hv hmv
  obtain ⟨d,hd,hed⟩ := hlH3MinorsProportional hu0 hw hmw
  exact ⟨c,d,hc,hd,hec,hed⟩

theorem hlH3NoSBranch {F : Type} [Field F] {n m : ℕ}
    {A : Fin m → Fin (n+1) → Fin (n+1) → F} (hS : ¬∃ u v w, hlH3S A u v w) :
    (∃ u v w, hlH3SPrime A u v w) ↔
      ∃ x : Fin (n+1) → F, x≠0 ∧ ∀ i, hlH3Bilinear (A i) x x = 0 := by
  constructor
  · rintro ⟨u,v,w,h⟩
    obtain ⟨c,d,hc,hd,hec,hed⟩ := hlH3Claim2Proportional hS h
    rcases h with ⟨hu,_,_,hAvw,_,_⟩
    refine ⟨u,hu,fun i => ?_⟩
    have scale : hlH3Bilinear (A i) v w = (c*d) * hlH3Bilinear (A i) u u := by
      unfold hlH3Bilinear
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [hec,hed]
      ring
    rw [hAvw i] at scale
    exact ((mul_eq_zero.mp scale.symm).resolve_left (mul_ne_zero hc hd))
  · rintro ⟨x,hx,hA⟩
    exact ⟨x,x,x,hx,hx,hx,hA,fun i => mul_comm _ _,fun i => mul_comm _ _⟩

theorem hlH3LowerBlockExact {F : Type} [Field F] {n : ℕ}
    (A : Fin (n+1) → Fin (n+1) → F) (u v : Fin (n+1) → F)
    (hu : u 0=0) (hv : v 0=0) :
    hlH3Bilinear A u v =
      hlH3Bilinear (fun i j => A i.succ j.succ) (fun i => u i.succ) (fun j => v j.succ) := by
  unfold hlH3Bilinear
  rw [Fin.sum_univ_succ]
  simp only [hu,zero_mul,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  simp [hv]

def hlH3ThreeSquaresTensor (i j k : Fin 3) : ℝ :=
  if i=j ∧ i=k then 1 else 0

lemma hlH3SquareBilinearDiagonal (i : Fin 3) (v w : Fin 3 → ℝ) :
    hlH3Bilinear (hlH3ThreeSquaresTensor i) v w = v i*w i := by
  unfold hlH3Bilinear hlH3ThreeSquaresTensor
  simp [mul_ite,ite_mul,ite_and,Finset.sum_ite_eq,Finset.sum_ite_irrel,eq_comm]

theorem hlH3DroppingRowsChangesFeasibility :
    (∃ u v w : Fin 3 → ℝ, hlH3S (n:=2) hlH3ThreeSquaresTensor u v w) ∧
    (¬∃ x : Fin 3 → ℝ, x≠0 ∧ ∀ i, hlH3Bilinear (hlH3ThreeSquaresTensor i) x x=0) ∧
    (∃ x : Fin 2 → ℝ, x≠0 ∧ ∀ i : Fin 2,
      hlH3Bilinear (fun j k => hlH3ThreeSquaresTensor i.castSucc j.succ k.succ) x x=0) := by
  let v : Fin 3 → ℝ := ![0,1,0]
  let w : Fin 3 → ℝ := ![0,0,1]
  have hv : v≠0 := by
    intro h
    have e := congrFun h 1
    norm_num [v] at e
  have hw : w≠0 := by
    intro h
    have e := congrFun h 2
    norm_num [w] at e
  refine ⟨⟨v,v,w,⟨hv,hv,hw,fun i => ?_,fun j => ?_,fun j => ?_⟩,?_,?_⟩,?_,?_⟩
  · rw [hlH3SquareBilinearDiagonal]
    fin_cases i <;> norm_num [v,w]
  · simp [v]
  · simp [v,w]
  · simp [v]
  · simp [v,w]
  · rintro ⟨x,hx,h⟩
    apply hx
    funext i
    have e := h i
    rw [hlH3SquareBilinearDiagonal] at e
    exact (mul_eq_zero.mp e).elim id id
  · let x : Fin 2 → ℝ := ![0,1]
    have hx : x≠0 := by
      intro h
      have e := congrFun h 1
      norm_num [x] at e
    refine ⟨x,hx,fun i => ?_⟩
    fin_cases i <;> norm_num [x,hlH3Bilinear,hlH3ThreeSquaresTensor,Fin.sum_univ_two]

structure HlCayleyMatrix (F : Type) where
  a : F
  b : F
  c : F
  d : F

def hlCayleyDet {F : Type} [CommRing F] (M : HlCayleyMatrix F) : F :=
  M.a*M.d-M.b*M.c

def hlCayleyMix {F : Type} [CommRing F] (s t : F) (A B : HlCayleyMatrix F) :
    HlCayleyMatrix F :=
  ⟨s*A.a+t*B.a, s*A.b+t*B.b, s*A.c+t*B.c, s*A.d+t*B.d⟩

def hlCayleyCross {F : Type} [CommRing F] (M B : HlCayleyMatrix F) : F :=
  M.a*B.d+M.d*B.a-M.b*B.c-M.c*B.b

def hlCayleyDot {F : Type} [CommRing F] (B : HlCayleyMatrix F) (y z : F×F) : F :=
  z.1*(B.a*y.1+B.b*y.2) + z.2*(B.c*y.1+B.d*y.2)

def hlCayleyRight {F : Type} [CommRing F] (M : HlCayleyMatrix F) (y : F×F) : Prop :=
  M.a*y.1+M.b*y.2=0 ∧ M.c*y.1+M.d*y.2=0

def hlCayleyLeft {F : Type} [CommRing F] (M : HlCayleyMatrix F) (z : F×F) : Prop :=
  M.a*z.1+M.c*z.2=0 ∧ M.b*z.1+M.d*z.2=0

def hlCayleyNV {F : Type} [Zero F] (v : F×F) : Prop := v.1≠0 ∨ v.2≠0

def hlCayleyFlipCols {F : Type} (M : HlCayleyMatrix F) : HlCayleyMatrix F :=
  ⟨M.b,M.a,M.d,M.c⟩

def hlCayleyFlipRows {F : Type} (M : HlCayleyMatrix F) : HlCayleyMatrix F :=
  ⟨M.c,M.d,M.a,M.b⟩

lemma hlCayleyCrossSymm {F : Type} [CommRing F] (A B : HlCayleyMatrix F) :
    hlCayleyCross A B = hlCayleyCross B A := by
  unfold hlCayleyCross
  ring

lemma hlCayleyCrossCols {F : Type} [CommRing F] (A B : HlCayleyMatrix F) :
    hlCayleyCross (hlCayleyFlipCols A) (hlCayleyFlipCols B) = -hlCayleyCross A B := by
  unfold hlCayleyCross hlCayleyFlipCols
  ring

lemma hlCayleyCrossRows {F : Type} [CommRing F] (A B : HlCayleyMatrix F) :
    hlCayleyCross (hlCayleyFlipRows A) (hlCayleyFlipRows B) = -hlCayleyCross A B := by
  unfold hlCayleyCross hlCayleyFlipRows
  ring

lemma hlCayleyCross00 {F : Type} [Field F] {M B : HlCayleyMatrix F} {y z : F×F}
    (hy : hlCayleyRight M y) (hz : hlCayleyLeft M z)
    (ht : hlCayleyDot B y z=0) (h0 : y.1≠0) (h1 : z.1≠0) :
    hlCayleyCross M B=0 := by
  rcases hy with ⟨_,hy1⟩
  rcases hz with ⟨hz0,hz1⟩
  have e : y.1*z.1*hlCayleyCross M B=0 := by
    unfold hlCayleyCross hlCayleyDot at *
    linear_combination M.d*ht - (z.1*B.b+z.2*B.d)*hy1 - y.1*B.c*hz1 + y.1*B.d*hz0
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero h0 h1)

lemma hlCayleyCrossOfKernel {F : Type} [Field F] {M B : HlCayleyMatrix F} {y z : F×F}
    (hy0 : hlCayleyNV y) (hz0 : hlCayleyNV z)
    (hy : hlCayleyRight M y) (hz : hlCayleyLeft M z)
    (ht : hlCayleyDot B y z=0) : hlCayleyCross M B=0 := by
  have hYCol : hlCayleyRight (hlCayleyFlipCols M) y.swap := by
    simpa only [hlCayleyRight,hlCayleyFlipCols,Prod.swap,add_comm] using hy
  have hZCol : hlCayleyLeft (hlCayleyFlipCols M) z := ⟨hz.2,hz.1⟩
  have hTCol : hlCayleyDot (hlCayleyFlipCols B) y.swap z=0 := by
    simpa only [hlCayleyDot,hlCayleyFlipCols,Prod.swap,add_comm] using ht
  have hYRow : hlCayleyRight (hlCayleyFlipRows M) y := ⟨hy.2,hy.1⟩
  have hZRow : hlCayleyLeft (hlCayleyFlipRows M) z.swap := by
    simpa only [hlCayleyLeft,hlCayleyFlipRows,Prod.swap,add_comm] using hz
  have hTRow : hlCayleyDot (hlCayleyFlipRows B) y z.swap=0 := by
    simpa only [hlCayleyDot,hlCayleyFlipRows,Prod.swap,add_comm] using ht
  rcases hy0 with hy0|hy0 <;> rcases hz0 with hz0|hz0
  · exact hlCayleyCross00 hy hz ht hy0 hz0
  · simpa only [hlCayleyCrossRows,neg_eq_zero] using hlCayleyCross00 hYRow hZRow hTRow hy0 hz0
  · simpa only [hlCayleyCrossCols,neg_eq_zero] using hlCayleyCross00 hYCol hZCol hTCol hy0 hz0
  · have hY : hlCayleyRight (hlCayleyFlipRows (hlCayleyFlipCols M)) y.swap := ⟨hYCol.2,hYCol.1⟩
    have hZ : hlCayleyLeft (hlCayleyFlipRows (hlCayleyFlipCols M)) z.swap := by
      simpa only [hlCayleyLeft,hlCayleyFlipRows,Prod.swap,add_comm] using hZCol
    have hT : hlCayleyDot (hlCayleyFlipRows (hlCayleyFlipCols B)) y.swap z.swap=0 := by
      simpa only [hlCayleyDot,hlCayleyFlipRows,Prod.swap,add_comm] using hTCol
    simpa only [hlCayleyCrossRows,hlCayleyCrossCols,neg_neg] using hlCayleyCross00 hY hZ hT hy0 hz0

lemma hlCayleyAnnihilator {F : Type} [Field F] (a b : F) :
    ∃ z : F×F, hlCayleyNV z ∧ z.1*a+z.2*b=0 := by
  by_cases hb : b=0
  · exact ⟨(0,1),Or.inr one_ne_zero,by simp [hb]⟩
  · exact ⟨(b,-a),Or.inl hb,by dsimp; ring⟩

lemma hlCayleyRankZero {F : Type} [Field F] (A B : HlCayleyMatrix F)
    (x : F×F) (hx : hlCayleyNV x)
    (hA : x.1*A.a+x.2*B.a=0) (hC : x.1*A.c+x.2*B.c=0) :
    ∃ z : F×F, hlCayleyNV z ∧ hlCayleyDot A (1,0) z=0 ∧ hlCayleyDot B (1,0) z=0 := by
  rcases hx with hx|hx
  · obtain ⟨z,hz,hB⟩ := hlCayleyAnnihilator B.a B.c
    refine ⟨z,hz,?_,by simpa [hlCayleyDot] using hB⟩
    have e : x.1*(z.1*A.a+z.2*A.c)=0 := by
      linear_combination z.1*hA+z.2*hC-x.2*hB
    simpa [hlCayleyDot] using (mul_eq_zero.mp e).resolve_left hx
  · obtain ⟨z,hz,hA'⟩ := hlCayleyAnnihilator A.a A.c
    refine ⟨z,hz,by simpa [hlCayleyDot] using hA',?_⟩
    have e : x.2*(z.1*B.a+z.2*B.c)=0 := by
      linear_combination z.1*hA+z.2*hC-x.1*hA'
    simpa [hlCayleyDot] using (mul_eq_zero.mp e).resolve_left hx
lemma hlCayleyKernelsOfCross {F : Type} [Field F] (A B : HlCayleyMatrix F)
    (x : F×F) (hx : hlCayleyNV x)
    (hdet : hlCayleyDet (hlCayleyMix x.1 x.2 A B)=0)
    (hA : hlCayleyCross (hlCayleyMix x.1 x.2 A B) A=0)
    (hB : hlCayleyCross (hlCayleyMix x.1 x.2 A B) B=0) :
    ∃ y z : F×F, hlCayleyNV y ∧ hlCayleyNV z ∧
      hlCayleyRight (hlCayleyMix x.1 x.2 A B) y ∧
      hlCayleyLeft (hlCayleyMix x.1 x.2 A B) z ∧
      hlCayleyDot A y z=0 ∧ hlCayleyDot B y z=0 := by
  let M := hlCayleyMix x.1 x.2 A B
  change hlCayleyDet M=0 at hdet
  change hlCayleyCross M A=0 at hA
  change hlCayleyCross M B=0 at hB
  change ∃ y z : F×F, hlCayleyNV y ∧ hlCayleyNV z ∧ hlCayleyRight M y ∧
    hlCayleyLeft M z ∧ hlCayleyDot A y z=0 ∧ hlCayleyDot B y z=0
  let y₀ : F×F := (M.d,-M.c)
  let y₁ : F×F := (-M.b,M.a)
  let z₀ : F×F := (M.d,-M.b)
  let z₁ : F×F := (-M.c,M.a)
  have hy₀ : hlCayleyRight M y₀ := by
    unfold hlCayleyRight
    constructor
    · unfold hlCayleyDet at hdet
      dsimp [y₀]
      linear_combination hdet
    · dsimp [y₀]
      ring
  have hy₁ : hlCayleyRight M y₁ := by
    unfold hlCayleyRight
    constructor
    · dsimp [y₁]
      ring
    · unfold hlCayleyDet at hdet
      dsimp [y₁]
      linear_combination hdet
  have hz₀ : hlCayleyLeft M z₀ := by
    unfold hlCayleyLeft
    constructor
    · unfold hlCayleyDet at hdet
      dsimp [z₀]
      linear_combination hdet
    · dsimp [z₀]
      ring
  have hz₁ : hlCayleyLeft M z₁ := by
    unfold hlCayleyLeft
    constructor
    · dsimp [z₁]
      ring
    · unfold hlCayleyDet at hdet
      dsimp [z₁]
      linear_combination hdet
  have h11 (C : HlCayleyMatrix F) (hC : hlCayleyCross M C=0) : hlCayleyDot C y₁ z₁=0 := by
    unfold hlCayleyDot hlCayleyCross hlCayleyDet at *
    dsimp [y₁,z₁]
    linear_combination M.a*hC-C.a*hdet
  have h10 (C : HlCayleyMatrix F) (hC : hlCayleyCross M C=0) : hlCayleyDot C y₁ z₀=0 := by
    unfold hlCayleyDot hlCayleyCross hlCayleyDet at *
    dsimp [y₁,z₀]
    linear_combination -M.b*hC+C.b*hdet
  have h01 (C : HlCayleyMatrix F) (hC : hlCayleyCross M C=0) : hlCayleyDot C y₀ z₁=0 := by
    unfold hlCayleyDot hlCayleyCross hlCayleyDet at *
    dsimp [y₀,z₁]
    linear_combination -M.c*hC+C.c*hdet
  have h00 (C : HlCayleyMatrix F) (hC : hlCayleyCross M C=0) : hlCayleyDot C y₀ z₀=0 := by
    unfold hlCayleyDot hlCayleyCross hlCayleyDet at *
    dsimp [y₀,z₀]
    linear_combination M.d*hC-C.d*hdet
  by_cases ha : M.a=0
  · by_cases hb : M.b=0
    · by_cases hc : M.c=0
      · by_cases hd : M.d=0
        · obtain ⟨z,hz,hAz,hBz⟩ := hlCayleyRankZero A B x hx ha hc
          exact ⟨(1,0),z,Or.inl one_ne_zero,hz,by simp [hlCayleyRight,ha,hc],
            by simp [hlCayleyLeft,ha,hb,hc,hd],hAz,hBz⟩
        · exact ⟨y₀,z₀,Or.inl hd,Or.inl hd,hy₀,hz₀,h00 A hA,h00 B hB⟩
      · exact ⟨y₀,z₁,Or.inr (neg_ne_zero.mpr hc),Or.inl (neg_ne_zero.mpr hc),hy₀,hz₁,h01 A hA,h01 B hB⟩
    · exact ⟨y₁,z₀,Or.inl (neg_ne_zero.mpr hb),Or.inr (neg_ne_zero.mpr hb),hy₁,hz₀,h10 A hA,h10 B hB⟩
  · exact ⟨y₁,z₁,Or.inr ha,Or.inr ha,hy₁,hz₁,h11 A hA,h11 B hB⟩

lemma hlCayleyDetDisc {F : Type} [Field F] [CharZero F] (A B : HlCayleyMatrix F) :
    (1/4:F)*(hlCayleyDet (hlCayleyMix 1 1 A B)-hlCayleyDet (hlCayleyMix 1 (-1) A B))^2
      -4*hlCayleyDet A*hlCayleyDet B =
    (hlCayleyCross A B)^2-4*hlCayleyDet A*hlCayleyDet B := by
  unfold hlCayleyDet hlCayleyMix hlCayleyCross
  ring

lemma hlCayleyBinaryDerivatives {F : Type} [Field F] [CharZero F] (a c d : F) :
    c^2-4*a*d=0 ↔ ∃ x : F×F, hlCayleyNV x ∧
      2*a*x.1+c*x.2=0 ∧ c*x.1+2*d*x.2=0 := by
  constructor
  · intro h
    by_cases ha : a=0
    · have hc : c=0 := by
        have hh : c*c=0 := by simpa [ha,pow_two] using h
        exact (mul_eq_zero.mp hh).elim id id
      exact ⟨(1,0),Or.inl one_ne_zero,by simp [ha,hc],by simp [ha,hc]⟩
    · refine ⟨(-c,2*a),Or.inr (mul_ne_zero (by norm_num) ha),by dsimp; ring,?_⟩
      dsimp
      linear_combination -h
  · rintro ⟨x,hx,h1,h2⟩
    rcases hx with hx|hx
    · have e : x.1*(c^2-4*a*d)=0 := by linear_combination c*h2-2*d*h1
      exact (mul_eq_zero.mp e).resolve_left hx
    · have e : x.2*(c^2-4*a*d)=0 := by linear_combination c*h1-2*a*h2
      exact (mul_eq_zero.mp e).resolve_left hx

lemma hlCayleyDerivatives {F : Type} [Field F] (A B : HlCayleyMatrix F) (x : F×F) :
    hlCayleyCross (hlCayleyMix x.1 x.2 A B) A =
        2*hlCayleyDet A*x.1+hlCayleyCross A B*x.2 ∧
    hlCayleyCross (hlCayleyMix x.1 x.2 A B) B =
        hlCayleyCross A B*x.1+2*hlCayleyDet B*x.2 := by
  unfold hlCayleyCross hlCayleyMix hlCayleyDet
  constructor <;> ring

lemma hlCayleyStationaryMatrix {F : Type} [Field F] [CharZero F]
    (A B : HlCayleyMatrix F) :
    (∃ x y z : F×F, hlCayleyNV x ∧ hlCayleyNV y ∧ hlCayleyNV z ∧
      hlCayleyRight (hlCayleyMix x.1 x.2 A B) y ∧
      hlCayleyLeft (hlCayleyMix x.1 x.2 A B) z ∧
      hlCayleyDot A y z=0 ∧ hlCayleyDot B y z=0) ↔
    (1/4:F)*(hlCayleyDet (hlCayleyMix 1 1 A B)-hlCayleyDet (hlCayleyMix 1 (-1) A B))^2
      -4*hlCayleyDet A*hlCayleyDet B=0 := by
  rw [hlCayleyDetDisc,hlCayleyBinaryDerivatives (hlCayleyDet A) (hlCayleyCross A B) (hlCayleyDet B)]
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,hR,hL,hA,hB⟩
    have dA := hlCayleyCrossOfKernel hy hz hR hL hA
    have dB := hlCayleyCrossOfKernel hy hz hR hL hB
    rw [(hlCayleyDerivatives A B x).1] at dA
    rw [(hlCayleyDerivatives A B x).2] at dB
    exact ⟨x,hx,dA,dB⟩
  · rintro ⟨x,hx,dA,dB⟩
    have hdet : hlCayleyDet (hlCayleyMix x.1 x.2 A B)=0 := by
      have e : 2*hlCayleyDet (hlCayleyMix x.1 x.2 A B)=0 := by
        unfold hlCayleyDet hlCayleyCross hlCayleyMix at *
        linear_combination x.1*dA+x.2*dB
      exact (mul_eq_zero.mp e).resolve_left (by norm_num)
    rw [←(hlCayleyDerivatives A B x).1] at dA
    rw [←(hlCayleyDerivatives A B x).2] at dB
    obtain ⟨y,z,hy,hz,hR,hL,hAz,hBz⟩ := hlCayleyKernelsOfCross A B x hx hdet dA dB
    exact ⟨x,y,z,hx,hy,hz,hR,hL,hAz,hBz⟩

def hlCayleySlice (A : Fin 2 → Fin 2 → Fin 2 → ℂ) (i : Fin 2) : HlCayleyMatrix ℂ :=
  ⟨A i 0 0,A i 1 0,A i 0 1,A i 1 1⟩

noncomputable def hlCayleyPrintedDet (A : Fin 2 → Fin 2 → Fin 2 → ℂ) : ℂ :=
  (1/4)*(hlCayleyDet (hlCayleyMix 1 1 (hlCayleySlice A 0) (hlCayleySlice A 1)) -
    hlCayleyDet (hlCayleyMix 1 (-1) (hlCayleySlice A 0) (hlCayleySlice A 1)))^2 -
    4*hlCayleyDet (hlCayleySlice A 0)*hlCayleyDet (hlCayleySlice A 1)

def hlCayleyPrintedEqs (A : Fin 2 → Fin 2 → Fin 2 → ℂ) (x y z : ℂ × ℂ) : Prop :=
  A 0 0 0*x.1*y.1+A 0 1 0*x.1*y.2+A 1 0 0*x.2*y.1+A 1 1 0*x.2*y.2=0 ∧
  A 0 0 1*x.1*y.1+A 0 1 1*x.1*y.2+A 1 0 1*x.2*y.1+A 1 1 1*x.2*y.2=0 ∧
  A 0 0 0*x.1*z.1+A 0 0 1*x.1*z.2+A 1 0 0*x.2*z.1+A 1 0 1*x.2*z.2=0 ∧
  A 0 1 0*x.1*z.1+A 0 1 1*x.1*z.2+A 1 1 0*x.2*z.1+A 1 1 1*x.2*z.2=0 ∧
  A 0 0 0*y.1*z.1+A 0 0 1*y.1*z.2+A 0 1 0*y.2*z.1+A 0 1 1*y.2*z.2=0 ∧
  A 1 0 0*y.1*z.1+A 1 0 1*y.1*z.2+A 1 1 0*y.2*z.1+A 1 1 1*y.2*z.2=0

def hlCayleyPrintedExample : Prop :=
  ∀ A : Fin 2 → Fin 2 → Fin 2 → ℂ,
    (∃ x y z : ℂ × ℂ, hlCayleyNV x ∧ hlCayleyNV y ∧ hlCayleyNV z ∧ hlCayleyPrintedEqs A x y z) ↔
      hlCayleyPrintedDet A=0

theorem hlProveCayleyPrintedExample : hlCayleyPrintedExample := by
  intro A
  have h := hlCayleyStationaryMatrix (hlCayleySlice A 0) (hlCayleySlice A 1)
  change _ ↔ hlCayleyPrintedDet A=0 at h
  rw [←h]
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,e1,e2,e3,e4,e5,e6⟩
    refine ⟨x,y,z,hx,hy,hz,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;>
      simp only [hlCayleyRight,hlCayleyLeft,hlCayleyDot,hlCayleyMix,hlCayleySlice]
    · linear_combination e1
    · linear_combination e2
    · linear_combination e3
    · linear_combination e4
    · linear_combination e5
    · linear_combination e6
  · rintro ⟨x,y,z,hx,hy,hz,⟨e1,e2⟩,⟨e3,e4⟩,e5,e6⟩
    refine ⟨x,y,z,hx,hy,hz,?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [hlCayleyDot,hlCayleyMix,hlCayleySlice] at *
    · linear_combination e1
    · linear_combination e2
    · linear_combination e3
    · linear_combination e4
    · linear_combination e5
    · linear_combination e6

open scoped BigOperators

def hlPermanent {R : Type} [CommRing R] {n : ℕ} (A : Fin n → Fin n → R) : R :=
  ∑ p : Equiv.Perm (Fin n), ∏ i, A i (p i)

def hlCombDetFour {R : Type} [CommRing R] {n : ℕ}
    (A : Fin n → Fin n → Fin n → Fin n → R) : R :=
  ∑ q : Equiv.Perm (Fin n), ∑ p : Equiv.Perm (Fin n), ∑ r : Equiv.Perm (Fin n),
    ((Equiv.Perm.sign (p*q*r) : ℤ) : R) * ∏ i, A i (p i) (q i) (r i)

def hlPermanentTensor {R : Type} [CommRing R] {n : ℕ}
    (A : Fin n → Fin n → R) (i j k l : Fin n) : R :=
  if i=k ∧ j=l then A i j else 0

lemma hlPermanentTensorSlice {R : Type} [CommRing R] {n : ℕ}
    (A : Fin n → Fin n → R) (p q r : Equiv.Perm (Fin n))
    (h : q ≠ 1 ∨ r ≠ p) :
    (∏ i, hlPermanentTensor A i (p i) (q i) (r i)) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, i ≠ q i ∨ p i ≠ r i := by
    by_contra! H
    rcases h with h | h
    · exact h (Equiv.ext (fun i => (H i).1.symm))
    · exact h (Equiv.ext (fun i => (H i).2.symm))
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hz : hlPermanentTensor A i (p i) (q i) (r i) = 0 :=
    if_neg (fun hh => hi.elim (fun e => e hh.1) (fun e => e hh.2))
  rw [hz,zero_mul]

theorem hlProvePermanentEmbedding {R : Type} [CommRing R] {n : ℕ}
    (A : Fin n → Fin n → R) : hlCombDetFour (hlPermanentTensor A) = hlPermanent A := by
  unfold hlCombDetFour hlPermanent
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_eq_single p]
    · simp [hlPermanentTensor]
    · intro r hr hrp
      rw [hlPermanentTensorSlice A p 1 r (Or.inr hrp),mul_zero]
    · intro hn
      exact False.elim (hn (Finset.mem_univ p))
  · intro q hq hq1
    apply Finset.sum_eq_zero
    intro p hp
    apply Finset.sum_eq_zero
    intro r hr
    rw [hlPermanentTensorSlice A p q r (Or.inl hq1),mul_zero]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

theorem hlPermanentTensorBinary {n : ℕ} (A : Fin n → Fin n → ℤ)
    (h : ∀ i j, A i j=0 ∨ A i j=1) :
    ∀ i j k l, hlPermanentTensor A i j k l = 0 ∨ hlPermanentTensor A i j k l = 1 := by
  intro i j k l
  unfold hlPermanentTensor
  split
  · exact h i j
  · exact Or.inl rfl

open scoped BigOperators

def hlRankTensor {R : Type} [CommRing R] (A : Fin 2 → Fin 2 → Fin 2 → R)
    (r : ℕ) : Prop :=
  ∃ (u v w : Fin r → Fin 2 → R), ∀ i j k,
    A i j k = ∑ p, u p i * v p j * w p k

noncomputable def hlTensorRank {R : Type} [CommRing R]
    (A : Fin 2 → Fin 2 → Fin 2 → R) : ℕ :=
  sInf {r | hlRankTensor A r}

def hlRankExample {R : Type} [CommRing R] : Fin 2 → Fin 2 → Fin 2 → R :=
  ![![![2,0],![0,-4]],![![0,4],![-4,0]]]

def hlDetTwo {R : Type} [CommRing R] (A : Fin 2 → Fin 2 → R) : R :=
  A 0 0*A 1 1-A 0 1*A 1 0

lemma hlDetRankOne {R : Type} [CommRing R] (s : R) (v w : Fin 2 → R) :
    hlDetTwo (fun i j => s*v i*w j) = 0 := by
  unfold hlDetTwo
  ring

lemma hlNoRatSqrtTwo (q : ℚ) (h : q^2=2) : False := by
  have e : ((q.num : ℚ)/(q.den : ℚ))^2=2 := by
    rwa [Rat.num_div_den]
  have hqd : (q.den:ℚ)≠0 := by exact_mod_cast q.den_nz
  field_simp at e
  have eZ : q.num^2 = 2*(q.den:ℤ)^2 := by rw [mul_comm (2:ℤ)]; exact_mod_cast e
  have eN : q.num.natAbs^2 = 2*q.den^2 := by
    simpa [Int.natAbs_pow,Int.natAbs_mul] using congrArg Int.natAbs eZ
  have hnum : 2 ∣ q.num.natAbs :=
    Nat.prime_two.dvd_of_dvd_pow (eN.symm ▸ dvd_mul_right 2 _)
  have hnum' := hnum
  obtain ⟨k,hk⟩ := hnum'
  have hdenSq : q.den^2 = 2*k^2 := by
    rw [hk] at eN
    nlinarith
  have hden : 2 ∣ q.den :=
    Nat.prime_two.dvd_of_dvd_pow (hdenSq.symm ▸ dvd_mul_right 2 _)
  have hG := Nat.dvd_gcd hnum hden
  rw [q.reduced.gcd_eq_one] at hG
  omega

theorem hlRankExampleNoRatTwo : ¬ hlRankTensor (R:=ℚ) hlRankExample 2 := by
  rintro ⟨u,v,w,h⟩
  simp only [Fin.sum_univ_two] at h
  have aNonzero : u 0 0≠0 := by
    intro ha
    have hA0 : hlRankExample (R:=ℚ) 0 = (fun j k => u 1 0 * v 1 j * w 1 k) := by
      funext j k
      rw [h,ha,zero_mul,zero_mul,zero_add]
    have det0 := hlDetRankOne (u 1 0) (v 1) (w 1)
    rw [←hA0] at det0
    norm_num [hlDetTwo,hlRankExample] at det0
  let t := u 0 1/(u 0 0)
  have ht : t*u 0 0 = u 0 1 := div_mul_cancel₀ _ aNonzero
  have hSlice :
      (fun j k => hlRankExample (R:=ℚ) 1 j k - t*hlRankExample 0 j k) =
      (fun j k => (u 1 1-t*u 1 0)*v 1 j*w 1 k) := by
    funext j k
    rw [h 1 j k,h 0 j k,←ht]
    ring
  have d := hlDetRankOne (u 1 1-t*u 1 0) (v 1) (w 1)
  rw [←hSlice] at d
  norm_num [hlDetTwo,hlRankExample] at d
  exact hlNoRatSqrtTwo t (by nlinarith)

theorem hlRankExampleRealTwo : hlRankTensor (R:=ℝ) hlRankExample 2 := by
  let z : Fin 2 → ℝ := ![1,Real.sqrt 2]
  let w : Fin 2 → ℝ := ![1,-Real.sqrt 2]
  refine ⟨![w,z],![z,w],![w,z],?_⟩
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [hlRankExample,z,w,Fin.sum_univ_two]

lemma hlRankExampleFinite {R : Type} [CommRing R] : hlRankTensor (R:=R) hlRankExample 4 := by
  let a : Fin 2 → R := ![1,0]
  let b : Fin 2 → R := ![0,1]
  refine ⟨![a,a,b,b],![a,b,a,b],
    ![hlRankExample 0 0,hlRankExample 0 1,hlRankExample 1 0,hlRankExample 1 1],?_⟩
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_succ,hlRankExample,a,b]

lemma hlRankExampleNotSmall (r : ℕ) (hr : r≤2) :
    ¬ hlRankTensor (R:=ℚ) hlRankExample r := by
  interval_cases r
  · rintro ⟨u,v,w,h⟩
    have hh := h 0 0 0
    norm_num [hlRankExample] at hh
  · rintro ⟨u,v,w,h⟩
    apply hlRankExampleNoRatTwo
    refine ⟨![u 0,0],![v 0,0],![w 0,0],?_⟩
    intro i j k
    simpa [Fin.sum_univ_two,Fin.sum_univ_one] using h i j k
  · exact hlRankExampleNoRatTwo

def hlStrictRankExample : Prop :=
  ∃ A : Fin 2 → Fin 2 → Fin 2 → ℚ,
    hlTensorRank (fun i j k => (A i j k : ℝ)) < hlTensorRank A

theorem hlProveStrictRankExample : hlStrictRankExample := by
  refine ⟨hlRankExample,?_⟩
  have castEq : (fun i j k => (hlRankExample (R:=ℚ) i j k : ℝ)) = (hlRankExample (R:=ℝ)) := by
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [hlRankExample]
  rw [castEq]
  have hr : hlTensorRank (R:=ℝ) hlRankExample ≤ 2 := csInf_le' hlRankExampleRealTwo
  have hq : 2 < hlTensorRank (R:=ℚ) hlRankExample := by
    by_contra! hq
    apply hlRankExampleNotSmall _ hq
    exact csInf_mem (s := {r : ℕ | hlRankTensor (R:=ℚ) hlRankExample r})
      ⟨4,hlRankExampleFinite⟩
  omega

def hlRationalRankSystem : Prop :=
  ¬ ∃ a b c d : Fin 3 → ℚ,
    a 0*a 1*a 2+c 0*c 1*c 2=2 ∧
    a 0*a 2*b 1+c 0*c 2*d 1=0 ∧
    a 1*a 2*b 0+c 1*c 2*d 0=0 ∧
    a 2*b 0*b 1+c 2*d 0*d 1= -4 ∧
    a 0*a 1*b 2+c 0*c 1*d 2=0 ∧
    a 0*b 1*b 2+c 0*d 1*d 2= -4 ∧
    a 1*b 0*b 2+c 1*d 2*d 0=4 ∧
    b 0*b 1*b 2+d 0*d 1*d 2=0

theorem hlProveRationalRankSystem : hlRationalRankSystem := by
  rintro ⟨a,b,c,d,h0,h1,h2,h3,h4,h5,h6,h7⟩
  apply hlRankExampleNoRatTwo
  refine ⟨![![a 0,b 0],![c 0,d 0]],![![a 1,b 1],![c 1,d 1]],
    ![![a 2,b 2],![c 2,d 2]],?_⟩
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [hlRankExample,Fin.sum_univ_two] <;>
    ring_nf at * <;> linarith

open scoped BigOperators

noncomputable def hlQOneMinusGain (N : ℕ) : ℝ :=
  1-(Real.sqrt (1+1/((N:ℝ)*((N:ℝ)-1))))⁻¹

def hlGainAsymptotic : Prop :=
  ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ N : ℕ, M≤N →
    |hlQOneMinusGain N - 1/(2*(N:ℝ)*((N:ℝ)-1))| ≤ C/(N:ℝ)^4

theorem hlGainSQBound (x : ℝ) (hx : 0≤x) :
    |(1-(Real.sqrt (1+x))⁻¹) - x/2| ≤ x^2/2 := by
  let s := Real.sqrt (1+x)
  have hsq : s^2=1+x := Real.sq_sqrt (by linarith)
  have hS0 : 0≤s := Real.sqrt_nonneg _
  have hS : 1≤s := by nlinarith
  have hSpos : 0<s := by linarith
  have hxEq : x=(s-1)*(s+1) := by nlinarith
  have dec : 1-s⁻¹ = x/(s*(s+1)) := by
    have hnu : s≠0 := hSpos.ne'
    have hnu2 : s+1≠0 := by positivity
    field_simp
    nlinarith
  have hSminus : s-1≤x/2 := by
    have hmul := mul_nonneg (show 0≤s-1 by linarith) (show 0≤s-1 by linarith)
    nlinarith
  have hD : 2≤s*(s+1) := by nlinarith
  have hDpos : 0<s*(s+1) := by positivity
  have hDdiff : s*(s+1)-2 ≤ 2*x := by nlinarith
  have hsign : x/(s*(s+1))-x/2 ≤ 0 := by
    have he := div_le_div_of_nonneg_left hx (by norm_num : (0:ℝ)<2) hD
    linarith
  change |(1-s⁻¹)-x/2| ≤ _
  rw [dec,abs_of_nonpos hsign]
  have E : -(x/(s*(s+1))-x/2) = (x*(s*(s+1)-2))/(2*(s*(s+1))) := by
    field_simp
    ring
  rw [E]
  apply (div_le_iff₀ (by positivity : 0<2*(s*(s+1)))).mpr
  have first := mul_le_mul_of_nonneg_left hDdiff hx
  have second := mul_le_mul_of_nonneg_left hD (sq_nonneg x)
  nlinarith

theorem hlProveGainAsymptotic : hlGainAsymptotic := by
  refine ⟨2,by norm_num,2,?_⟩
  intro N hN
  have hn : (2:ℝ)≤N := by exact_mod_cast hN
  let t : ℝ := N
  have ht : 0<t := by
    dsimp [t]
    exact_mod_cast (show 0<N by omega)
  have ht1 : 0<t-1 := by dsimp [t]; linarith
  let x : ℝ := 1/(t*(t-1))
  have hx : 0≤x := by positivity
  have H := hlGainSQBound x hx
  have hscale : x ≤ 2/t^2 := by
    change 1/(t*(t-1)) ≤ 2/t^2
    have h0 : t^2≤2*(t*(t-1)) := by nlinarith
    exact (div_le_div_iff₀ (by positivity : 0<t*(t-1)) (by positivity : 0<t^2)).mpr (by linarith)
  have hsquare : x^2 ≤ (2/t^2)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hscale) (show 0≤2/t^2+x by positivity)]
  have eq0 : x/2 = 1/(2*t*(t-1)) := by
    unfold x
    field_simp
  have eq1 : (2/t^2)^2/2 = 2/t^4 := by
    field_simp
  unfold hlQOneMinusGain
  change |1-(Real.sqrt (1+x))⁻¹ - 1/(2*t*(t-1))| ≤ 2/t^4
  rw [←eq0,←eq1]
  linarith

noncomputable def hlNormViaSup {n m l : ℕ} (A : Fin n → Fin m → Fin l → ℝ) : ℝ :=
  sSup {p : ℝ | ∃ (u : Fin n → ℝ) (v : Fin m → ℝ) (w : Fin l → ℝ),
    u≠0 ∧ v≠0 ∧ w≠0 ∧
    p = |∑ i, ∑ j, ∑ k, A i j k*(u i*v j*w k)| /
      (Real.sqrt (∑ i, (u i)^2) * Real.sqrt (∑ j, (v j)^2) * Real.sqrt (∑ k, (w k)^2))}

theorem hlNormViaSupNonnegative {n m l : ℕ} (A : Fin n → Fin m → Fin l → ℝ) :
    0≤hlNormViaSup A := by
  unfold hlNormViaSup
  apply Real.sSup_nonneg
  rintro p ⟨u,v,w,_,_,_,rfl⟩
  positivity

theorem hlNegativeSpectralNoYes (σ : ℚ) (h : σ<0) :
    ∀ l m n : ℕ, ∀ A : Fin l → Fin m → Fin n → ℚ,
      hlNormViaSup (fun i j k => (A i j k : ℝ)) ≠ (σ : ℝ) := by
  intro l m n A hA
  have h0 := hlNormViaSupNonnegative (fun i j k => (A i j k : ℝ))
  rw [hA] at h0
  exact h.not_ge (by exact_mod_cast h0)
noncomputable def hlRationalSpectralNorm {n m l : ℕ} (A : Fin n → Fin m → Fin l → ℚ) : ℝ :=
  hlNormViaSup (fun i j k => (A i j k : ℝ))

def hlSpectralDecisionLanguage (σ : ℚ) : Set HlBits :=
  {s | ∃ n m l : ℕ, ∃ A : Fin n → Fin m → Fin l → ℚ,
    0<n ∧ 0<m ∧ 0<l ∧ s = hlRationalTensorBits A ∧ hlRationalSpectralNorm A = (σ : ℝ)}

def hlSpectralNormHardness : Prop :=
  ∀ σ : ℚ, σ≠0 → hlCookHard (hlSpectralDecisionLanguage σ)

theorem hlNegativeSpectralEmptyLanguage (σ : ℚ) (hσ : σ<0) :
    hlSpectralDecisionLanguage σ = ∅ := by
  ext s
  constructor
  · rintro ⟨n,m,l,A,_,_,_,_,ha⟩
    exact False.elim (hlNegativeSpectralNoYes σ hσ n m l A ha)
  · exact False.elim

theorem hlSpectralHardnessImpliesEmptyOracleCookHard (h : hlSpectralNormHardness) :
    hlCookHard ∅ := by
  rw [←hlNegativeSpectralEmptyLanguage (-1) (by norm_num)]
  exact h (-1) (by norm_num)

def hlSpectralApproximation (ε : ℕ → ℝ) : Prop :=
  ∃ f : HlBits → ℚ, Nonempty (Turing.TM2ComputableInPolyTime id hlEncodeRat f) ∧
    ∀ n m l : ℕ, 0<n → 0<m → 0<l → ∀ A : Fin n → Fin m → Fin l → ℚ,
      let B := hlRationalTensorBits A
      let value := hlRationalSpectralNorm A
      (1-ε B.length)*value ≤ (f B : ℝ) ∧ (f B : ℝ) ≤ value

def hlApproxSpectralHardness : Prop :=
  hlGainAsymptotic ∧ (¬hlPEqualsNP → ¬hlSpectralApproximation hlQOneMinusGain)

def hlEncodePaddedPrecision (x : HlBits × ℚ) : HlBits :=
  let q := x.2
  let m := (q.den + q.num.natAbs - 1) / q.num.natAbs
  hlBitPrefix x.1 ++ hlEncodeRat q ++ List.replicate m true

def hlSpectralFPTAS : Prop :=
  ∃ f : HlBits × ℚ → ℚ,
    Nonempty (Turing.TM2ComputableInPolyTime hlEncodePaddedPrecision hlEncodeRat f) ∧
    ∀ n m l : ℕ, 0<n → 0<m → 0<l → ∀ A : Fin n → Fin m → Fin l → ℚ,
      ∀ ε : ℚ, 0<ε → ε<1 →
        let B := hlRationalTensorBits A
        let value := hlRationalSpectralNorm A
        (1-(ε : ℝ))*value ≤ (f (B,ε) : ℝ) ∧ (f (B,ε) : ℝ) ≤ value

def hlNoSpectralFPTAS : Prop := ¬hlPEqualsNP → ¬hlSpectralFPTAS

def hlIndexChecks (v : ℕ) (a : ℕ → ℝ) : Set ℕ :=
  {l | 1≤l ∧ l≤v ∧ a l≤1}

def hlPrintedLargestReturnsClique : Prop :=
  ∀ (v ω : ℕ) (a : ℕ → ℝ), 1≤ω → ω≤v →
    (∀ l : ℕ, 1≤l → l≤v → (a l≤1 ↔ ω≤l)) →
    IsGreatest (hlIndexChecks v a) ω

theorem hlRefutePrintedLargestReturnsClique : ¬hlPrintedLargestReturnsClique := by
  intro h
  let a : ℕ → ℝ := fun l => Real.sqrt (1/(l:ℝ))
  have ha (l : ℕ) (hl : 1≤l) : a l≤1 := by
    have hℓ : (1:ℝ)≤l := by exact_mod_cast hl
    have hfrac : 1/(l:ℝ)≤1 := by
      apply (div_le_iff₀ (by positivity : 0<(l:ℝ))).mpr
      simpa using hℓ
    simpa [a] using Real.sqrt_le_sqrt hfrac
  have hclaim := h 2 1 a (by norm_num) (by norm_num) (fun l hl _ => ⟨fun _ => hl,fun _ => ha l hl⟩)
  have h2 : 2 ∈ hlIndexChecks 2 a := ⟨by norm_num,le_rfl,ha 2 (by norm_num)⟩
  have hfalse : (2:ℕ)≤1 := hclaim.2 h2
  norm_num at hfalse

theorem hlActualIndexExtrema (v ω : ℕ) (a : ℕ → ℝ) (hω : 1≤ω) (hv : ω≤v)
    (h : ∀ l : ℕ, 1≤l → l≤v → (a l≤1 ↔ ω≤l)) :
    IsLeast (hlIndexChecks v a) ω ∧ IsGreatest (hlIndexChecks v a) v := by
  have h1v := hω.trans hv
  exact ⟨⟨⟨hω,hv,(h ω hω hv).mpr le_rfl⟩,fun l hl => (h l hl.1 hl.2.1).mp hl.2.2⟩,
    ⟨⟨h1v,le_rfl,(h v h1v le_rfl).mpr hv⟩,fun _ hl => hl.2.1⟩⟩

open scoped BigOperators

noncomputable def hlPrintedQuarticTensor {n : ℕ} (A : Fin n → Fin n → ℝ)
    (i j k l : Fin n) : ℝ :=
  if i=k ∧ j=l then A i j else 0

def hlQuarticSymmetric {n : ℕ} (T : Fin n → Fin n → Fin n → Fin n → ℝ) : Prop :=
  (∀ i j k l, T i j k l = T j i k l) ∧
  (∀ i j k l, T i j k l = T i k j l) ∧
  (∀ i j k l, T i j k l = T i j l k)

def hlQuarticGrammian {n : ℕ} (T : Fin n → Fin n → Fin n → Fin n → ℝ) : Prop :=
  ∃ r : ℕ, ∃ W : Fin n → Fin r → ℝ, ∀ i j k l,
    T i j k l = ∑ p, W i p * W j p * W k p * W l p

def hlMatrixCompletelyPositive {n : ℕ} (A : Fin n → Fin n → ℝ) : Prop :=
  ∃ r : ℕ, ∃ B : Fin n → Fin r → ℝ, (∀ i p, 0≤B i p) ∧
    ∀ i j, A i j = ∑ p, B i p*B j p

def hlPrintedQuarticIsSymmetric : Prop :=
  ∀ n : ℕ, ∀ A : Fin n → Fin n → ℝ,
    (∀ i j, A i j = A j i) → hlQuarticSymmetric (hlPrintedQuarticTensor A)

def hlPrintedQuarticGramEquivalence : Prop :=
  ∀ n : ℕ, ∀ A : Fin n → Fin n → ℝ, (∀ i j, A i j = A j i) →
    (hlQuarticGrammian (hlPrintedQuarticTensor A) ↔ hlMatrixCompletelyPositive A)

theorem hlRefutePrintedQuarticIsSymmetric : ¬hlPrintedQuarticIsSymmetric := by
  intro h
  have e := (h 2 (fun _ _ => 1) (fun _ _ => rfl)).2.1 0 1 0 1
  norm_num [hlPrintedQuarticTensor] at e

lemma hlQuarticGrammianSymmetric {n : ℕ} {T : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h : hlQuarticGrammian T) : hlQuarticSymmetric T := by
  obtain ⟨r,W,hW⟩ := h
  refine ⟨fun i j k l => ?_,fun i j k l => ?_,fun i j k l => ?_⟩ <;>
    rw [hW,hW] <;> apply Finset.sum_congr rfl <;> intro p _ <;> ring

theorem hlRefutePrintedQuarticGramEquivalence : ¬hlPrintedQuarticGramEquivalence := by
  intro h
  have hCP : hlMatrixCompletelyPositive (n:=2) (fun _ _ => 1) := by
    exact ⟨1,(fun _ _ => 1),fun _ _ => by norm_num,fun _ _ => by simp⟩
  have e := (hlQuarticGrammianSymmetric ((h 2 (fun _ _ => 1) (fun _ _ => rfl)).mpr hCP)).2.1 0 1 0 1
  norm_num [hlPrintedQuarticTensor] at e

theorem hlPrintedQuarticPolynomial {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, hlPrintedQuarticTensor A i j k l*x i*x j*x k*x l) =
      ∑ i, ∑ j, A i j * (x i)^2 * (x j)^2 := by
  unfold hlPrintedQuarticTensor
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [ite_mul,zero_mul,ite_and,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Finset.sum_ite_irrel,Finset.sum_const_zero]
  ring

open scoped BigOperators

def hlPrintedSingularVectors {F : Type} [Field F] {n m l : ℕ} (p : ℕ)
    (A : Fin n → Fin m → Fin l → F) (σ : F)
    (u : Fin n → F) (v : Fin m → F) (w : Fin l → F) : Prop :=
  u≠0 ∧ v≠0 ∧ w≠0 ∧
    (∀ i, (∑ j, ∑ k, A i j k*v j*w k) = σ*(u i)^p) ∧
    (∀ j, (∑ i, ∑ k, A i j k*u i*w k) = σ*(v j)^p) ∧
    (∀ k, (∑ i, ∑ j, A i j k*u i*v j) = σ*(w k)^p)

def hlPrintedSingularValue {F : Type} [Field F] {n m l : ℕ} (p : ℕ)
    (A : Fin n → Fin m → Fin l → F) (σ : F) : Prop :=
  ∃ u v w, hlPrintedSingularVectors p A σ u v w

theorem hlPrintedSingularZeroSame {F : Type} [Field F] {n m l : ℕ}
    (A : Fin n → Fin m → Fin l → F) :
    hlPrintedSingularValue 1 A 0 ↔ hlPrintedSingularValue 2 A 0 := by
  simp [hlPrintedSingularValue,hlPrintedSingularVectors]

lemma hlPrintedSingularScaleContraction {F : Type} [Field F] {α β : Type}
    [Fintype α] [Fintype β] (A : α → β → F) (v : α → F) (w : β → F) (t : F) :
    (∑ j, ∑ k, A j k*(t*v j)*(t*w k))=(t*t)*(∑ j, ∑ k, A j k*v j*w k) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma hlPrintedSingularScaleNonzero {F : Type} [Field F] {α : Type}
    (t : F) (ht : t≠0) (x : α → F) (hx : x≠0) :
    (fun i => t*x i)≠0 := by
  intro he
  apply hx
  funext i
  exact (mul_eq_zero.mp (congrFun he i)).resolve_left ht

theorem hlPrintedSingularL2Scale {F : Type} [Field F] {n m l : ℕ}
    {A : Fin n → Fin m → Fin l → F} {σ : F} {u : Fin n → F} {v : Fin m → F} {w : Fin l → F}
    (t : F) (ht : t≠0) (h : hlPrintedSingularVectors 1 A σ u v w) :
    hlPrintedSingularVectors 1 A (t*σ) (fun i => t*u i) (fun j => t*v j) (fun k => t*w k) := by
  obtain ⟨hu,hv,hw,h1,h2,h3⟩ := h
  refine ⟨hlPrintedSingularScaleNonzero t ht u hu,hlPrintedSingularScaleNonzero t ht v hv,
    hlPrintedSingularScaleNonzero t ht w hw,fun i => ?_,fun j => ?_,fun k => ?_⟩
  · rw [hlPrintedSingularScaleContraction (A i) v w t,h1]
    ring
  · rw [hlPrintedSingularScaleContraction (fun i k => A i j k) u w t,h2]
    ring
  · rw [hlPrintedSingularScaleContraction (fun i j => A i j k) u v t,h3]
    ring

theorem hlPrintedSingularAllNonzeroSame {F : Type} [Field F] {n m l : ℕ}
    (A : Fin n → Fin m → Fin l → F) (σ τ : F) (hσ : σ≠0) (hτ : τ≠0) :
    hlPrintedSingularValue 1 A σ ↔ hlPrintedSingularValue 1 A τ := by
  have hForward (a b : F) (ha : a≠0) (hb : b≠0) :
      hlPrintedSingularValue 1 A a → hlPrintedSingularValue 1 A b := by
    rintro ⟨u,v,w,h⟩
    have hs := hlPrintedSingularL2Scale (b/a) (div_ne_zero hb ha) h
    rw [div_mul_cancel₀ _ ha] at hs
    exact ⟨_,_,_,hs⟩
  exact ⟨hForward σ τ hσ hτ,hForward τ σ hτ hσ⟩

def hlPrintedSingularHasUnitWitness : Prop :=
  ∀ n m l : ℕ, ∀ A : Fin n → Fin m → Fin l → ℝ, ∀ σ : ℝ,
    hlPrintedSingularValue 1 A σ →
    ∃ u v w, hlPrintedSingularVectors 1 A σ u v w ∧
      (∑ i, (u i)^2)=1 ∧ (∑ j, (v j)^2)=1 ∧ (∑ k, (w k)^2)=1

theorem hlRefutePrintedSingularHasUnitWitness : ¬hlPrintedSingularHasUnitWitness := by
  intro h
  let A : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ => 2
  have hnonzero : (fun _ : Fin 1 => (1:ℝ)/2)≠0 := by
    intro e
    have e' := congrFun e 0
    norm_num at e'
  have hA : hlPrintedSingularValue 1 A 1 := by
    refine ⟨fun _ => 1/2,fun _ => 1/2,fun _ => 1/2,
      hnonzero,hnonzero,hnonzero,fun _ => ?_,fun _ => ?_,fun _ => ?_⟩ <;>
      norm_num [A,Fin.sum_univ_one]
  obtain ⟨u,v,w,⟨_,_,_,h1,_,_⟩,hu,hv,hw⟩ := h 1 1 1 A 1 hA
  have he := h1 0
  norm_num [A,Fin.sum_univ_one] at he
  simp only [Fin.sum_univ_one] at hu hv hw
  have hsq : (2*v 0*w 0)^2 = (u 0)^2 := congrArg (fun t : ℝ => t^2) he
  rw [mul_pow,mul_pow,hu,hv,hw] at hsq
  norm_num at hsq

def hlRationalVecBits (v : List ℚ) : HlBits :=
  hlBitPrefix (hlEncodeNatural v.length) ++ v.flatMap hlEncodeRat

def hlGraphBits {n : ℕ} (G : HlSimpleGraph n) : HlBits :=
  hlBitPrefix (hlEncodeNatural n) ++
    (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => G.adjacent i j))

def hlColorLanguage : Set HlBits :=
  {b | ∃ n : ℕ, ∃ G : HlSimpleGraph n, b = hlGraphBits G ∧ hlThreeColorable G}

def hlDecidableLanguage (L : Set HlBits) : Prop :=
  ∃ f : HlBits → Bool, Nonempty (Turing.TM2Computable id (fun b => [b]) f) ∧
    ∀ s, f s = true ↔ s ∈ L

def hlEigenvector {F : Type} [Field F] {n : ℕ}
    (A : Fin n → Fin n → Fin n → F) (lambda : F) (x : Fin n → F) : Prop :=
  x≠0 ∧ ∀ k, (∑ i, ∑ j, A i j k*x i*x j)=lambda*x k

def hlEigenDecision (F : Type) [Field F] (lambda : ℚ) : Set HlBits :=
  {b | ∃ n : ℕ, ∃ A : Fin n → Fin n → Fin n → ℚ, ∃ x : Fin n → F,
    b = hlRationalTensorBits A ∧ hlEigenvector (fun i j k => (A i j k : F)) (lambda : F) x}

def hlPrintedZeroEigenHardness : Prop :=
  hlCookReduce hlColorLanguage (hlEigenDecision ℝ 0) ∧ hlCookHard (hlEigenDecision ℝ 0)

def hlEigenvectorApproximation (F : Type) [Field F] [Norm F] (lambda : ℚ) (ε : ℝ) : Prop :=
  ∃ f : HlBits → List ℚ, Nonempty (Turing.TM2ComputableInPolyTime id hlRationalVecBits f) ∧
    ∀ n : ℕ, ∀ A : Fin n → Fin n → Fin n → ℚ,
      (∃ x : Fin n → F, hlEigenvector (fun i j k => (A i j k : F)) (lambda : F) x) →
      ∃ (x : Fin n → F) (hₙ : (f (hlRationalTensorBits A)).length=n),
        let sol : Fin n → F := fun i => (f (hlRationalTensorBits A)).get ⟨i.val,hₙ.symm ▸ i.isLt⟩
        hlEigenvector (fun i j k => (A i j k : F)) (lambda : F) x ∧ sol≠0 ∧
          ∀ i j, x j≠0 → sol j≠0 ∧ ‖sol i/sol j-x i/x j‖<ε

def hlPrintedHardEigenvectorApproximation : Prop :=
  ¬hlPEqualsNP → ¬hlEigenvectorApproximation ℝ 0 (3/4)

def hlPrintedNoEigenvectorPTAS : Prop :=
  ¬hlPEqualsNP → ¬(∀ ε : ℝ, 0<ε → hlEigenvectorApproximation ℝ 0 ε)

def hlTensorDecisionLanguage
    (P : ∀ n m l : ℕ, (Fin n → Fin m → Fin l → ℚ) → Prop) : Set HlBits :=
  {b | ∃ n m l : ℕ, ∃ A : Fin n → Fin m → Fin l → ℚ, b = hlRationalTensorBits A ∧ P n m l A}

def hlSingularDecision (F : Type) [Field F] (p : ℕ) (σ : ℚ) : Set HlBits :=
  hlTensorDecisionLanguage (fun _ _ _ A => hlPrintedSingularValue p (fun i j k => (A i j k : F)) (σ : F))

def hlPrintedSingularHardness : Prop :=
  ∀ σ : ℚ, hlCookHard (hlSingularDecision ℝ 1 σ) ∧ hlCookHard (hlSingularDecision ℂ 1 σ)

def hlPrintedZeroSingularHardness : Prop :=
  hlCookHard (hlSingularDecision ℝ 1 0) ∧ hlCookHard (hlSingularDecision ℝ 2 0) ∧
    hlCookHard (hlSingularDecision ℂ 1 0) ∧ hlCookHard (hlSingularDecision ℂ 2 0)

def hlPrintedNonzeroSingularHardness : Prop :=
  ∀ σ : ℚ, σ≠0 → hlCookHard (hlSingularDecision ℝ 1 σ)

def hlModesStr {F : Type} [Field F] {n m l : ℕ} (A : Fin n → Fin m → Fin l → F) : Prop :=
  hlPrintedSingularValue 1 A 0

def hlGKZShape (n m l : ℕ) : Prop :=
  n≤m+l-1 ∧ m≤n+l-1 ∧ l≤n+m-1

def hlGeometricHyperdeterminant (n m l : ℕ) (P : MvPolynomial (Fin n × Fin m × Fin l) ℂ) : Prop :=
  Irreducible P ∧ ∀ A : Fin n → Fin m → Fin l → ℂ,
    MvPolynomial.eval (fun (idx : Fin n × Fin m × Fin l) => A idx.1 idx.2.1 idx.2.2) P=0 ↔ hlModesStr A

def hlPrintedGKZ : Prop :=
  ∀ n m l : ℕ, 0<n → 0<m → 0<l →
    ((∃ P, hlGeometricHyperdeterminant n m l P) ↔ hlGKZShape n m l)

def hlPrintedHyperdeterminantDecision : Set HlBits :=
  hlTensorDecisionLanguage (fun n m l A =>
    0<n ∧ 0<m ∧ 0<l ∧ hlGKZShape n m l ∧
      ∃ P, hlGeometricHyperdeterminant n m l P ∧
        MvPolynomial.eval (fun (idx : Fin n × Fin m × Fin l) => (A idx.1 idx.2.1 idx.2.2 : ℂ)) P=0)

def hlPrintedHyperdeterminantHardness : Prop := hlCookHard hlPrintedHyperdeterminantDecision

def hlRationalFourTensorBits {n : ℕ} (A : Fin n → Fin n → Fin n → Fin n → ℚ) : HlBits :=
  hlBitPrefix (hlEncodeNatural n) ++
    (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
      (List.finRange n).flatMap (fun k => (List.finRange n).flatMap (fun l => hlEncodeRat (A i j k l)))))

def hlCombDetZeroLanguage : Set HlBits :=
  {b | ∃ n : ℕ, ∃ A : Fin n → Fin n → Fin n → Fin n → ℤ,
    b = hlRationalFourTensorBits (fun i j k l => (A i j k l : ℚ)) ∧ hlCombDetFour A=0}

def hlPrintedBarvinokHardness : Prop := hlCookHard hlCombDetZeroLanguage

def hlRankDecomposable {F : Type} [Field F] {n m l : ℕ} (A : Fin n → Fin m → Fin l → F)
    (r : ℕ) : Prop :=
  ∃ (u : Fin r → Fin n → F) (v : Fin r → Fin m → F) (w : Fin r → Fin l → F),
    ∀ i j k, A i j k=∑ q, u q i*v q j*w q k

def hlRankDecision (F : Type) [Field F] : Set HlBits :=
  {b | ∃ n m l r : ℕ, ∃ A : Fin n → Fin m → Fin l → ℚ,
    b = hlEncodePair (hlRationalTensorBits A,hlEncodeNatural r) ∧
    ∃ s : ℕ, s≤r ∧ hlRankDecomposable (fun i j k => (A i j k : F)) s}

def hlPrintedRealComplexRankHardness : Prop :=
  hlCookHard (hlRankDecision ℝ) ∧ hlCookHard (hlRankDecision ℂ)

def hlPrintedExtensionRankHardness : Prop :=
  ∀ (F : Type) [Field F] [CharZero F], hlCookHard (hlRankDecision F)

def hlHomQuadBits {n m : ℕ} (A : Fin m → Fin n → Fin n → ℚ) : HlBits :=
  hlRationalTensorBits A

def hlHomQuadLanguage (F : Type) [Field F] : Set HlBits :=
  {b | ∃ n m : ℕ, ∃ A : Fin m → Fin n → Fin n → ℚ, ∃ x : Fin n → F,
    b = hlHomQuadBits A ∧ x≠0 ∧ (∀ k, (∑ i, ∑ j, (A k i j : F)*x i*x j)=0)}

def hlPrintedHomogeneousQuadHardness : Prop :=
  hlCookReduce hlColorLanguage (hlHomQuadLanguage ℝ) ∧ hlCookHard (hlHomQuadLanguage ℝ) ∧
  hlCookReduce hlColorLanguage (hlHomQuadLanguage ℂ) ∧ hlCookHard (hlHomQuadLanguage ℂ)

def hlAffineIntegerQuadLanguage : Set HlBits :=
  {s | ∃ n m : ℕ, ∃ A : Fin m → Fin n → Fin n → ℚ,
    ∃ b : Fin m → Fin n → ℚ, ∃ c : Fin m → ℚ, ∃ x : Fin n → ℤ,
      s = hlBitPrefix (hlRationalTensorBits A) ++
        hlBitPrefix (hlRationalMatrixBits b) ++
        hlRationalVecBits ((List.finRange m).map c) ∧
      ∀ k, (∑ i, ∑ j, A k i j*(x i : ℚ)*(x j : ℚ))+(∑ i, b k i*(x i : ℚ))+c k=0}

def hlPrintedAffineIntegerQuadUndecidability : Prop := ¬hlDecidableLanguage hlAffineIntegerQuadLanguage

def hlPrintedBilinearTensorHardness : Prop :=
  hlCookReduce hlColorLanguage (hlSingularDecision ℝ 1 0) ∧ hlCookHard (hlSingularDecision ℝ 1 0) ∧
  hlCookReduce hlColorLanguage (hlSingularDecision ℂ 1 0) ∧ hlCookHard (hlSingularDecision ℂ 1 0)

def hlTripleBilinearDecision (F : Type) [Field F] : Set HlBits :=
  {s | ∃ n : ℕ, ∃ A B C : Fin n → Fin n → Fin n → ℚ, ∃ u v w : Fin n → F,
    s = hlBitPrefix (hlRationalTensorBits A) ++ hlBitPrefix (hlRationalTensorBits B) ++
      hlRationalTensorBits C ∧
    u≠0 ∧ v≠0 ∧ w≠0 ∧
    (∀ i, (∑ j, ∑ k, (A i j k : F)*v j*w k)=0) ∧
    (∀ j, (∑ i, ∑ k, (B j i k : F)*u i*w k)=0) ∧
    (∀ k, (∑ i, ∑ j, (C k i j : F)*u i*v j)=0)}

def hlPrintedTripleBilinearHardness : Prop := hlCookHard (hlTripleBilinearDecision ℝ)
def hlSquaredRankOneError {n m l : ℕ} (A : Fin n → Fin m → Fin l → ℚ)
    (u : Fin n → ℝ) (v : Fin m → ℝ) (w : Fin l → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ((A i j k:ℝ)-u i*v j*w k)^2

def hlRankOneThresholdDecision : Set HlBits :=
  {b | ∃ n m l : ℕ, ∃ A : Fin n → Fin m → Fin l → ℚ, ∃ errorBound : ℚ,
    b = hlEncodePair (hlRationalTensorBits A,hlEncodeRat errorBound) ∧ 0≤errorBound ∧
    ∃ (u : Fin n → ℝ) (v : Fin m → ℝ) (w : Fin l → ℝ),
      Real.sqrt (hlSquaredRankOneError A u v w) ≤ (errorBound : ℝ)}

def hlPrintedRankOneApproximationHardness : Prop := hlCookHard hlRankOneThresholdDecision

abbrev HlMachineTable (n : ℕ) := Fin n → Fin 3 → Option (Fin n × Fin 3 × Bool)

structure HlTapeConfig (n : ℕ) where
  current : Fin n
  location : ℤ
  tape : ℤ → Fin 3

def hlTapeStep {n : ℕ} (M : HlMachineTable n) (state : HlTapeConfig n) : Option (HlTapeConfig n) :=
  (M state.current (state.tape state.location)).map fun (q,write,right) =>
    ⟨q,if right then state.location+1 else state.location-1,
      Function.update state.tape state.location write⟩

def hlTapeRun {n : ℕ} (M : HlMachineTable n) (init : HlTapeConfig n) : ℕ → Option (HlTapeConfig n)
  | 0 => some init
  | k+1 => (hlTapeRun M init k).bind (hlTapeStep M)

def hlMachineBits {n : ℕ} (M : HlMachineTable n) : HlBits :=
  hlBitPrefix (hlEncodeNatural n) ++
    (List.finRange n).flatMap (fun i => (List.finRange 3).flatMap fun a =>
      match M i a with
      | none => [false]
      | some (q,b,right) => [true,right] ++ hlBitPrefix (hlEncodeNatural q.val) ++ hlBitPrefix (hlEncodeNatural b.val))

def hlInputTape (s : HlBits) (i : ℤ) : Fin 3 :=
  if i<0 then 0 else match s[i.toNat]? with
    | none => 0
    | some false => 1
    | some true => 2

def hlPrintedJonesExplicitQuadratics : Prop :=
  ∃ reduction : HlBits → HlBits, Nonempty (Turing.TM2Computable id id reduction) ∧
    ∀ (n : ℕ) (hn : 0<n) (M : HlMachineTable n) (input : HlBits),
      reduction (hlEncodePair (hlMachineBits M,input)) ∈ hlAffineIntegerQuadLanguage ↔
        ∃ t : ℕ, hlTapeRun M ⟨⟨0,hn⟩,0,hlInputTape input⟩ t = none

def hlPrintedMatrixShapeAnalogy : Prop :=
  ∀ (m n : ℕ), 0<m → 0<n → ((m ≤ 1+(n-1) ∧ n ≤ 1+(m-1)) ↔ m=n)

theorem hlProvePrintedMatrixShapeAnalogy : hlPrintedMatrixShapeAnalogy := by
  intro m n hm hn
  omega

def hlSharpP (f : HlBits → ℕ) : Prop :=
  ∃ V : HlBits × HlBits → Bool, ∃ p : Polynomial ℕ,
    Nonempty (Turing.TM2ComputableInPolyTime hlEncodePair (fun b => [b]) V) ∧
      ∀ s : HlBits, f s =
        Nat.card {x : HlBits // x.length≤p.eval s.length ∧ V (s,x)=true}

def hlFunctionOracleNextCode : HlBits ⊕ HlBits → HlBits
  | .inl q => false::q
  | .inr a => true::a

def hlFunctionOracleRun
    (next : HlBits × HlBits → HlBits ⊕ HlBits) (oracle : HlBits → HlBits)
    (input : HlBits) (lengthBound : ℕ) : ℕ → HlBits → Option HlBits
  | 0,_ => none
  | k+1,trace =>
      match next (input,trace) with
      | .inl q =>
          let history := trace ++ hlBitPrefix (oracle q)
          if q.length≤lengthBound ∧ history.length≤lengthBound then
            hlFunctionOracleRun next oracle input lengthBound k history
          else none
      | .inr answer => some answer

def hlPartialFunctionCookReduce (f : HlBits → HlBits) (allowed : HlBits → Set HlBits) : Prop :=
  ∃ next : HlBits × HlBits → HlBits ⊕ HlBits, ∃ budget : Polynomial ℕ,
    Nonempty (Turing.TM2ComputableInPolyTime hlEncodePair hlFunctionOracleNextCode next) ∧
    (∀ s history : HlBits, history.length≤budget.eval s.length →
      ∀ q, next (s,history)=.inl q → q.length≤budget.eval s.length) ∧
    ∀ oracle : HlBits → HlBits, (∀ q, (allowed q).Nonempty → oracle q∈allowed q) →
      ∀ input : HlBits, hlFunctionOracleRun next oracle input (budget.eval input.length) (budget.eval input.length+1) [] =
        some (f input)

def hlSharpPHard (allowed : HlBits → Set HlBits) : Prop :=
  ∀ f : HlBits → ℕ, hlSharpP f → hlPartialFunctionCookReduce (hlEncodeNatural ∘ f) allowed

def hlTensorEigenZeroProjective {n : ℕ} (A : Fin n → Fin n → Fin n → ℚ) :=
  {x : Fin n → ℝ // hlEigenvector (fun i j k => (A i j k : ℝ)) 0 x}

def hlRealProjectiveEigenSetoid {n : ℕ} (A : Fin n → Fin n → Fin n → ℚ) :
    Setoid (hlTensorEigenZeroProjective A) where
  r x y := ∃ t : ℝ, t≠0 ∧ ∀ i, x.val i=t*y.val i
  iseqv :=
    ⟨fun x => ⟨1,one_ne_zero,fun i => (one_mul (x.val i)).symm⟩,
    fun h => by
      obtain ⟨t,ht,h⟩ := h
      refine ⟨t⁻¹,inv_ne_zero ht,fun i => ?_⟩
      rw [h i,←mul_assoc,inv_mul_cancel₀ ht,one_mul],
    fun h₁ h₂ => by
      obtain ⟨t,ht,et⟩ := h₁
      obtain ⟨s,hs,es⟩ := h₂
      exact ⟨t*s,mul_ne_zero ht hs,fun i => by rw [et i,es i,mul_assoc]⟩⟩

def hlRealProjectiveEigenCountOracle (s : HlBits) : Set HlBits :=
  {b | ∃ n : ℕ, ∃ A : Fin n → Fin n → Fin n → ℚ,
    s = hlRationalTensorBits A ∧ Finite (Quotient (hlRealProjectiveEigenSetoid A)) ∧
      b = hlEncodeNatural (Nat.card (Quotient (hlRealProjectiveEigenSetoid A)))}

def hlPrintedEigenvectorCountingHardness : Prop := hlSharpPHard hlRealProjectiveEigenCountOracle

def hlCombDetBinaryOracle (s : HlBits) : Set HlBits :=
  {b | ∃ n : ℕ, ∃ A : Fin n → Fin n → Fin n → Fin n → Bool,
    s = hlRationalFourTensorBits (fun i j k l => if A i j k l then 1 else 0) ∧
      b = hlEncodeInteger (hlCombDetFour (fun i j k l => if A i j k l then (1:ℤ) else 0))}

def hlPrintedGurvitsHardness : Prop := hlSharpPHard hlCombDetBinaryOracle

inductive HlArithmeticGate (ι : Type)
  | input (i : ι)
  | constant (c : ℂ)
  | sum (i j : ℕ)
  | difference (i j : ℕ)
  | product (i j : ℕ)

noncomputable def hlArithmeticGateValue {ι : Type} (prior : Array (MvPolynomial ι ℂ)) :
    HlArithmeticGate ι → MvPolynomial ι ℂ
  | .input i => MvPolynomial.X i
  | .constant c => MvPolynomial.C c
  | .sum i j => prior.getD i 0 + prior.getD j 0
  | .difference i j => prior.getD i 0 - prior.getD j 0
  | .product i j => prior.getD i 0 * prior.getD j 0

noncomputable def hlArithmeticCircuitValue {ι : Type} (gates : List (HlArithmeticGate ι)) :
    MvPolynomial ι ℂ :=
  let evaluated := gates.foldl (fun prior g => prior.push (hlArithmeticGateValue prior g)) #[]
  evaluated.getD (evaluated.size-1) 0

def hlVP {ι : ℕ → Type} [∀ n : ℕ, Fintype (ι n)]
    (family : ∀ n, MvPolynomial (ι n) ℂ) : Prop :=
  ∃ p : Polynomial ℕ, ∀ n : ℕ,
    Fintype.card (ι n)≤p.eval n ∧ ((family n).support.sup (fun s => s.sum fun _ e => e))≤p.eval n ∧
    ∃ gates : List (HlArithmeticGate (ι n)), gates.length≤p.eval n ∧
      hlArithmeticCircuitValue gates=family n

noncomputable def hlValiantWitnessSum {ι : Type} (k : ℕ)
    (P : MvPolynomial (ι ⊕ Fin k) ℂ) : MvPolynomial ι ℂ :=
  ∑ w : Fin k → Bool, MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (if w i then 1 else 0))) P

def hlVNP {ι : ℕ → Type} [∀ n : ℕ, Fintype (ι n)]
    (family : ∀ n, MvPolynomial (ι n) ℂ) : Prop :=
  ∃ (p : Polynomial ℕ) (k : ℕ → ℕ) (G : ∀ n, MvPolynomial (ι n ⊕ Fin (k n)) ℂ),
    (∀ n, k n≤p.eval n ∧ family n=hlValiantWitnessSum (k n) (G n)) ∧ hlVP G

def hlPolyProjection {ι κ : Type} (P : MvPolynomial ι ℂ) (Q : MvPolynomial κ ℂ) : Prop :=
  ∃ substitution : ι → ℂ ⊕ κ,
    MvPolynomial.eval₂Hom MvPolynomial.C (fun i => (substitution i).elim MvPolynomial.C MvPolynomial.X) P=Q

def hlVNPHard {ι : ℕ → Type} [∀ n : ℕ, Fintype (ι n)]
    (family : ∀ n, MvPolynomial (ι n) ℂ) : Prop :=
  ∀ (v : ℕ → ℕ) (G : ∀ n, MvPolynomial (Fin (v n)) ℂ), hlVNP G →
    ∃ p : Polynomial ℕ, ∃ index : ℕ → ℕ,
      ∀ n, index n≤p.eval n ∧ hlPolyProjection (family (index n)) (G n)

noncomputable def hlSymbolicCombDet (n : ℕ) :
    MvPolynomial (Fin n × Fin n × Fin n × Fin n) ℂ :=
  hlCombDetFour (fun i j k l => MvPolynomial.X (i,j,k,l))

noncomputable def hlSymbolicPermanent (n : ℕ) : MvPolynomial (Fin n × Fin n) ℂ :=
  hlPermanent (fun i j => MvPolynomial.X (i,j))

def hlPrintedCombDetVNPHardness : Prop := hlVNPHard hlSymbolicCombDet


open scoped BigOperators

def hlMSQuad {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j*x i*x j

def hlMSAdj {n : ℕ} (E : Finset (Fin n × Fin n)) (i j : Fin n) : ℝ :=
  if (i,j)∈E ∨ (j,i)∈E then 1 else 0

noncomputable def hlMSEdgeMatrix {n : ℕ} (e : Fin n × Fin n) (i j : Fin n) : ℝ :=
  (if (i,j)=e then 1/2 else 0) + (if (j,i)=e then 1/2 else 0)

noncomputable def hlMSIdentity {n : ℕ} (l : ℕ) (i j : Fin n) : ℝ :=
  if i=j then 1/(l:ℝ) else 0

noncomputable def hlMSMValues {n : ℕ} (E : Finset (Fin n × Fin n)) (l : ℕ) : Set ℝ :=
  (fun x => hlMSQuad (fun i j => hlMSAdj E i j + 1/(l:ℝ)) x) '' stdSimplex ℝ (Fin n)

def hlMSNValues {n : ℕ} (E : Finset (Fin n × Fin n)) (l : ℕ) : Set ℝ :=
  {z | ∃ u : Fin n → ℝ, (∑ i, (u i)^2)=1 ∧
    z = (∑ _ : Fin l, (hlMSQuad (hlMSIdentity l) u)^2) +
      2*(∑ e ∈ E, (hlMSQuad (hlMSEdgeMatrix e) u)^2)}

lemma hlMSEdgeMatrixEval {n : ℕ} (e : Fin n × Fin n) (u : Fin n → ℝ) :
    hlMSQuad (hlMSEdgeMatrix e) u = u e.1*u e.2 := by
  rcases e with ⟨p,q⟩
  unfold hlMSQuad hlMSEdgeMatrix
  simp only [Prod.mk.injEq,add_mul,Finset.sum_add_distrib]
  have h1 : (∑ i : Fin n, ∑ j : Fin n,
      (if i=p ∧ j=q then (1:ℝ)/2 else 0)*u i*u j) = (1/2)*u p*u q := by
    simp only [ite_mul,zero_mul,ite_and,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_ite_irrel,Finset.sum_const_zero]
  have h2 : (∑ i : Fin n, ∑ j : Fin n,
      (if j=p ∧ i=q then (1:ℝ)/2 else 0)*u i*u j) = (1/2)*u q*u p := by
    simpa [and_comm] using
      (show (∑ i : Fin n, ∑ j : Fin n,
        (if i=q ∧ j=p then (1:ℝ)/2 else 0)*u i*u j) = (1/2)*u q*u p by
        simp only [ite_mul,zero_mul,ite_and,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_ite_irrel,Finset.sum_const_zero])
  rw [h1,h2]
  ring

lemma hlMSIdentityEval {n : ℕ} (l : ℕ) (u : Fin n → ℝ) :
    hlMSQuad (hlMSIdentity l) u = 1/(l:ℝ)*(∑ i, (u i)^2) := by
  unfold hlMSQuad hlMSIdentity
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma hlMSAdjDec {n : ℕ} (E : Finset (Fin n × Fin n))
    (hE : ∀ e ∈ E, e.1<e.2) (i j : Fin n) :
    hlMSAdj E i j = ∑ e ∈ E, 2*hlMSEdgeMatrix e i j := by
  unfold hlMSAdj hlMSEdgeMatrix
  simp only [mul_add, mul_ite, mul_zero, show (2:ℝ)*(1/2)=1 by norm_num,
    Finset.sum_add_distrib, Finset.sum_ite_eq]
  by_cases h : (i,j)∈E
  · have hj : (j,i)∉E := by
      intro hj
      exact (not_lt_of_ge (hE (i,j) h).le) (hE (j,i) hj)
    simp [h,hj]
  · by_cases hj : (j,i)∈E <;> simp [h,hj]

lemma hlMSQuadAdj {n : ℕ} (E : Finset (Fin n × Fin n))
    (hE : ∀ e ∈ E, e.1<e.2) (x : Fin n → ℝ) (l : ℕ)
    (hx : x ∈ stdSimplex ℝ (Fin n)) :
    hlMSQuad (fun i j => hlMSAdj E i j+1/(l:ℝ)) x =
      1/(l:ℝ)+2*(∑ e ∈ E, x e.1*x e.2) := by
  have hx_sum : (∑ i, x i) = 1 := hx.2
  have hadj : hlMSQuad (hlMSAdj E) x = 2*(∑ e ∈ E, x e.1*x e.2) := by
    unfold hlMSQuad
    simp only [hlMSAdjDec E hE,Finset.sum_mul]
    have commute :
        (∑ i, ∑ j, ∑ e ∈ E, 2*hlMSEdgeMatrix e i j*x i*x j) =
        (∑ e ∈ E, ∑ i, ∑ j, 2*hlMSEdgeMatrix e i j*x i*x j) := by
      calc
        _ = ∑ i, ∑ e ∈ E, ∑ j, 2*hlMSEdgeMatrix e i j*x i*x j := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = _ := Finset.sum_comm
    rw [commute,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [←hlMSEdgeMatrixEval e x]
    unfold hlMSQuad
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hone : (∑ i, ∑ j, (1/(l:ℝ))*x i*x j) = 1/(l:ℝ) := by
    simp_rw [←Finset.mul_sum,hx_sum,mul_one]
    rw [←Finset.mul_sum,hx_sum,mul_one]
  unfold hlMSQuad at hadj ⊢
  rw [show (∑ i, ∑ j, (hlMSAdj E i j+1/(l:ℝ))*x i*x j) =
      (∑ i, ∑ j, hlMSAdj E i j*x i*x j) + (∑ i, ∑ j, (1/(l:ℝ))*x i*x j) by
        simp only [add_mul,Finset.sum_add_distrib]]
  rw [hadj,hone,add_comm]

lemma hlMSNObjective {n l : ℕ} (hl : 0<l) (E : Finset (Fin n × Fin n)) (u : Fin n → ℝ)
    (hu : (∑ i, (u i)^2)=1) :
    (∑ _ : Fin l, (hlMSQuad (hlMSIdentity l) u)^2) +
      2*(∑ e ∈ E, (hlMSQuad (hlMSEdgeMatrix e) u)^2) =
    1/(l:ℝ)+2*(∑ e ∈ E, (u e.1)^2*(u e.2)^2) := by
  simp only [hlMSIdentityEval,hu,mul_one,hlMSEdgeMatrixEval,mul_pow,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (l:ℝ)≠0 := by exact_mod_cast hl.ne'
  field_simp

lemma hlMSValueSets {n l : ℕ} (hl : 0<l) (E : Finset (Fin n × Fin n))
    (hE : ∀ e ∈ E, e.1<e.2) : hlMSMValues E l = hlMSNValues E l := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    let u : Fin n → ℝ := fun i => Real.sqrt (x i)
    have hSq : ∀ i, (u i)^2 = x i := fun i => Real.sq_sqrt (hx.1 i)
    have hu : (∑ i, (u i)^2) = 1 := by simpa only [hSq] using hx.2
    exact ⟨u,hu,by dsimp only; rw [hlMSNObjective hl E u hu,hlMSQuadAdj E hE x l hx]; simp only [hSq]⟩
  · rintro ⟨u,hu,rfl⟩
    let x : Fin n → ℝ := fun i => (u i)^2
    have hx : x ∈ stdSimplex ℝ (Fin n) := ⟨fun i => sq_nonneg _,hu⟩
    exact ⟨x,hx,by dsimp only; rw [hlMSNObjective hl E u hu,hlMSQuadAdj E hE x l hx]⟩

def hlMotzkinConstructedMaxima : Prop :=
  ∀ n l : ℕ, 0<n → 0<l → ∀ E : Finset (Fin n × Fin n),
    (∀ e ∈ E, e.1<e.2) → ∃ z : ℝ, IsGreatest (hlMSMValues E l) z ∧ IsGreatest (hlMSNValues E l) z

theorem hlProveMotzkinConstructedMaxima : hlMotzkinConstructedMaxima := by
  intro n l hn hl E hE
  have hNE : (stdSimplex ℝ (Fin n)).Nonempty := by
    exact ⟨Pi.single ⟨0,hn⟩ 1,single_mem_stdSimplex _ _⟩
  let f : (Fin n → ℝ) → ℝ := fun x => hlMSQuad (fun i j => hlMSAdj E i j + 1/(l:ℝ)) x
  have hc : Continuous f := by
    unfold f hlMSQuad
    fun_prop
  have hi : IsCompact (f '' stdSimplex ℝ (Fin n)) :=
    (isCompact_stdSimplex ℝ (Fin n)).image hc
  obtain ⟨z,hz⟩ := hi.exists_isGreatest (hNE.image f)
  exact ⟨z,hz,hlMSValueSets hl E hE ▸ hz⟩

open scoped BigOperators

def hlHLZSq {n : ℕ} (u : Fin n → ℝ) : ℝ := ∑ i, (u i)^2

def hlHLZUnit (n : ℕ) : Set (Fin n → ℝ) := {u | hlHLZSq u=1}

def hlHLZBilin {n : ℕ} (A : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j*u i*v j

def hlHLZDiagValue {n m : ℕ} (A : Fin m → Fin n → Fin n → ℝ) (u : Fin n → ℝ) : ℝ :=
  ∑ k, (hlHLZBilin (A k) u u)^2

lemma hlHLZSymm {n : ℕ} (A : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j = A j i)
    (u v : Fin n → ℝ) : hlHLZBilin A u v = hlHLZBilin A v u := by
  unfold hlHLZBilin
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hA j i]
  ring

lemma hlHLZPolar {n : ℕ} (A : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j = A j i)
    (u v : Fin n → ℝ) :
    4*hlHLZBilin A u v = hlHLZBilin A (u+v) (u+v)-hlHLZBilin A (u-v) (u-v) := by
  have h :
      hlHLZBilin A (u+v) (u+v)-hlHLZBilin A (u-v) (u-v) =
        2*hlHLZBilin A u v+2*hlHLZBilin A v u := by
    unfold hlHLZBilin
    simp only [←Finset.sum_sub_distrib,←Finset.sum_add_distrib,Finset.mul_sum,Pi.add_apply,Pi.sub_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h,←hlHLZSymm A hA u v]
  ring

lemma hlHLZSqNonneg {n : ℕ} (u : Fin n → ℝ) : 0≤hlHLZSq u :=
  Finset.sum_nonneg (fun i _ => sq_nonneg _)

lemma hlHLZSqZero {n : ℕ} (u : Fin n → ℝ) (h : hlHLZSq u=0) : u=0 := by
  funext i
  have hi : (u i)^2 ≤ hlHLZSq u :=
    Finset.single_le_sum (f:=fun i => (u i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  rw [h] at hi
  have he : u i*u i=0 := by simpa [pow_two] using le_antisymm hi (sq_nonneg _)
  exact ((mul_eq_zero.mp he).elim id id)

lemma hlHLZParallelogram {n : ℕ} (u v : Fin n → ℝ) :
    hlHLZSq (u+v)+hlHLZSq (u-v)=2*(hlHLZSq u+hlHLZSq v) := by
  unfold hlHLZSq
  simp only [←Finset.sum_add_distrib,Finset.mul_sum,Pi.add_apply,Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma hlHLZScale {n m : ℕ} (A : Fin m → Fin n → Fin n → ℝ) (u : Fin n → ℝ) (M : ℝ)
    (hM : ∀ v ∈ hlHLZUnit n, hlHLZDiagValue A v≤M) :
    hlHLZDiagValue A u ≤ (hlHLZSq u)^2*M := by
  by_cases h₀ : hlHLZSq u=0
  · have hu := hlHLZSqZero u h₀
    rw [hu]
    simp [hlHLZDiagValue,hlHLZBilin,hlHLZSq]
  · let a := Real.sqrt (hlHLZSq u)
    have hSq : a^2=hlHLZSq u := Real.sq_sqrt (hlHLZSqNonneg u)
    have ha : a≠0 := by
      intro e
      simp [e] at hSq
      exact h₀ hSq.symm
    let v : Fin n → ℝ := fun i => u i/a
    have hv : v∈hlHLZUnit n := by
      change (∑ i : Fin n, (u i/a)^2)=1
      simp_rw [div_pow]
      simp only [div_eq_mul_inv,←Finset.sum_mul,hSq]
      change hlHLZSq u * (hlHLZSq u)⁻¹=1
      exact mul_inv_cancel₀ h₀
    have hB (k : Fin m) : hlHLZBilin (A k) u u = a^2*hlHLZBilin (A k) v v := by
      unfold hlHLZBilin
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [v]
      field_simp
    have hDiag : hlHLZDiagValue A u = (hlHLZSq u)^2*hlHLZDiagValue A v := by
      unfold hlHLZDiagValue
      simp only [hB,mul_pow,hSq,Finset.mul_sum]
    rw [hDiag]
    exact mul_le_mul_of_nonneg_left (hM v hv) (sq_nonneg _)

lemma hlHLZWeighted (r s x y : ℝ) (hr : 0≤r) (hs : 0≤s)
    (hx : r=0 → x=0) (hy : s=0 → y=0) :
    (x-y)^2≤(r+s)*(x^2/r+y^2/s) := by
  by_cases hr₀ : r=0
  · rw [hx hr₀,hr₀]
    by_cases hs₀ : s=0
    · simp [hy hs₀,hs₀]
    · field_simp <;> nlinarith
  · by_cases hs₀ : s=0
    · rw [hy hs₀,hs₀]
      field_simp <;> nlinarith
    · have hs' : 0<s := lt_of_le_of_ne hs (Ne.symm hs₀)
      have hr' : 0<r := lt_of_le_of_ne hr (Ne.symm hr₀)
      have e : (r+s)*(x^2/r+y^2/s)-(x-y)^2 = (s*x+r*y)^2/(r*s) := by
        field_simp
        ring
      linarith [div_nonneg (sq_nonneg (s*x+r*y)) (mul_nonneg hr hs)]

lemma hlHLZDiagOverScale {n m : ℕ} (A : Fin m → Fin n → Fin n → ℝ) (u : Fin n → ℝ)
    (M : ℝ) (hM : ∀ v ∈ hlHLZUnit n, hlHLZDiagValue A v≤M) :
    hlHLZDiagValue A u/hlHLZSq u≤hlHLZSq u*M := by
  by_cases h : hlHLZSq u=0
  · simp [h]
  · apply (div_le_iff₀ (lt_of_le_of_ne (hlHLZSqNonneg u) (Ne.symm h))).mpr
    simpa only [pow_two,mul_right_comm] using hlHLZScale A u M hM

lemma hlHLZBilinLeDiag {n m : ℕ} (A : Fin m → Fin n → Fin n → ℝ)
    (hA : ∀ k i j, A k i j=A k j i)
    {u v : Fin n → ℝ} (hu : u∈hlHLZUnit n) (hv : v∈hlHLZUnit n)
    (M : ℝ) (hM : ∀ w ∈ hlHLZUnit n, hlHLZDiagValue A w≤M) :
    (∑ k, (hlHLZBilin (A k) u v)^2)≤M := by
  let r := hlHLZSq (u+v)
  let s := hlHLZSq (u-v)
  have hrs : r+s=4 := by
    dsimp [r,s]
    rw [hlHLZParallelogram]
    change hlHLZSq u=1 at hu
    change hlHLZSq v=1 at hv
    rw [hu,hv]
    norm_num
  have hK (k : Fin m) :
      16*(hlHLZBilin (A k) u v)^2 ≤
      4*((hlHLZBilin (A k) (u+v) (u+v))^2/r+(hlHLZBilin (A k) (u-v) (u-v))^2/s) := by
    have h := hlHLZWeighted r s (hlHLZBilin (A k) (u+v) (u+v))
      (hlHLZBilin (A k) (u-v) (u-v)) (hlHLZSqNonneg _) (hlHLZSqNonneg _)
      (fun hr => by rw [hlHLZSqZero (u+v) hr]; simp [hlHLZBilin])
      (fun hs => by rw [hlHLZSqZero (u-v) hs]; simp [hlHLZBilin])
    rw [hrs,←hlHLZPolar (A k) (hA k) u v] at h
    nlinarith
  have hS := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => hK k)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,div_eq_mul_inv,←Finset.sum_mul] at hS
  change 16*(∑ k, (hlHLZBilin (A k) u v)^2) ≤
    4*(hlHLZDiagValue A (u+v)/r+hlHLZDiagValue A (u-v)/s) at hS
  have hp := hlHLZDiagOverScale A (u+v) M hM
  have hm := hlHLZDiagOverScale A (u-v) M hM
  change hlHLZDiagValue A (u+v)/r≤r*M at hp
  change hlHLZDiagValue A (u-v)/s≤s*M at hm
  nlinarith [congrArg (fun x => x*M) hrs]

def hlHLZDiagonals {m n : ℕ} (A : Fin m → Fin n → Fin n → ℝ) : Set ℝ :=
  hlHLZDiagValue A '' hlHLZUnit n

def hlHLZBilins {m n : ℕ} (A : Fin m → Fin n → Fin n → ℝ) : Set ℝ :=
  {z | ∃ u ∈ hlHLZUnit n, ∃ v ∈ hlHLZUnit n, z = ∑ k, (hlHLZBilin (A k) u v)^2}

def hlHLZPrintedMaxima : Prop :=
  ∀ n m : ℕ, 0<n → ∀ A : Fin m → Fin n → Fin n → ℝ, (∀ k i j, A k i j=A k j i) →
    ∃ M : ℝ, IsGreatest (hlHLZDiagonals A) M ∧ IsGreatest (hlHLZBilins A) M

theorem hlProveHLZPrintedMaxima : hlHLZPrintedMaxima := by
  intro n m hn A hA
  have hNE : (hlHLZUnit n).Nonempty := by
    refine ⟨Pi.single ⟨0,hn⟩ 1,?_⟩
    simp [hlHLZUnit,hlHLZSq,Pi.single_apply,Finset.sum_ite_eq']
  have hClosed : IsClosed (hlHLZUnit n) := by
    unfold hlHLZUnit
    exact isClosed_eq (by unfold hlHLZSq; fun_prop) continuous_const
  have hBound : hlHLZUnit n ⊆ Set.Icc (fun _ => -1) (fun _ => 1) := by
    intro u hu
    constructor <;> intro i
    all_goals
      have hi : (u i)^2 ≤ hlHLZSq u :=
        Finset.single_le_sum (f:=fun i => (u i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
      change hlHLZSq u=1 at hu
      rw [hu] at hi
      change _ ≤ _
      nlinarith
  have hCompact := IsCompact.of_isClosed_subset isCompact_Icc hClosed hBound
  have hc : Continuous (hlHLZDiagValue A) := by
    unfold hlHLZDiagValue hlHLZBilin
    fun_prop
  have hValueCompact := hCompact.image hc
  obtain ⟨M,hM⟩ := hValueCompact.exists_isGreatest (hNE.image (hlHLZDiagValue A))
  have h' (u : Fin n → ℝ) (hu : u∈hlHLZUnit n) : hlHLZDiagValue A u≤M := hM.2 ⟨u,hu,rfl⟩
  refine ⟨M,hM,?_,?_⟩
  · obtain ⟨u,hu,rfl⟩ := hM.1
    exact ⟨u,hu,u,hu,rfl⟩
  · rintro z ⟨u,hu,v,hv,rfl⟩
    exact hlHLZBilinLeDiag A hA hu hv M h'

def hlMSClique {n : ℕ} (E : Finset (Fin n × Fin n)) (s : Finset (Fin n)) : Prop :=
  ∀ i∈s, ∀ j∈s, i≠j → (i,j)∈E ∨ (j,i)∈E

noncomputable def hlMSPositive {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => 0<x i)

def hlMSDeltaDir {n : ℕ} (p q : Fin n) : Fin n → ℝ :=
  Pi.single p 1-Pi.single q 1

lemma hlMSBilinAdd1 {n : ℕ} (A : Fin n → Fin n → ℝ) (u v w : Fin n → ℝ) :
    hlHLZBilin A (u+v) w = hlHLZBilin A u w+hlHLZBilin A v w := by
  simp [hlHLZBilin,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

lemma hlMSBilinAdd2 {n : ℕ} (A : Fin n → Fin n → ℝ) (u v w : Fin n → ℝ) :
    hlHLZBilin A u (v+w) = hlHLZBilin A u v+hlHLZBilin A u w := by
  simp [hlHLZBilin,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

lemma hlMSBilinSub1 {n : ℕ} (A : Fin n → Fin n → ℝ) (u v w : Fin n → ℝ) :
    hlHLZBilin A (u-v) w = hlHLZBilin A u w-hlHLZBilin A v w := by
  simp [hlHLZBilin,Pi.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]

lemma hlMSBilinSub2 {n : ℕ} (A : Fin n → Fin n → ℝ) (u v w : Fin n → ℝ) :
    hlHLZBilin A u (v-w) = hlHLZBilin A u v-hlHLZBilin A u w := by
  simp [hlHLZBilin,Pi.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]

lemma hlMSBilinSmul1 {n : ℕ} (A : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) (t : ℝ) :
    hlHLZBilin A (t • u) v = t*hlHLZBilin A u v := by
  unfold hlHLZBilin
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change A i j*(t*u i)*v j=t*(A i j*u i*v j)
  ring

lemma hlMSBilinSmul2 {n : ℕ} (A : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) (t : ℝ) :
    hlHLZBilin A u (t • v) = t*hlHLZBilin A u v := by
  unfold hlHLZBilin
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change A i j*u i*(t*v j)=t*(A i j*u i*v j)
  ring

lemma hlMSBilinSingleRow {n : ℕ} (A : Fin n → Fin n → ℝ) (p : Fin n) (x : Fin n → ℝ) :
    hlHLZBilin A (Pi.single p 1) x = ∑ i, A p i*x i := by
  unfold hlHLZBilin
  simp only [Pi.single_apply, mul_ite,ite_mul,mul_zero,zero_mul,mul_one,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

lemma hlMSBilinSingle {n : ℕ} (A : Fin n → Fin n → ℝ) (p q : Fin n) :
    hlHLZBilin A (Pi.single p 1) (Pi.single q 1) = A p q := by
  rw [hlMSBilinSingleRow]
  simp [Pi.single_apply,mul_ite,Finset.sum_ite_eq']

lemma hlMSAdjSymm {n : ℕ} (E : Finset (Fin n × Fin n)) (i j : Fin n) :
    hlMSAdj E i j=hlMSAdj E j i := by simp only [hlMSAdj,or_comm]

lemma hlMSAdjDiagZero {n : ℕ} (E : Finset (Fin n × Fin n))
    (hE : ∀ e∈E, e.1<e.2) (i : Fin n) : hlMSAdj E i i=0 := by
  have hi : (i,i)∉E := fun h => (lt_irrefl i) (hE _ h)
  simp [hlMSAdj,hi]

lemma hlMSDeltaObjective {n : ℕ} (E : Finset (Fin n × Fin n))
    (hE : ∀ e∈E, e.1<e.2) (x : Fin n → ℝ) (p q : Fin n)
    (h : ¬((p,q)∈E ∨ (q,p)∈E)) (t : ℝ) :
    hlMSQuad (hlMSAdj E) (x+t • hlMSDeltaDir p q) =
      hlMSQuad (hlMSAdj E) x+2*t*((∑ i, hlMSAdj E p i*x i) - ∑ i, hlMSAdj E q i*x i) := by
  let A := hlMSAdj E
  let d := hlMSDeltaDir p q
  change hlHLZBilin A (x+t • d) (x+t • d) =
    hlHLZBilin A x x+2*t*((∑ i, A p i*x i) - ∑ i, A q i*x i)
  have hd : hlHLZBilin A d d = 0 := by
    dsimp [d,hlMSDeltaDir,A]
    simp only [hlMSBilinSub1,hlMSBilinSub2,hlMSBilinSingle,hlMSAdjDiagZero E hE,
      show hlMSAdj E p q=0 by simp [hlMSAdj,h],
      show hlMSAdj E q p=0 by rw [hlMSAdjSymm E q p]; simp [hlMSAdj,h],sub_zero]
  have hdx : hlHLZBilin A d x = (∑ i, A p i*x i) - ∑ i, A q i*x i := by
    dsimp [d,hlMSDeltaDir]
    rw [hlMSBilinSub1,hlMSBilinSingleRow,hlMSBilinSingleRow]
  have hx : hlHLZBilin A x d = hlHLZBilin A d x := hlHLZSymm A (hlMSAdjSymm E) x d
  simp only [hlMSBilinAdd1,hlMSBilinAdd2,hlMSBilinSmul1,hlMSBilinSmul2,hd,hx,hdx]
  ring

lemma hlMSShiftVector {n : ℕ} (x : Fin n → ℝ) (p q : Fin n) (hpq : p≠q) (i : Fin n) :
    (x+x q • hlMSDeltaDir p q) i =
      if i=p then x p+x q else if i=q then 0 else x i := by
  change x i+x q*((Pi.single p 1 : Fin n → ℝ) i - (Pi.single q 1 : Fin n → ℝ) i)=_
  by_cases hi : i=p
  · subst i
    simp [Pi.single_apply,hpq]
  · by_cases hj : i=q
    · subst i
      simp [Pi.single_apply,hpq,Ne.symm hpq]
    · simp [Pi.single_apply,hi,hj]

lemma hlMSShiftSimplex {n : ℕ} (x : Fin n → ℝ) (hx : x∈stdSimplex ℝ (Fin n))
    (p q : Fin n) (hpq : p≠q) :
    x+x q • hlMSDeltaDir p q∈stdSimplex ℝ (Fin n) := by
  refine ⟨fun i => ?_,?_⟩
  · rw [hlMSShiftVector x p q hpq i]
    split_ifs
    · exact add_nonneg (hx.1 p) (hx.1 q)
    · exact le_rfl
    · exact hx.1 i
  · change (∑ i, (x i+x q*((Pi.single p 1 : Fin n → ℝ) i - (Pi.single q 1 : Fin n → ℝ) i)))=1
    simp [Pi.single_apply,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_ite,
      Finset.sum_ite_eq',hx.2]

lemma hlMSShiftSupport {n : ℕ} (x : Fin n → ℝ) (p q : Fin n)
    (hpq : p≠q) (hp : 0<x p) (hq : 0<x q) :
    (hlMSPositive (x+x q • hlMSDeltaDir p q)).card < (hlMSPositive x).card := by
  have hSub : hlMSPositive (x+x q • hlMSDeltaDir p q) ⊆ (hlMSPositive x).erase q := by
    intro i hi
    simp only [hlMSPositive,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase] at *
    rw [hlMSShiftVector x p q hpq i] at hi
    by_cases h : i=p
    · simpa [h] using And.intro hpq hp
    · by_cases e : i=q
      · simp [e,Ne.symm hpq] at hi
      · exact ⟨e,by simpa [h,e] using hi⟩
  exact (Finset.card_le_card hSub).trans_lt
    (Finset.card_erase_lt_of_mem (by simpa [hlMSPositive] using hq))

lemma hlMSCompressSupport {n : ℕ} (E : Finset (Fin n × Fin n))
    (hE : ∀ e∈E, e.1<e.2) (x : Fin n → ℝ) (hx : x∈stdSimplex ℝ (Fin n)) :
    ∃ y∈stdSimplex ℝ (Fin n), hlMSClique E (hlMSPositive y) ∧
      hlMSQuad (hlMSAdj E) x≤hlMSQuad (hlMSAdj E) y := by
  classical
  let A := hlMSAdj E
  have main (c : ℕ) : ∀ x : Fin n → ℝ, x∈stdSimplex ℝ (Fin n) →
      (hlMSPositive x).card=c → ∃ y∈stdSimplex ℝ (Fin n),
        hlMSClique E (hlMSPositive y) ∧ hlMSQuad A x≤hlMSQuad A y := by
    induction c using Nat.strong_induction_on with
    | ind c ih =>
      intro x hx hc
      by_cases h : hlMSClique E (hlMSPositive x)
      · exact ⟨x,hx,h,le_rfl⟩
      · unfold hlMSClique at h
        push Not at h
        obtain ⟨p,hp,q,hq,hpq,he⟩ := h
        have he' : ¬((p,q)∈E ∨ (q,p)∈E) := fun h => h.elim he.1 he.2
        have hp' : 0<x p := by simpa [hlMSPositive] using hp
        have hq' : 0<x q := by simpa [hlMSPositive] using hq
        by_cases hd : (∑ i, A q i*x i) ≤ (∑ i, A p i*x i)
        · let z := x+x q • hlMSDeltaDir p q
          have hz := hlMSShiftSimplex x hx p q hpq
          have hcard := hlMSShiftSupport x p q hpq hp' hq'
          have hv := ih (hlMSPositive z).card (hcard.trans_eq hc) z hz rfl
          obtain ⟨y,hy,hCy,hval⟩ := hv
          refine ⟨y,hy,hCy,le_trans ?_ hval⟩
          change hlMSQuad A x≤hlMSQuad A z
          rw [show hlMSQuad A z = _ from hlMSDeltaObjective E hE x p q he' (x q)]
          linarith [mul_nonneg hq'.le (sub_nonneg.mpr hd)]
        · let z := x+x p • hlMSDeltaDir q p
          have hz := hlMSShiftSimplex x hx q p hpq.symm
          have hcard := hlMSShiftSupport x q p hpq.symm hq' hp'
          have hv := ih (hlMSPositive z).card (hcard.trans_eq hc) z hz rfl
          obtain ⟨y,hy,hCy,hval⟩ := hv
          refine ⟨y,hy,hCy,le_trans ?_ hval⟩
          change hlMSQuad A x≤hlMSQuad A z
          rw [show hlMSQuad A z = _ from hlMSDeltaObjective E hE x q p (fun he'' => he' (Or.symm he'')) (x p)]
          linarith [mul_nonneg hp'.le (sub_nonneg.mpr (le_of_not_ge hd))]
  exact main (hlMSPositive x).card x hx rfl
lemma hlMSZeroOffPositive {n : ℕ} (x : Fin n → ℝ) (hx : x∈stdSimplex ℝ (Fin n))
    {i : Fin n} (hi : i∉hlMSPositive x) : x i=0 := by
  simp [hlMSPositive] at hi
  exact le_antisymm hi (hx.1 i)

lemma hlMSPositiveSum {n : ℕ} (x : Fin n → ℝ) (hx : x∈stdSimplex ℝ (Fin n)) :
    (∑ i∈hlMSPositive x, x i)=1 :=
  (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hlMSZeroOffPositive x hx hi)).trans hx.2

lemma hlMSPositiveSumSq {n : ℕ} (x : Fin n → ℝ) (hx : x∈stdSimplex ℝ (Fin n)) :
    (∑ i∈hlMSPositive x, (x i)^2)=hlHLZSq x := by
  unfold hlHLZSq
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
    rw [hlMSZeroOffPositive x hx hi]; norm_num)

lemma hlMSCliqueObjective {n : ℕ} (E : Finset (Fin n × Fin n))
    (hE : ∀ e∈E, e.1<e.2) (x : Fin n → ℝ) (hx : x∈stdSimplex ℝ (Fin n))
    (hC : hlMSClique E (hlMSPositive x)) :
    hlMSQuad (hlMSAdj E) x=1-hlHLZSq x := by
  have hterm (i j : Fin n) : hlMSAdj E i j*x i*x j =
      x i*x j - (if i=j then (x i)^2 else 0) := by
    by_cases hij : i=j
    · subst j
      rw [hlMSAdjDiagZero E hE]
      simp [pow_two]
    · simp only [if_neg hij,sub_zero]
      by_cases hi : i∈hlMSPositive x
      · by_cases hj : j∈hlMSPositive x
        · simp [hlMSAdj,hC i hi j hj hij]
        · simp [hlMSZeroOffPositive x hx hj]
      · simp [hlMSZeroOffPositive x hx hi]
  have hInner (i : Fin n) : (∑ j, hlMSAdj E i j*x i*x j)=x i-(x i)^2 := by
    simp only [hterm,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,hx.2,mul_one]
  unfold hlMSQuad hlHLZSq
  simp only [hInner,Finset.sum_sub_distrib,hx.2]

lemma hlMSAdjEdgeObjective {n : ℕ} (E : Finset (Fin n × Fin n))
    (hE : ∀ e∈E, e.1<e.2) (x : Fin n → ℝ) (hx : x∈stdSimplex ℝ (Fin n)) :
    hlMSQuad (hlMSAdj E) x=2*(∑ e∈E, x e.1*x e.2) := by
  have e := hlMSQuadAdj E hE x 1 hx
  norm_num at e
  unfold hlMSQuad at e ⊢
  simp only [add_mul,Finset.sum_add_distrib,one_mul,←Finset.mul_sum,hx.2,mul_one] at e
  linarith

lemma hlMSCliqueLowerWeight {n : ℕ} (x : Fin n → ℝ) (hx : x∈stdSimplex ℝ (Fin n))
    (ω : ℕ) (hω : 0<ω) (hC : (hlMSPositive x).card≤ω) :
    1/(ω:ℝ)≤hlHLZSq x := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (hlMSPositive x) (fun _ => (1:ℝ)) x
  simp only [one_mul,one_pow,hlMSPositiveSum x hx,hlMSPositiveSumSq x hx,
    Finset.sum_const,nsmul_eq_mul,mul_one] at hCS
  have hcard : ((hlMSPositive x).card:ℝ)≤ω := by exact_mod_cast hC
  apply (div_le_iff₀ (by exact_mod_cast hω : (0:ℝ)<ω)).mpr
  exact hCS.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hcard (hlHLZSqNonneg x))

lemma hlMSLargestClique {n : ℕ} (hn : 0<n) (E : Finset (Fin n × Fin n)) :
    ∃ C : Finset (Fin n), hlMSClique E C ∧ 0<C.card ∧
      ∀ B : Finset (Fin n), hlMSClique E B → B.card≤C.card := by
  classical
  let pool := (Finset.univ.powerset).filter (hlMSClique E)
  let i : Fin n := ⟨0,hn⟩
  have hs : ({i} : Finset (Fin n))∈pool := by
    simp only [pool,Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and,hlMSClique,
      Finset.mem_singleton]
    intro p hp q hq neq
    exact False.elim (neq (hp.trans hq.symm))
  obtain ⟨C,hC,hmax⟩ := Finset.exists_max_image pool Finset.card ⟨_,hs⟩
  refine ⟨C,(Finset.mem_filter.mp hC).2,?_,fun B hB => ?_⟩
  · have h := hmax _ hs
    simpa using h
  · exact hmax B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hB⟩)

lemma hlMSUniformClique {n : ℕ} (C : Finset (Fin n)) (hC : 0<C.card) :
    ∃ x∈stdSimplex ℝ (Fin n),
      hlMSPositive x=C ∧ hlHLZSq x=1/(C.card:ℝ) := by
  let a := (1:ℝ)/C.card
  have hc : (0:ℝ)<C.card := by exact_mod_cast hC
  have ha : 0<a := div_pos zero_lt_one hc
  let x : Fin n → ℝ := fun i => if i∈C then a else 0
  have hs : (∑ i, x i)=1 := by
    have h : (∑ i, x i) = ∑ i∈C, a := by
      rw [←Finset.sum_filter]
      simp [x]
    rw [h,Finset.sum_const,nsmul_eq_mul]
    dsimp [a]
    field_simp
  have hp : hlMSPositive x=C := by
    ext i
    by_cases h : i∈C <;> simp [hlMSPositive,x,h,ha]
  have hSq : hlHLZSq x=1/(C.card:ℝ) := by
    unfold hlHLZSq
    have h : (∑ i, (x i)^2) = ∑ i∈C, a^2 := by
      calc
        _ = ∑ i∈C, (x i)^2 := (Finset.sum_subset (Finset.subset_univ _)
          (fun i _ hi => by simp [x,hi])).symm
        _ = _ := Finset.sum_congr rfl (fun i hi => by simp [x,hi])
    rw [h,Finset.sum_const,nsmul_eq_mul]
    dsimp [a]
    field_simp
  refine ⟨x,⟨fun i => ?_,hs⟩,hp,hSq⟩
  simp [x,ite_nonneg,ha.le]

def hlMSEdgeValues {n : ℕ} (E : Finset (Fin n × Fin n)) : Set ℝ :=
  (fun x : Fin n → ℝ => ∑ e∈E, x e.1*x e.2) '' stdSimplex ℝ (Fin n)

def hlPrintedMotzkinStraus : Prop :=
  ∀ (n : ℕ) (E : Finset (Fin n × Fin n)), 0<n → (∀ e∈E, e.1<e.2) →
    ∀ ω : ℕ, (∃ C : Finset (Fin n), hlMSClique E C ∧ C.card=ω) →
      (∀ B : Finset (Fin n), hlMSClique E B → B.card≤ω) →
      ∃ V : ℝ, IsGreatest (hlMSEdgeValues E) V ∧ 1-1/(ω:ℝ)=2*V

theorem hlProvePrintedMotzkinStraus : hlPrintedMotzkinStraus := by
  intro n E hn hE ω hω hMax
  obtain ⟨C,hC,hcard⟩ := hω
  have hpos : 0<ω := by
    obtain ⟨B,hB,hBpos,_⟩ := hlMSLargestClique hn E
    exact hBpos.trans_le (hMax B hB)
  obtain ⟨x,hx,hCx,hSq⟩ := hlMSUniformClique C (hcard.symm ▸ hpos)
  rw [hcard] at hSq
  let V := ∑ e∈E, x e.1*x e.2
  have hV : 2*V=1-1/(ω:ℝ) := by
    rw [←hlMSAdjEdgeObjective E hE x hx,hlMSCliqueObjective E hE x hx (hCx.symm ▸ hC),hSq]
  refine ⟨V,⟨⟨x,hx,rfl⟩,?_⟩,hV.symm⟩
  rintro z ⟨y,hy,rfl⟩
  obtain ⟨z,hz,hCz,hLe⟩ := hlMSCompressSupport E hE y hy
  have hLower := hlMSCliqueLowerWeight z hz ω hpos (hMax (hlMSPositive z) hCz)
  rw [hlMSAdjEdgeObjective E hE y hy,hlMSCliqueObjective E hE z hz hCz] at hLe
  linarith

abbrev HlNesterovPairs (n : ℕ) := {p : Fin n × Fin n // p.1<p.2}

lemma hlNesterovPairCount (n : ℕ) : Fintype.card (HlNesterovPairs n)=n*(n-1)/2 := by
  unfold HlNesterovPairs
  rw [Fintype.card_subtype,←Finset.univ_product_univ,Finset.card_product_filter_lt,
    Finset.card_univ,Fintype.card_fin,Nat.choose_two_right]

def hlNesterovNonedges {n : ℕ} (E : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => e.1<e.2 ∧ e∉E)

def hlNesterovCoefficient {n : ℕ} (E : Finset (Fin n × Fin n)) (x : Fin n → ℝ)
    (p : HlNesterovPairs n) : ℝ :=
  if p.val∈E then 0 else x p.val.1*x p.val.2

def hlNesterovEnergy {n : ℕ} (E : Finset (Fin n × Fin n)) (x : Fin n → ℝ) : ℝ :=
  ∑ p, (hlNesterovCoefficient E x p)^2

def hlNesterovForm {n : ℕ} (E : Finset (Fin n × Fin n)) (x : Fin n → ℝ)
    (y : HlNesterovPairs n → ℝ) : ℝ :=
  ∑ p, hlNesterovCoefficient E x p*y p

def hlNesterovNormY {n : ℕ} (y : HlNesterovPairs n → ℝ) : ℝ := ∑ p, (y p)^2

def hlNesterovValues {n : ℕ} (E : Finset (Fin n × Fin n)) : Set ℝ :=
  {s | ∃ (x : Fin n → ℝ) (y : HlNesterovPairs n → ℝ),
    hlHLZSq x+hlNesterovNormY y=1 ∧ s=hlNesterovForm E x y}

lemma hlNesterovEnergyEdges {n : ℕ} (E : Finset (Fin n × Fin n)) (x : Fin n → ℝ) :
    hlNesterovEnergy E x = ∑ e∈hlNesterovNonedges E, (x e.1)^2*(x e.2)^2 := by
  unfold hlNesterovEnergy hlNesterovCoefficient
  have he : ∀ p : HlNesterovPairs n,
      (if p.val∈E then 0 else x p.val.1*x p.val.2)^2 =
        if p.val∉E then (x p.val.1)^2*(x p.val.2)^2 else 0 := by
    intro p
    by_cases hp : p.val∈E <;> simp [hp,mul_pow]
  simp_rw [he,←Finset.sum_filter]
  apply Finset.sum_bij (fun (p : HlNesterovPairs n) _ => p.val)
  · intro p hp
    simp only [hlNesterovNonedges,Finset.mem_filter,Finset.mem_univ,true_and] at *
    exact ⟨p.property,hp⟩
  · intro a ha b hb h
    exact Subtype.ext h
  · intro e he
    simp only [hlNesterovNonedges,Finset.mem_filter,Finset.mem_univ,true_and] at he
    exact ⟨⟨e,he.1⟩,by simp [he.2],rfl⟩
  · intro p hp
    rfl

lemma hlNesterovScaledEnergy {n : ℕ} (E : Finset (Fin n × Fin n)) (x z : Fin n → ℝ)
    (s : ℝ) (h : ∀ i, (x i)^2=s*z i) :
    hlNesterovEnergy E x=s^2*(∑ e∈hlNesterovNonedges E, z e.1*z e.2) := by
  rw [hlNesterovEnergyEdges,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [h e.1,h e.2]
  ring

lemma hlNesterovEnergyBound {n : ℕ} (E : Finset (Fin n × Fin n)) (x : Fin n → ℝ)
    {K : ℝ} (hK : ∀ z∈stdSimplex ℝ (Fin n), (∑ e∈hlNesterovNonedges E, z e.1*z e.2)≤K) :
    hlNesterovEnergy E x≤(hlHLZSq x)^2*K := by
  by_cases h : hlHLZSq x=0
  · rw [hlHLZSqZero x h]
    simp [hlNesterovEnergyEdges,hlHLZSq]
  · let z : Fin n → ℝ := fun i => (x i)^2/hlHLZSq x
    have h₀ : 0<hlHLZSq x := lt_of_le_of_ne (hlHLZSqNonneg x) (Ne.symm h)
    have hs : ∀ i, (x i)^2=hlHLZSq x*z i := by
      intro i
      dsimp [z]
      field_simp
    have hz : z∈stdSimplex ℝ (Fin n) := by
      refine ⟨fun i => div_nonneg (sq_nonneg _) h₀.le,?_⟩
      change (∑ i, (x i)^2/hlHLZSq x)=1
      simp only [div_eq_mul_inv,←Finset.sum_mul]
      change hlHLZSq x*(hlHLZSq x)⁻¹=1
      exact mul_inv_cancel₀ h
    rw [hlNesterovScaledEnergy E x z (hlHLZSq x) hs]
    exact mul_le_mul_of_nonneg_left (hK z hz) (sq_nonneg _)

lemma hlNesterovProductBound (a b : ℝ) (ha : 0≤a) (h : a+b=1) :
    a^2*b≤4/27 := by
  have h' := mul_nonneg (sq_nonneg (a-2/3)) (show 0≤a+1/3 by linarith)
  have hb : b=1-a := by linarith
  rw [hb]
  nlinarith

lemma hlNesterovFormBound {n : ℕ} (E : Finset (Fin n × Fin n))
    (x : Fin n → ℝ) (y : HlNesterovPairs n → ℝ) {K : ℝ}
    (hK₀ : 0≤K)
    (hK : ∀ z∈stdSimplex ℝ (Fin n), (∑ e∈hlNesterovNonedges E, z e.1*z e.2)≤K)
    (hU : hlHLZSq x+hlNesterovNormY y=1) :
    hlNesterovForm E x y≤Real.sqrt ((4/27)*K) := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (hlNesterovCoefficient E x) y
  change (hlNesterovForm E x y)^2 ≤ hlNesterovEnergy E x*hlNesterovNormY y at hCS
  have hY : 0≤hlNesterovNormY y := Finset.sum_nonneg (fun p _ => sq_nonneg _)
  have hE := mul_le_mul_of_nonneg_right (hlNesterovEnergyBound E x hK) hY
  have hV := mul_le_mul_of_nonneg_right (hlNesterovProductBound _ _ (hlHLZSqNonneg x) hU) hK₀
  have hRat : 0≤(4/27:ℝ)*K := by positivity
  have hSq : (hlNesterovForm E x y)^2≤(Real.sqrt ((4/27)*K))^2 := by
    rw [Real.sq_sqrt hRat]
    calc
      _ ≤ hlNesterovEnergy E x*hlNesterovNormY y := hCS
      _ ≤ (hlHLZSq x)^2*K*hlNesterovNormY y := hE
      _ = (hlHLZSq x)^2*hlNesterovNormY y*K := by ring
      _ ≤ _ := hV
  by_cases h0 : 0≤hlNesterovForm E x y
  · exact (sq_le_sq₀ h0 (Real.sqrt_nonneg _)).mp hSq
  · exact (le_of_not_ge h0).trans (Real.sqrt_nonneg _)
def hlNesterovStable {n : ℕ} (E : Finset (Fin n × Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ i∈C, ∀ j∈C, i≠j → (i,j)∉E ∧ (j,i)∉E

lemma hlNesterovStableClique {n : ℕ} (E : Finset (Fin n × Fin n)) (C : Finset (Fin n))
    (hE : ∀ e∈E, e.1<e.2) : hlNesterovStable E C ↔ hlMSClique (hlNesterovNonedges E) C := by
  constructor
  · intro h i hi j hj hij
    obtain ⟨hp,hq⟩ := h i hi j hj hij
    rcases lt_or_gt_of_ne hij with h₁|h₂
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁,hp⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₂,hq⟩)
  · intro h i hi j hj hij
    rcases h i hi j hj hij with hv|hv
    · obtain ⟨hij,hN⟩ := (Finset.mem_filter.mp hv).2
      exact ⟨hN,fun h => (not_lt_of_ge hij.le) (hE _ h)⟩
    · obtain ⟨hij,hN⟩ := (Finset.mem_filter.mp hv).2
      exact ⟨fun h => (not_lt_of_ge hij.le) (hE _ h),hN⟩

lemma hlNesterovAttainment {n : ℕ} (hn : 0<n) (E : Finset (Fin n × Fin n))
    {K : ℝ} (hK₀ : 0≤K)
    (z : Fin n → ℝ) (hz : z∈stdSimplex ℝ (Fin n))
    (hK : (∑ e∈hlNesterovNonedges E, z e.1*z e.2)=K) :
    Real.sqrt ((4/27)*K) ∈ hlNesterovValues E := by
  by_cases he : K=0
  · let x : Fin n → ℝ := Pi.single ⟨0,hn⟩ 1
    have hx : hlHLZSq x=1 := by
      have hx : x∈hlHLZUnit n := by
        simp [x,hlHLZUnit,hlHLZSq,Pi.single_apply,Finset.sum_ite_eq']
      exact hx
    exact ⟨x,0,by simp [hlNesterovNormY,hx],by simp [hlNesterovForm,he]⟩
  · let x : Fin n → ℝ := fun i => Real.sqrt ((2/3)*z i)
    have hX : ∀ i, (x i)^2=(2/3)*z i :=
      fun i => Real.sq_sqrt (mul_nonneg (by norm_num) (hz.1 i))
    have hsumX : hlHLZSq x=2/3 := by
      unfold hlHLZSq
      simp only [hX,←Finset.mul_sum,hz.2,mul_one]
    let P := hlNesterovEnergy E x
    have hP : P=(2/3)^2*K := by
      change hlNesterovEnergy E x=_
      rw [hlNesterovScaledEnergy E x z (2/3) hX,hK]
    have hp : 0<P := by
      rw [hP]
      exact mul_pos (by norm_num) (lt_of_le_of_ne hK₀ (Ne.symm he))
    let a := Real.sqrt (3*P)
    have ha2 : a^2=3*P := Real.sq_sqrt (by positivity)
    have ha : 0<a := Real.sqrt_pos_of_pos (by positivity)
    let y : HlNesterovPairs n → ℝ := fun p => hlNesterovCoefficient E x p/a
    have hy : hlNesterovNormY y=1/3 := by
      unfold hlNesterovNormY
      dsimp [y]
      simp_rw [div_pow]
      simp only [div_eq_mul_inv,←Finset.sum_mul,ha2]
      change P*(3*P)⁻¹=1/3
      field_simp
    have hform : hlNesterovForm E x y=P/a := by
      unfold hlNesterovForm
      simp only [y,div_eq_mul_inv,pow_two,←mul_assoc,←Finset.sum_mul,P,hlNesterovEnergy]
    have hf : (P/a)^2=(4/27)*K := by
      rw [div_pow,ha2]
      field_simp
      nlinarith [hP]
    have hF : Real.sqrt ((4/27)*K)=hlNesterovForm E x y := by
      rw [hform]
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg hp.le ha.le)).mp
      rw [Real.sq_sqrt (by positivity),hf]
    exact ⟨x,y,by rw [hsumX,hy]; norm_num,hF⟩

def hlPrintedNesterov : Prop :=
  ∀ (n : ℕ) (E : Finset (Fin n × Fin n)), 0<n → (∀ e∈E, e.1<e.2) →
    ∀ α : ℕ, (∃ C : Finset (Fin n), hlNesterovStable E C ∧ C.card=α) →
      (∀ B : Finset (Fin n), hlNesterovStable E B → B.card≤α) →
      ∃ V : ℝ, IsGreatest (hlNesterovValues E) V ∧
        Real.sqrt (1-1/(α:ℝ))=3*Real.sqrt (3/2)*V

theorem hlProvePrintedNesterov : hlPrintedNesterov := by
  intro n E hn hE α hα hMax
  obtain ⟨C,hC,hcard⟩ := hα
  have hNe : ∀ e∈hlNesterovNonedges E, e.1<e.2 :=
    fun e he => (Finset.mem_filter.mp he).2.1
  obtain ⟨K,hK,EQ⟩ := hlProvePrintedMotzkinStraus n (hlNesterovNonedges E) hn hNe α
    ⟨C,(hlNesterovStableClique E C hE).mp hC,hcard⟩
    (fun B hB => hMax B ((hlNesterovStableClique E B hE).mpr hB))
  obtain ⟨z,hz,hzK⟩ := hK.1
  have h₀ : 0≤K := by
    rw [←hzK]
    exact Finset.sum_nonneg (fun e _ => mul_nonneg (hz.1 e.1) (hz.1 e.2))
  have hBound (x : Fin n → ℝ) (hx : x∈stdSimplex ℝ (Fin n)) :
      (∑ e∈hlNesterovNonedges E, x e.1*x e.2)≤K := hK.2 ⟨x,hx,rfl⟩
  let V := Real.sqrt ((4/27)*K)
  have hV : V∈hlNesterovValues E := hlNesterovAttainment hn E h₀ z hz hzK
  refine ⟨V,⟨hV,?_⟩,?_⟩
  · rintro w ⟨x,y,hxy,rfl⟩
    exact hlNesterovFormBound E x y h₀ hBound hxy
  · rw [EQ]
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ)≤3/2)]
    have hv : V^2=(4/27)*K := Real.sq_sqrt (by positivity)
    rw [hv]
    ring

open Filter Topology
open scoped BigOperators

abbrev HlBorderTensor (n : ℕ) := Fin n → Fin n → Fin n → ℝ

def hlBorderTerms {n : ℕ} (A : HlBorderTensor n) (r : ℕ) : Prop :=
  ∃ (u v w : Fin r → Fin n → ℝ), ∀ i j k, A i j k = ∑ p, u p i*v p j*w p k

noncomputable def hlBorderRank {n : ℕ} (A : HlBorderTensor n) : ℕ :=
  sInf {r | hlBorderTerms A r}

def hlBorderA {n : ℕ} (x₁ x₂ x₃ y₁ y₂ y₃ : Fin n → ℝ) : HlBorderTensor n :=
  fun i j k => x₁ i*x₂ j*y₃ k + x₁ i*y₂ j*x₃ k + y₁ i*x₂ j*x₃ k

noncomputable def hlBorderSeq {n : ℕ} (x₁ x₂ x₃ y₁ y₂ y₃ : Fin n → ℝ) (N : ℕ) :
    HlBorderTensor n :=
  fun i j k =>
    x₁ i*x₂ j*(y₃ k-(N:ℝ)*x₃ k) +
    (x₁ i+(1/(N:ℝ))*y₁ i)*(x₂ j+(1/(N:ℝ))*y₂ j)*((N:ℝ)*x₃ k)

lemma hlBorderTermsAThree {n : ℕ} (x₁ x₂ x₃ y₁ y₂ y₃ : Fin n → ℝ) :
    hlBorderTerms (hlBorderA x₁ x₂ x₃ y₁ y₂ y₃) 3 := by
  refine ⟨![x₁,x₁,y₁],![x₂,y₂,x₂],![y₃,x₃,x₃],fun i j k => ?_⟩
  simp [hlBorderA,Fin.sum_univ_succ,add_assoc]

lemma hlBorderTermsSeqTwo {n : ℕ} (x₁ x₂ x₃ y₁ y₂ y₃ : Fin n → ℝ) (N : ℕ) :
    hlBorderTerms (hlBorderSeq x₁ x₂ x₃ y₁ y₂ y₃ N) 2 := by
  refine ⟨![x₁,fun i => x₁ i+(1/(N:ℝ))*y₁ i],
    ![x₂,fun j => x₂ j+(1/(N:ℝ))*y₂ j],
    ![fun k => y₃ k-(N:ℝ)*x₃ k,fun k => (N:ℝ)*x₃ k],fun i j k => ?_⟩
  simp [hlBorderSeq,Fin.sum_univ_two]

lemma hlBorderPairDependent {n : ℕ} (x y : Fin n → ℝ)
    (h : ¬LinearIndependent ℝ ![x,y]) : y=0 ∨ ∃ a : ℝ, ∀ i, x i=a*y i := by
  rw [linearIndependent_fin2] at h
  change ¬(y≠0 ∧ ∀ a : ℝ, a • y≠x) at h
  by_cases hy : y=0
  · exact Or.inl hy
  · have hv : ¬ ∀ a : ℝ, a • y≠x := fun hv => h ⟨hy,hv⟩
    push Not at hv
    obtain ⟨a,ha⟩ := hv
    exact Or.inr ⟨a,fun i => by simpa using (congrFun ha i).symm⟩

lemma hlBorderTermsDependent {n : ℕ} (x₁ x₂ x₃ y₁ y₂ y₃ : Fin n → ℝ)
    (h : ¬(LinearIndependent ℝ ![x₁,y₁] ∧ LinearIndependent ℝ ![x₂,y₂] ∧
      LinearIndependent ℝ ![x₃,y₃])) :
    hlBorderTerms (hlBorderA x₁ x₂ x₃ y₁ y₂ y₃) 2 := by
  rcases not_and_or.mp h with h|h
  · rcases hlBorderPairDependent x₁ y₁ h with h₀|⟨a,ha⟩
    · refine ⟨![x₁,x₁],![x₂,y₂],![y₃,x₃],fun i j k => ?_⟩
      simp [hlBorderA,Fin.sum_univ_two,h₀]
    · refine ⟨![y₁,y₁],![x₂,y₂],![fun k => a*y₃ k+x₃ k,fun k => a*x₃ k],fun i j k => ?_⟩
      simp [hlBorderA,Fin.sum_univ_two,ha i]
      ring
  · rcases not_and_or.mp h with h|h
    · rcases hlBorderPairDependent x₂ y₂ h with h₀|⟨a,ha⟩
      · refine ⟨![x₁,y₁],![x₂,x₂],![y₃,x₃],fun i j k => ?_⟩
        simp [hlBorderA,Fin.sum_univ_two,h₀]
      · refine ⟨![x₁,y₁],![y₂,y₂],![fun k => a*y₃ k+x₃ k,fun k => a*x₃ k],fun i j k => ?_⟩
        simp [hlBorderA,Fin.sum_univ_two,ha j]
        ring
    · rcases hlBorderPairDependent x₃ y₃ h with h₀|⟨a,ha⟩
      · refine ⟨![x₁,y₁],![y₂,x₂],![x₃,x₃],fun i j k => ?_⟩
        simp [hlBorderA,Fin.sum_univ_two,h₀]
      · refine ⟨![x₁,y₁],![fun j => x₂ j+a*y₂ j,fun j => a*x₂ j],![y₃,y₃],fun i j k => ?_⟩
        simp [hlBorderA,Fin.sum_univ_two,ha k]
        ring

def hlBorderMapVec {n : ℕ} (d : Fin 2 → Fin n) (W : Fin 2 → Fin 2 → ℝ)
    (x : Fin n → ℝ) (i : Fin 2) : ℝ :=
  ∑ p, W i p*x (d p)

lemma hlBorderPairIndependent {n : ℕ} (x y : Fin n → ℝ)
    (h : LinearIndependent ℝ ![x,y]) :
    ∃ (d : Fin 2 → Fin n) (W : Fin 2 → Fin 2 → ℝ),
      hlBorderMapVec d W x = ![1,0] ∧ hlBorderMapVec d W y = ![0,1] := by
  rw [linearIndependent_fin2] at h
  change y≠0 ∧ (∀ a : ℝ, a • y≠x) at h
  have hp : ∃ p, y p≠0 := by
    by_contra! hn
    exact h.1 (funext hn)
  obtain ⟨p,hp⟩ := hp
  have hq : ∃ q, x p*y q-x q*y p≠0 := by
    by_contra! hn
    apply h.2 (x p/y p)
    ext q
    change (x p/y p)*y q=x q
    field_simp
    linarith [hn q]
  obtain ⟨q,hq⟩ := hq
  let D := x p*y q-x q*y p
  change D≠0 at hq
  refine ⟨![p,q],![![y q/D,-y p/D],![-x q/D,x p/D]],?_,?_⟩ <;>
    funext i <;> fin_cases i <;> simp [hlBorderMapVec,Fin.sum_univ_two] <;>
    field_simp <;> dsimp [D] <;> ring

def hlBorderMapTensor {n : ℕ} (d₁ d₂ d₃ : Fin 2 → Fin n)
    (W₁ W₂ W₃ : Fin 2 → Fin 2 → ℝ) (T : HlBorderTensor n) : HlBorderTensor 2 :=
  fun i j k => ∑ p, ∑ q, ∑ r, W₁ i p*W₂ j q*W₃ k r*T (d₁ p) (d₂ q) (d₃ r)

lemma hlBorderMapTerms {n : ℕ} (d₁ d₂ d₃ : Fin 2 → Fin n)
    (W₁ W₂ W₃ : Fin 2 → Fin 2 → ℝ) {T : HlBorderTensor n}
    (h : hlBorderTerms T 2) :
    hlBorderTerms (hlBorderMapTensor d₁ d₂ d₃ W₁ W₂ W₃ T) 2 := by
  obtain ⟨u,v,w,h⟩ := h
  refine ⟨fun a => hlBorderMapVec d₁ W₁ (u a),fun a => hlBorderMapVec d₂ W₂ (v a),
    fun a => hlBorderMapVec d₃ W₃ (w a),fun i j k => ?_⟩
  simp [hlBorderMapTensor,hlBorderMapVec,h,Fin.sum_univ_two]
  ring

def hlBorderW : HlBorderTensor 2 := ![![![0,1],![1,0]],![![1,0],![0,0]]]

lemma hlBorderMapA {n : ℕ} (d₁ d₂ d₃ : Fin 2 → Fin n)
    (W₁ W₂ W₃ : Fin 2 → Fin 2 → ℝ) (x₁ x₂ x₃ y₁ y₂ y₃ : Fin n → ℝ)
    (hx₁ : hlBorderMapVec d₁ W₁ x₁ = ![1,0]) (hy₁ : hlBorderMapVec d₁ W₁ y₁ = ![0,1])
    (hx₂ : hlBorderMapVec d₂ W₂ x₂ = ![1,0]) (hy₂ : hlBorderMapVec d₂ W₂ y₂ = ![0,1])
    (hx₃ : hlBorderMapVec d₃ W₃ x₃ = ![1,0]) (hy₃ : hlBorderMapVec d₃ W₃ y₃ = ![0,1]) :
    hlBorderMapTensor d₁ d₂ d₃ W₁ W₂ W₃ (hlBorderA x₁ x₂ x₃ y₁ y₂ y₃) = hlBorderW := by
  have h :
      hlBorderMapTensor d₁ d₂ d₃ W₁ W₂ W₃ (hlBorderA x₁ x₂ x₃ y₁ y₂ y₃) =
      hlBorderA (hlBorderMapVec d₁ W₁ x₁) (hlBorderMapVec d₂ W₂ x₂) (hlBorderMapVec d₃ W₃ x₃)
        (hlBorderMapVec d₁ W₁ y₁) (hlBorderMapVec d₂ W₂ y₂) (hlBorderMapVec d₃ W₃ y₃) := by
    funext i j k
    simp [hlBorderMapTensor,hlBorderMapVec,hlBorderA,Fin.sum_univ_two]
    ring
  rw [h,hx₁,hx₂,hx₃,hy₁,hy₂,hy₃]
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [hlBorderA,hlBorderW]
def hlBorderDet2 (M : Fin 2 → Fin 2 → ℝ) : ℝ :=
  M 0 0*M 1 1-M 0 1*M 1 0

lemma hlBorderDetSimple (s : ℝ) (v w : Fin 2 → ℝ) :
    hlBorderDet2 (fun i j => s*v i*w j)=0 := by
  unfold hlBorderDet2
  ring

lemma hlBorderWSecondCoordinate (u v w a b c : Fin 2 → ℝ)
    (h : ∀ i j k, hlBorderW i j k = u i*v j*w k+a i*b j*c k) : u 1=0 := by
  have hn : u 0≠0 := by
    intro hu
    have e : hlBorderW 0 = fun j k => a 0*b j*c k := by
      funext j k
      simp [h,hu]
    have hd := hlBorderDetSimple (a 0) b c
    rw [←e] at hd
    norm_num [hlBorderDet2,hlBorderW] at hd
  let t := u 1/u 0
  have ht : t*u 0=u 1 := div_mul_cancel₀ _ hn
  have e : (fun j k => hlBorderW 1 j k-t*hlBorderW 0 j k) =
      fun j k => (a 1-t*a 0)*b j*c k := by
    funext j k
    rw [h 1 j k,h 0 j k,←ht]
    ring
  have hd := hlBorderDetSimple (a 1-t*a 0) b c
  rw [←e] at hd
  norm_num [hlBorderDet2,hlBorderW] at hd
  have ht0 : t=0 := by
    have hh : t*t=0 := by nlinarith
    exact (mul_eq_zero.mp hh).elim id id
  simpa [ht0] using ht.symm

lemma hlBorderWNoTwo : ¬hlBorderTerms hlBorderW 2 := by
  rintro ⟨u,v,w,h⟩
  simp only [Fin.sum_univ_two] at h
  have u₀ := hlBorderWSecondCoordinate (u 0) (v 0) (w 0) (u 1) (v 1) (w 1) h
  have u₁ := hlBorderWSecondCoordinate (u 1) (v 1) (w 1) (u 0) (v 0) (w 0)
    (fun i j k => (h i j k).trans (add_comm _ _))
  have hz := h 1 0 0
  norm_num [u₀,u₁,hlBorderW] at hz

lemma hlBorderTermsPadTwo {n r : ℕ} {T : HlBorderTensor n} (hr : r≤2)
    (h : hlBorderTerms T r) : hlBorderTerms T 2 := by
  interval_cases r
  · obtain ⟨u,v,w,h⟩ := h
    refine ⟨0,0,0,fun i j k => ?_⟩
    simpa using h i j k
  · obtain ⟨u,v,w,h⟩ := h
    refine ⟨![u 0,0],![v 0,0],![w 0,0],fun i j k => ?_⟩
    simpa [Fin.sum_univ_two,Fin.sum_univ_one] using h i j k
  · exact h

lemma hlBorderARankThree {n : ℕ} (x₁ x₂ x₃ y₁ y₂ y₃ : Fin n → ℝ) :
    hlBorderRank (hlBorderA x₁ x₂ x₃ y₁ y₂ y₃)=3 ↔
    LinearIndependent ℝ ![x₁,y₁] ∧ LinearIndependent ℝ ![x₂,y₂] ∧
    LinearIndependent ℝ ![x₃,y₃] := by
  let T := hlBorderA x₁ x₂ x₃ y₁ y₂ y₃
  have ht := hlBorderTermsAThree x₁ x₂ x₃ y₁ y₂ y₃
  have h3 : hlBorderRank T≤3 := csInf_le' ht
  have hmin : hlBorderTerms T (hlBorderRank T) :=
    csInf_mem (s := {r : ℕ | hlBorderTerms T r}) ⟨3,ht⟩
  change hlBorderRank T=3 ↔ _
  constructor
  · intro h
    by_contra hc
    have h2 := hlBorderTermsDependent x₁ x₂ x₃ y₁ y₂ y₃ hc
    have hle : hlBorderRank T≤2 := csInf_le' h2
    omega
  · rintro ⟨h₁,h₂,h₃⟩
    have hnot : ¬hlBorderRank T≤2 := by
      intro h
      have ht2 := hlBorderTermsPadTwo h hmin
      obtain ⟨d₁,W₁,hx₁,hy₁⟩ := hlBorderPairIndependent x₁ y₁ h₁
      obtain ⟨d₂,W₂,hx₂,hy₂⟩ := hlBorderPairIndependent x₂ y₂ h₂
      obtain ⟨d₃,W₃,hx₃,hy₃⟩ := hlBorderPairIndependent x₃ y₃ h₃
      have hh := hlBorderMapTerms d₁ d₂ d₃ W₁ W₂ W₃ ht2
      change hlBorderTerms
        (hlBorderMapTensor d₁ d₂ d₃ W₁ W₂ W₃ (hlBorderA x₁ x₂ x₃ y₁ y₂ y₃)) 2 at hh
      rw [hlBorderMapA d₁ d₂ d₃ W₁ W₂ W₃ x₁ x₂ x₃ y₁ y₂ y₃ hx₁ hy₁ hx₂ hy₂ hx₃ hy₃] at hh
      exact hlBorderWNoTwo hh
    omega

lemma hlBorderSeqDiff {n : ℕ} (x₁ x₂ x₃ y₁ y₂ y₃ : Fin n → ℝ)
    (N : ℕ) (hN : 0<N) (i j k : Fin n) :
    hlBorderSeq x₁ x₂ x₃ y₁ y₂ y₃ N i j k =
      hlBorderA x₁ x₂ x₃ y₁ y₂ y₃ i j k + (N:ℝ)⁻¹*y₁ i*y₂ j*x₃ k := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  unfold hlBorderSeq hlBorderA
  field_simp
  ring

lemma hlBorderSeqLimitEntry {n : ℕ} (x₁ x₂ x₃ y₁ y₂ y₃ : Fin n → ℝ) (i j k : Fin n) :
    Tendsto (fun N : ℕ => hlBorderSeq x₁ x₂ x₃ y₁ y₂ y₃ N i j k) atTop
      (𝓝 (hlBorderA x₁ x₂ x₃ y₁ y₂ y₃ i j k)) := by
  have hInv : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hLim : Tendsto
      (fun N : ℕ => hlBorderA x₁ x₂ x₃ y₁ y₂ y₃ i j k + (N:ℝ)⁻¹*y₁ i*y₂ j*x₃ k) atTop
      (𝓝 (hlBorderA x₁ x₂ x₃ y₁ y₂ y₃ i j k + (0:ℝ)*y₁ i*y₂ j*x₃ k)) :=
    tendsto_const_nhds.add (((hInv.mul tendsto_const_nhds).mul tendsto_const_nhds).mul tendsto_const_nhds)
  have hg : Tendsto
      (fun N : ℕ => hlBorderA x₁ x₂ x₃ y₁ y₂ y₃ i j k + (N:ℝ)⁻¹*y₁ i*y₂ j*x₃ k)
      atTop (𝓝 (hlBorderA x₁ x₂ x₃ y₁ y₂ y₃ i j k)) := by
    simpa using hLim
  apply hg.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact (hlBorderSeqDiff x₁ x₂ x₃ y₁ y₂ y₃ N hN i j k).symm

def hlBorderSqError {n : ℕ} (T U : HlBorderTensor n) : ℝ :=
  ∑ i, ∑ j, ∑ k, (T i j k-U i j k)^2

lemma hlBorderSqErrorNonneg {n : ℕ} (T U : HlBorderTensor n) : 0≤hlBorderSqError T U := by
  unfold hlBorderSqError
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    Finset.sum_nonneg (fun k _ => sq_nonneg _)))

lemma hlBorderSqErrorZero {n : ℕ} (T U : HlBorderTensor n) (h : hlBorderSqError T U=0) : T=U := by
  funext i j k
  have hi : (∑ j, ∑ k, (T i j k-U i j k)^2) ≤ hlBorderSqError T U :=
    Finset.single_le_sum
      (f:=fun a => ∑ j, ∑ k, (T a j k-U a j k)^2)
      (fun a _ => Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => sq_nonneg _)))
      (Finset.mem_univ i)
  have hj : (∑ k, (T i j k-U i j k)^2) ≤ ∑ j, ∑ k, (T i j k-U i j k)^2 :=
    Finset.single_le_sum
      (f:=fun a => ∑ k, (T i a k-U i a k)^2)
      (fun a _ => Finset.sum_nonneg (fun k _ => sq_nonneg _))
      (Finset.mem_univ j)
  have hk : (T i j k-U i j k)^2 ≤ ∑ k, (T i j k-U i j k)^2 :=
    Finset.single_le_sum (f:=fun a => (T i j a-U i j a)^2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ k)
  have hSq : (T i j k-U i j k)^2=0 :=
    le_antisymm (h ▸ hk.trans (hj.trans hi)) (sq_nonneg _)
  have e : (T i j k-U i j k)*(T i j k-U i j k)=0 := by simpa [pow_two] using hSq
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).elim id id)

lemma hlBorderSeqErrorLimit {n : ℕ} (x₁ x₂ x₃ y₁ y₂ y₃ : Fin n → ℝ) :
    Tendsto
      (fun N : ℕ => hlBorderSqError (hlBorderA x₁ x₂ x₃ y₁ y₂ y₃) (hlBorderSeq x₁ x₂ x₃ y₁ y₂ y₃ N))
      atTop (𝓝 0) := by
  have hf :
      ∀ i j k : Fin n, Tendsto (fun N : ℕ =>
          (hlBorderA x₁ x₂ x₃ y₁ y₂ y₃ i j k-hlBorderSeq x₁ x₂ x₃ y₁ y₂ y₃ N i j k)^2)
        atTop (𝓝 (0:ℝ)) := by
    intro i j k
    simpa using ((tendsto_const_nhds (x:=hlBorderA x₁ x₂ x₃ y₁ y₂ y₃ i j k)).sub
      (hlBorderSeqLimitEntry x₁ x₂ x₃ y₁ y₂ y₃ i j k)).pow 2
  simpa [hlBorderSqError] using
    tendsto_finsetSum Finset.univ (fun i _ =>
      tendsto_finsetSum Finset.univ (fun j _ => tendsto_finsetSum Finset.univ (fun k _ => hf i j k)))

def hlBorderPrintedExample : Prop :=
  ∀ n : ℕ, ∀ x₁ x₂ x₃ y₁ y₂ y₃ : Fin n → ℝ,
    let A := hlBorderA x₁ x₂ x₃ y₁ y₂ y₃
    let seq := hlBorderSeq x₁ x₂ x₃ y₁ y₂ y₃
    (hlBorderRank A=3 ↔ LinearIndependent ℝ ![x₁,y₁] ∧ LinearIndependent ℝ ![x₂,y₂] ∧
      LinearIndependent ℝ ![x₃,y₃]) ∧
    (∀ N : ℕ, 0<N → hlBorderRank (seq N)≤2) ∧
    Tendsto seq atTop (𝓝 A) ∧
    (hlBorderRank A=3 → ¬∃ B : HlBorderTensor n, hlBorderRank B≤2 ∧
      ∀ C : HlBorderTensor n, hlBorderRank C≤2 →
        Real.sqrt (hlBorderSqError A B) ≤ Real.sqrt (hlBorderSqError A C))

theorem hlProveBorderPrintedExample : hlBorderPrintedExample := by
  intro n x₁ x₂ x₃ y₁ y₂ y₃
  dsimp only
  have hrank : ∀ N : ℕ, hlBorderRank (hlBorderSeq x₁ x₂ x₃ y₁ y₂ y₃ N)≤2 :=
    fun N => csInf_le' (hlBorderTermsSeqTwo x₁ x₂ x₃ y₁ y₂ y₃ N)
  refine ⟨hlBorderARankThree x₁ x₂ x₃ y₁ y₂ y₃,fun N _ => hrank N,?_,?_⟩
  · exact tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr
      (fun j => tendsto_pi_nhds.mpr (fun k => hlBorderSeqLimitEntry x₁ x₂ x₃ y₁ y₂ y₃ i j k)))
  · rintro hA ⟨B,hB,hbest⟩
    let A := hlBorderA x₁ x₂ x₃ y₁ y₂ y₃
    have hb : ∀ N : ℕ, hlBorderSqError A B ≤
        hlBorderSqError A (hlBorderSeq x₁ x₂ x₃ y₁ y₂ y₃ N) := by
      intro N
      have h := hbest _ (hrank N)
      rw [← Real.sq_sqrt (hlBorderSqErrorNonneg A B),
          ← Real.sq_sqrt (hlBorderSqErrorNonneg A (hlBorderSeq x₁ x₂ x₃ y₁ y₂ y₃ N))]
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mpr h
    have hzero : hlBorderSqError A B=0 :=
      le_antisymm (ge_of_tendsto (hlBorderSeqErrorLimit x₁ x₂ x₃ y₁ y₂ y₃)
        (Eventually.of_forall hb)) (hlBorderSqErrorNonneg A B)
    have hEq : A=B := hlBorderSqErrorZero A B hzero
    change hlBorderRank A=3 at hA
    rw [hEq] at hA
    omega

open scoped BigOperators

noncomputable def hlPrintedSymmetricEigenInput (l : ℕ) : ℝ :=
  2*Real.sqrt ((2/3)*(1-1/(l:ℝ)))

theorem hlPrintedSymmetricEigenInputOne : hlPrintedSymmetricEigenInput 1=(0:ℚ) := by
  norm_num [hlPrintedSymmetricEigenInput]

theorem hlPrintedSymmetricEigenInputThree : hlPrintedSymmetricEigenInput 3=(4/3:ℚ) := by
  have h : Real.sqrt (4/9)=(2/3:ℝ) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ)≤2/3)).mp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤4/9)]
    norm_num
  unfold hlPrintedSymmetricEigenInput
  norm_num only [Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat]
  rw [h]
  norm_num

theorem hlPrintedSymmetricEigenInputQuadratic (l : ℕ) (hl : 0<l) :
    ∃ d : ℚ, 0≤d ∧ hlPrintedSymmetricEigenInput l=2*Real.sqrt (d:ℝ) := by
  refine ⟨(2/3)*(1-1/(l:ℚ)),?_,?_⟩
  · apply mul_nonneg (by norm_num)
    have h1 : (1:ℚ)≤l := by exact_mod_cast hl
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (by positivity)).mpr (by simpa using h1)
  · simp [hlPrintedSymmetricEigenInput,Rat.cast_mul,Rat.cast_sub,Rat.cast_div]

def hlPrintedOverlapObjective (u : Fin 3 → ℝ) (w : Fin 5 → ℝ) : ℝ :=
  (∑ i, (u i)^2)*w 0 +
    (u 0*u 1)*w 1 + (u 1*u 2)*w 2 +
    (u 0*u 1)*w 2 + (u 1*u 2)*w 3

theorem hlPrintedUnboundIndexOverlap :
    ∃ (u : Fin 3 → ℝ) (w : Fin 5 → ℝ),
      (∑ i, (u i)^2)=1 ∧ (∑ k, (w k)^2)=1 ∧
      Real.sqrt (3/2) < hlPrintedOverlapObjective u w := by
  let u : Fin 3 → ℝ := ![4/9,7/9,4/9]
  let c := (28/81:ℝ)
  let d := Real.sqrt (1+6*c^2)
  have hd₀ : 0≤d := Real.sqrt_nonneg _
  have hd : 0<d := Real.sqrt_pos_of_pos (by positivity)
  have hs : d^2=1+6*c^2 := Real.sq_sqrt (by positivity)
  let w : Fin 5 → ℝ := ![1/d,c/d,(2*c)/d,c/d,0]
  have hu : (∑ i, (u i)^2)=1 := by norm_num [u,Fin.sum_univ_succ]
  have hw : (∑ k, (w k)^2)=1 := by
    simp [w,Fin.sum_univ_succ]
    field_simp
    nlinarith
  have he : hlPrintedOverlapObjective u w=d := by
    unfold hlPrintedOverlapObjective
    rw [hu]
    simp [u,w,c] at *
    field_simp
    nlinarith
  refine ⟨u,w,hu,hw,?_⟩
  rw [he]
  have hs' : (Real.sqrt (3/2))^2=3/2 := Real.sq_sqrt (by norm_num)
  apply (sq_lt_sq₀ (Real.sqrt_nonneg _) hd₀).mp
  rw [hs',hs]
  norm_num [c]

def hlPrintedFreeFirstBound (alpha : Fin 2 → ℝ) (k : Fin 2) : Prop :=
  ∃ y z : Fin 2 → ℝ,
    ∀ _i : Fin 2, (∑ j, ∑ l, (0:ℝ)*y j*z l)≤alpha k

theorem hlPrintedFreeFirstBoundDependsOnK :
    ∃ alpha : Fin 2 → ℝ, ¬hlPrintedFreeFirstBound alpha 0 ∧ hlPrintedFreeFirstBound alpha 1 := by
  refine ⟨![-1,1],?_,?_⟩
  · rintro ⟨y,z,h⟩
    have he := h 0
    norm_num at he
  · exact ⟨0,0,fun _ => by norm_num⟩

theorem hlNoOrderFieldComplex [LinearOrder ℂ] [IsStrictOrderedRing ℂ] : False := by
  have hi := sq_nonneg Complex.I
  rw [Complex.I_sq] at hi
  exact (neg_lt_zero.mpr zero_lt_one).not_ge hi

noncomputable def hlCompleteFourOverlapScore (w : Fin 13 → ℝ) : ℝ :=
  w 0 + (1/4)*(w 1+w 2+w 3+w 4+w 5+w 6) +(1/4)*(w 5+w 6+w 7+w 8+w 9+w 10)

theorem hlPrintedOverlapPersistsWithVertexDim :
    ∃ w : Fin 13 → ℝ, (∑ i, (w i)^2)=1 ∧
      Real.sqrt (7/4)<hlCompleteFourOverlapScore w := by
  let c : ℝ := Real.sqrt 2
  have hc : 0<c := Real.sqrt_pos_of_pos (by norm_num)
  have hs : c^2=2 := Real.sq_sqrt (by norm_num)
  let w : Fin 13 → ℝ :=
    ![1/c,1/(4*c),1/(4*c),1/(4*c),1/(4*c),1/(2*c),1/(2*c),
      1/(4*c),1/(4*c),1/(4*c),1/(4*c),0,0]
  refine ⟨w,?_,?_⟩
  · simp [w,Fin.sum_univ_succ]
    field_simp
    nlinarith
  · have he : hlCompleteFourOverlapScore w=c := by
      simp [hlCompleteFourOverlapScore,w]
      field_simp
      nlinarith
    rw [he]
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) hc.le).mp
    rw [Real.sq_sqrt (by norm_num),hs]
    norm_num

abbrev HlOrderTensor (n order : ℕ) := (Fin order → Fin n) → ℝ

def hlOrderSymmetry {n order : ℕ} (A : HlOrderTensor n order) : Prop :=
  ∀ idx : Fin order → Fin n, ∀ e : Equiv.Perm (Fin order), A (idx ∘ e)=A idx

def hlOrderTensorForm {n order : ℕ} (A : HlOrderTensor n order)
    (vectors : Fin order → Fin n → ℝ) : ℝ :=
  ∑ idx, A idx*(∏ i, vectors i (idx i))

noncomputable def hlOrderSpectralQuotient {n order : ℕ} (A : HlOrderTensor n order)
    (vectors : Fin order → Fin n → ℝ) : ℝ :=
  |hlOrderTensorForm A vectors|/(∏ i, Real.sqrt (hlHLZSq (vectors i)))

noncomputable def hlOrderSpectralNorm {n order : ℕ} (A : HlOrderTensor n order) : ℝ :=
  sSup {r | ∃ vectors : Fin order → Fin n → ℝ, (∀ i, vectors i≠0) ∧
    r=hlOrderSpectralQuotient A vectors}

noncomputable def hlOrderDiagonalNorm {n order : ℕ} (A : HlOrderTensor n order) : ℝ :=
  sSup {r | ∃ u : Fin n → ℝ, u≠0 ∧
    r=|hlOrderTensorForm A (fun _ => u)|/(Real.sqrt (hlHLZSq u))^order}

def hlPrintedBanachNorms : Prop :=
  ∀ n order : ℕ, (order=3 ∨ order=4) → ∀ A : HlOrderTensor n order,
    hlOrderSymmetry A → hlOrderSpectralNorm A=hlOrderDiagonalNorm A

noncomputable def hlOrderRankOneError {n order : ℕ} (A : HlOrderTensor n order) (σ : ℝ)
    (vectors : Fin order → Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ idx, (A idx-σ*(∏ k, vectors k (idx k)))^2)

def hlBanachMixedErrors {n : ℕ} (A : HlOrderTensor n 3) : Set ℝ :=
  {r | ∃ σ : ℝ, 0≤σ ∧ ∃ vectors : Fin 3 → Fin n → ℝ,
    (∀ i, vectors i∈hlHLZUnit n) ∧ r=hlOrderRankOneError A σ vectors}

def hlBanachSymmErrors {n : ℕ} (A : HlOrderTensor n 3) : Set ℝ :=
  {r | ∃ lambda : ℝ, 0≤lambda ∧ ∃ u∈hlHLZUnit n, r=hlOrderRankOneError A lambda (fun _ => u)}

def hlPrintedBanachApproximation : Prop :=
  ∀ n : ℕ, 0<n → ∀ A : HlOrderTensor n 3, hlOrderSymmetry A →
    ∃ r σ : ℝ, IsLeast (hlBanachMixedErrors A) r ∧ IsLeast (hlBanachSymmErrors A) r ∧
      0≤σ ∧ ∃ (x : Fin 3 → Fin n → ℝ) (u : Fin n → ℝ),
        (∀ i, x i∈hlHLZUnit n) ∧ u∈hlHLZUnit n ∧
        r=hlOrderRankOneError A σ x ∧ r=hlOrderRankOneError A σ (fun _ => u)

def hlSymmetricCubic {n : ℕ} {F : Type} (A : Fin n → Fin n → Fin n → F) : Prop :=
  (∀ i j k, A i j k=A j i k) ∧ (∀ i j k, A i j k=A i k j)

def hlPrintedEigenvectorPower {F : Type} [Field F] {n : ℕ} (p : ℕ)
    (A : Fin n → Fin n → Fin n → F) (lambda : F) (x : Fin n → F) : Prop :=
  x≠0 ∧ ∀ k, (∑ i, ∑ j, A i j k*x i*x j)=lambda*(x k)^p

def hlSymmetricEigenDecision (p : ℕ) : Set HlBits :=
  {s | ∃ n : ℕ, ∃ A : Fin n → Fin n → Fin n → ℚ, ∃ a b d : ℚ, ∃ x : Fin n → ℝ,
    hlSymmetricCubic A ∧ (0≤d ∨ b=0) ∧
      s=hlBitPrefix (hlRationalTensorBits A)++hlEncodeRat a++hlEncodeRat b++hlEncodeRat d ∧
      hlPrintedEigenvectorPower p (fun i j k => (A i j k:ℝ)) ((a:ℝ)+(b:ℝ)*Real.sqrt (d:ℝ)) x}

def hlPrintedSymmetricEigenHardness : Prop := hlCookHard (hlSymmetricEigenDecision 1)

noncomputable def hlNormalizedLargestSymmetricEigenvalue {n : ℕ} (A : Fin n → Fin n → Fin n → ℚ) : ℝ :=
  sSup {r | ∃ x : Fin n → ℝ, x∈hlHLZUnit n ∧ hlEigenvector (fun i j k => (A i j k:ℝ)) r x}

def hlNormalizedLargestSymmetricEigenFPTAS : Prop :=
  ∃ f : HlBits × ℚ → ℚ,
    Nonempty (Turing.TM2ComputableInPolyTime hlEncodePaddedPrecision hlEncodeRat f) ∧
    ∀ n : ℕ, 0<n → ∀ A : Fin n → Fin n → Fin n → ℚ, hlSymmetricCubic A →
      ∀ errorBound : ℚ, 0<errorBound → errorBound<1 →
        let B := hlRationalTensorBits A
        let r := hlNormalizedLargestSymmetricEigenvalue A
        (1-(errorBound:ℝ))*r≤(f (B,errorBound):ℝ) ∧ (f (B,errorBound):ℝ)≤r

def hlNormalizedSymmetricEigenNoFPTAS : Prop := ¬hlPEqualsNP → ¬hlNormalizedLargestSymmetricEigenFPTAS

def hlMatrixSymm {n : ℕ} (A : Fin n → Fin n → ℚ) : Prop :=
  ∀ i j, A i j=A j i

def hlMatrixCopositive {n : ℕ} (A : Fin n → Fin n → ℝ) : Prop :=
  ∀ y : Fin n → ℝ, (∀ i, 0≤y i) → 0≤hlHLZBilin A y y

def hlCopositiveDecision : Set HlBits :=
  {s | ∃ n : ℕ, ∃ A : Fin n → Fin n → ℚ, s=hlRationalMatrixBits A ∧ hlMatrixSymm A ∧
    hlMatrixCopositive (fun i j => (A i j:ℝ))}

def hlMatrixCompletelyPositiveDecision : Set HlBits :=
  {s | ∃ n : ℕ, ∃ A : Fin n → Fin n → ℚ, s=hlRationalMatrixBits A ∧ hlMatrixSymm A ∧
    hlMatrixCompletelyPositive (fun i j => (A i j:ℝ))}

def hlPrintedPositiveMatrixHardness : Prop :=
  hlCookHard hlCopositiveDecision ∧ hlCookHard hlMatrixCompletelyPositiveDecision

def hlQuarticNonnegative {n : ℕ} (A : Fin n → Fin n → Fin n → Fin n → ℝ) : Prop :=
  ∀ x : Fin n → ℝ, 0≤∑ i, ∑ j, ∑ k, ∑ l, A i j k l*x i*x j*x k*x l

def hlNonnegativeQuarticDecision : Set HlBits :=
  {s | ∃ n : ℕ, ∃ A : Fin n → Fin n → Fin n → Fin n → ℚ, s=hlRationalFourTensorBits A ∧
    hlQuarticSymmetric (fun i j k l => (A i j k l:ℝ)) ∧
      hlQuarticNonnegative (fun i j k l => (A i j k l:ℝ))}

def hlGrammianQuarticDecision : Set HlBits :=
  {s | ∃ n : ℕ, ∃ A : Fin n → Fin n → Fin n → Fin n → ℚ, s=hlRationalFourTensorBits A ∧
    hlQuarticSymmetric (fun i j k l => (A i j k l:ℝ)) ∧
      hlQuarticGrammian (fun i j k l => (A i j k l:ℝ))}

def hlPrintedQuarticHardness : Prop :=
  hlCookHard hlNonnegativeQuarticDecision ∧ hlCookHard hlGrammianQuarticDecision

def hlQuarticEigenvalue {n : ℕ} (A : Fin n → Fin n → Fin n → Fin n → ℝ) (p : ℕ)
    (r : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x≠0 ∧
    ∀ l, (∑ i, ∑ j, ∑ k, A i j k l*x i*x j*x k)=r*(x l)^(p-1)

def hlPrintedQiEquivalence : Prop :=
  ∀ n : ℕ, ∀ A : Fin n → Fin n → Fin n → Fin n → ℝ, hlQuarticSymmetric A →
    (hlQuarticNonnegative A ↔ (∀ r, hlQuarticEigenvalue A 2 r → 0≤r)) ∧
    (hlQuarticNonnegative A ↔ (∀ r, hlQuarticEigenvalue A 4 r → 0≤r))

def hlQuarticNegativeEigenDecision : Set HlBits :=
  {s | ∃ n : ℕ, ∃ A : Fin n → Fin n → Fin n → Fin n → ℚ, s=hlRationalFourTensorBits A ∧
    hlQuarticSymmetric (fun i j k l => (A i j k l:ℝ)) ∧
      ∃ r : ℝ, r<0 ∧ hlQuarticEigenvalue (fun i j k l => (A i j k l:ℝ)) 2 r}

def hlPrintedQuarticSignatureHardness : Prop := hlCookHard hlQuarticNegativeEigenDecision

def hlMatrixWordProduct {n : ℕ} {F : Type} [Field F]
    (X Y : Matrix (Fin n) (Fin n) F) (word : List Bool) : Matrix (Fin n) (Fin n) F :=
  (word.map fun bit => if bit then Y else X).prod

def hlMortalityDecision (n : ℕ) : Set HlBits :=
  {s | ∃ X Y : Matrix (Fin n) (Fin n) ℚ,
    s=hlEncodePair (hlRationalMatrixBits X,hlRationalMatrixBits Y) ∧
    ∃ word : List Bool, hlMatrixWordProduct X Y word=0}

def hlPrintedMatrixMortalityUndecidable : Prop :=
  ∀ n : ℕ, 20<n → ¬hlDecidableLanguage (hlMortalityDecision n)

def hlSymRankDecomposable {F : Type} [Field F] {n : ℕ}
    (A : Fin n → Fin n → Fin n → F) (r : ℕ) : Prop :=
  ∃ (weights : Fin r → F) (v : Fin r → Fin n → F), ∀ i j k,
    A i j k=∑ p, weights p*v p i*v p j*v p k

def hlSymRankDecision (F : Type) [Field F] : Set HlBits :=
  {s | ∃ n r : ℕ, ∃ A : Fin n → Fin n → Fin n → ℚ,
    s=hlEncodePair (hlRationalTensorBits A,hlEncodeNatural r) ∧ hlSymmetricCubic A ∧
    ∃ k : ℕ, k≤r ∧ hlSymRankDecomposable (fun i j l => (A i j l:F)) k}

def hlPrintedSymRankHardness : Prop :=
  ∀ (F : Type) [Field F] [CharZero F], hlCookHard (hlSymRankDecision F)

def hlPrintedRationalRankUndecidability : Prop :=
  ¬hlDecidableLanguage (hlRankDecision ℚ) ∧ ¬hlDecidableLanguage (hlSymRankDecision ℚ)

open Filter Topology

def hlQiForm {n : ℕ} (A : Fin n → Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, A i j k l*x i*x j*x k*x l

def hlQiContraction {n : ℕ} (A : Fin n → Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (l : Fin n) : ℝ :=
  ∑ i, ∑ j, ∑ k, A i j k l*x i*x j*x k

def hlQiDirection {n : ℕ} (x : Fin n → ℝ) (a : Fin n) (t : ℝ) (i : Fin n) : ℝ :=
  x i+t*(Pi.single a 1 : Fin n → ℝ) i

lemma hlQiDirectionDerivative {n : ℕ} (x : Fin n → ℝ) (a i : Fin n) :
    HasDerivAt (fun t => hlQiDirection x a t i) ((Pi.single a 1 : Fin n → ℝ) i) 0 := by
  simpa [hlQiDirection] using (((hasDerivAt_id (0:ℝ)).mul_const ((Pi.single a 1 : Fin n → ℝ) i)).const_add (x i))

lemma hlQiCyclic {n : ℕ} {A : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hA : hlQuarticSymmetric A) (i j k l : Fin n) :
    A i j k l=A j k l i :=
  (hA.1 i j k l).trans ((hA.2.1 j i k l).trans (hA.2.2 j k i l))

lemma hlQiFormDerivative {n : ℕ} (A : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hA : hlQuarticSymmetric A) (x : Fin n → ℝ) (a : Fin n) :
    HasDerivAt (fun t : ℝ => hlQiForm A (hlQiDirection x a t)) (4*hlQiContraction A x a) 0 := by
  let δ : Fin n → ℝ := Pi.single a 1
  let D1 := ∑ i, ∑ j, ∑ k, ∑ l, A i j k l*δ i*x j*x k*x l
  let D2 := ∑ i, ∑ j, ∑ k, ∑ l, A i j k l*x i*δ j*x k*x l
  let D3 := ∑ i, ∑ j, ∑ k, ∑ l, A i j k l*x i*x j*δ k*x l
  let D4 := ∑ i, ∑ j, ∑ k, ∑ l, A i j k l*x i*x j*x k*δ l
  have h1 : D1=hlQiContraction A x a := by
    unfold D1 hlQiContraction
    simp only [δ,Pi.single_apply,mul_ite,ite_mul,mul_zero,zero_mul,mul_one,
      Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simp only [hlQiCyclic hA a]
  have h2 : D2=hlQiContraction A x a := by
    unfold D2 hlQiContraction
    simp only [δ,Pi.single_apply,mul_ite,ite_mul,mul_zero,zero_mul,mul_one,
      Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    congr 1
    funext i
    congr 1
    funext j
    congr 1
    funext k
    rw [hA.2.1 i a j k,hA.2.2 i j a k]
  have h3 : D3=hlQiContraction A x a := by
    unfold D3 hlQiContraction
    simp only [δ,Pi.single_apply,mul_ite,ite_mul,mul_zero,zero_mul,mul_one,
      Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    congr 1
    funext i
    congr 1
    funext j
    congr 1
    funext k
    rw [hA.2.2 i j a k]
  have h4 : D4=hlQiContraction A x a := by
    simp [D4,hlQiContraction,δ,Pi.single_apply,mul_ite,Finset.sum_ite_eq']
  have hDer :
      HasDerivAt (fun t : ℝ => hlQiForm A (hlQiDirection x a t)) (D1+D2+D3+D4) 0 := by
    have each (i j k l : Fin n) :
        HasDerivAt (fun t : ℝ => A i j k l*hlQiDirection x a t i*hlQiDirection x a t j*
            hlQiDirection x a t k*hlQiDirection x a t l)
          (A i j k l*δ i*x j*x k*x l + A i j k l*x i*δ j*x k*x l +
            A i j k l*x i*x j*δ k*x l + A i j k l*x i*x j*x k*δ l) 0 := by
      apply ((((hlQiDirectionDerivative x a i).const_mul (A i j k l)).mul
        (hlQiDirectionDerivative x a j)).mul (hlQiDirectionDerivative x a k)).mul
        (hlQiDirectionDerivative x a l) |>.congr_deriv
      simp only [Pi.mul_apply,hlQiDirection,zero_mul,add_zero,δ]
      ring
    have hsum := HasDerivAt.fun_sum (u:=Finset.univ)
      (fun i _ => HasDerivAt.fun_sum (u:=Finset.univ)
        (fun j _ => HasDerivAt.fun_sum (u:=Finset.univ)
          (fun k _ => HasDerivAt.fun_sum (u:=Finset.univ) (fun l _ => each i j k l))))
    simpa only [hlQiForm,D1,D2,D3,D4,Finset.sum_add_distrib] using hsum
  convert hDer using 1
  rw [h1,h2,h3,h4]
  ring

def hlQiNormPower {n : ℕ} (p : ℕ) (x : Fin n → ℝ) : ℝ := ∑ i, (x i)^p

lemma hlQiPowerDerivative {n : ℕ} (p : ℕ) (x : Fin n → ℝ) (a : Fin n) :
    HasDerivAt (fun t : ℝ => hlQiNormPower p (hlQiDirection x a t))
      (p*(x a)^(p-1)) 0 := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (hlQiDirectionDerivative x a i).pow p)
  simp only [Pi.pow_apply] at h
  simpa only [hlQiNormPower,hlQiDirection,zero_mul,add_zero,Pi.single_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h

lemma hlQiPowerTermNonneg (p : ℕ) (hp : p=2 ∨ p=4) (a : ℝ) : 0≤a^p := by
  rcases hp with rfl|rfl <;> positivity

lemma hlQiPowerPositive {n : ℕ} (p : ℕ) (hp : p=2 ∨ p=4)
    (x : Fin n → ℝ) (hx : x≠0) : 0<hlQiNormPower p x := by
  have h : ∃ i, x i≠0 := by
    by_contra! h0
    exact hx (funext h0)
  obtain ⟨i,hi⟩ := h
  have hpos : 0<(x i)^p := by
    rcases hp with rfl|rfl <;> positivity
  exact hpos.trans_le (Finset.single_le_sum (f:=fun j => (x j)^p)
    (fun j _ => hlQiPowerTermNonneg p hp (x j)) (Finset.mem_univ i))

lemma hlQiFormScale {n : ℕ} (A : Fin n → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (a : ℝ) : hlQiForm A (fun i => a*x i)=a^4*hlQiForm A x := by
  unfold hlQiForm
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma hlQiNormScale {n : ℕ} (p : ℕ) (x : Fin n → ℝ) (a : ℝ) :
    hlQiNormPower p (fun i => a*x i)=a^p*hlQiNormPower p x := by
  simp [hlQiNormPower,mul_pow,Finset.mul_sum]

lemma hlQiNormalize {n : ℕ} (p : ℕ) (hp : p=2 ∨ p=4) (x : Fin n → ℝ) (hx : x≠0) :
    ∃ a : ℝ, 0<a ∧ a^p=hlQiNormPower p x ∧
      hlQiNormPower p (fun i => a⁻¹*x i)=1 ∧
      a^4=(hlQiNormPower p x)^(4/p) := by
  have hh := hlQiPowerPositive p hp x hx
  have hq : p*(4/p)=4 := by rcases hp with rfl|rfl <;> decide
  have hS : ∃ a : ℝ, 0<a ∧ a^p=hlQiNormPower p x := by
    rcases hp with rfl|rfl
    · exact ⟨_,Real.sqrt_pos_of_pos hh,Real.sq_sqrt hh.le⟩
    · let a := Real.sqrt (Real.sqrt (hlQiNormPower 4 x))
      have ha : 0<a := Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos hh)
      have h2 : a^2=Real.sqrt (hlQiNormPower 4 x) := Real.sq_sqrt (Real.sqrt_nonneg _)
      refine ⟨a,ha,?_⟩
      calc
        a^4 = (a^2)^2 := by ring
        _ = _ := by rw [h2,Real.sq_sqrt hh.le]
  obtain ⟨a,ha,haP⟩ := hS
  refine ⟨a,ha,haP,?_,?_⟩
  · rw [hlQiNormScale,inv_pow,haP,inv_mul_cancel₀ hh.ne']
  · rw [←haP,←pow_mul,hq]

lemma hlQiSphereCompact {n : ℕ} (p : ℕ) (hp : p=2 ∨ p=4) :
    IsCompact {x : Fin n → ℝ | hlQiNormPower p x=1} := by
  have hClosed : IsClosed {x : Fin n → ℝ | hlQiNormPower p x=1} :=
    isClosed_eq (by unfold hlQiNormPower; fun_prop) continuous_const
  have hc : IsCompact (Set.Icc (fun _ : Fin n => (-1:ℝ)) (fun _ => 1)) := isCompact_Icc
  apply IsCompact.of_isClosed_subset hc hClosed
  intro x hx
  constructor <;> intro i
  all_goals
    have hle : (x i)^p≤hlQiNormPower p x := Finset.single_le_sum
      (f:=fun j => (x j)^p) (fun j _ => hlQiPowerTermNonneg p hp (x j)) (Finset.mem_univ i)
    change hlQiNormPower p x=1 at hx
    rw [hx] at hle
    have hsq : (x i)^2≤1 := by
      rcases hp with rfl|rfl
      · exact hle
      · by_contra! h
        have hh := mul_lt_mul_of_pos_right h (show 0<(x i)^2 by linarith)
        nlinarith
    have habs : |x i|≤1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
      (by simpa [sq_abs] using hsq)
    first | exact (abs_le.mp habs).1 | exact (abs_le.mp habs).2

lemma hlQiNormNonzero {n : ℕ} (p : ℕ) (hp : p=2 ∨ p=4) (x : Fin n → ℝ)
    (h : hlQiNormPower p x=1) : x≠0 := by
  intro he
  rw [he] at h
  rcases hp with rfl|rfl <;> norm_num [hlQiNormPower] at h

lemma hlQiEigenNonnegative {n : ℕ} (p : ℕ) (hp : p=2 ∨ p=4)
    (A : Fin n → Fin n → Fin n → Fin n → ℝ) (hA : hlQuarticNonnegative A) :
    ∀ r, hlQuarticEigenvalue A p r → 0≤r := by
  rintro r ⟨x,hx,h⟩
  have hp' : p-1+1=p := by rcases hp with rfl|rfl <;> decide
  have he : hlQiForm A x=r*hlQiNormPower p x := by
    unfold hlQiForm hlQiNormPower
    have hComm :
        (∑ i, ∑ j, ∑ k, (∑ l, A i j k l*x i*x j*x k*x l)) =
        ∑ l, ∑ i, ∑ j, ∑ k, A i j k l*x i*x j*x k*x l := by
      let f (i j k l : Fin n) := A i j k l*x i*x j*x k*x l
      change (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ l, ∑ i, ∑ j, ∑ k, f i j k l
      calc
        _ = ∑ i, ∑ j, ∑ l, ∑ k, f i j k l := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_comm]
        _ = ∑ i, ∑ l, ∑ j, ∑ k, f i j k l := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = _ := Finset.sum_comm
    rw [hComm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [←Finset.sum_mul,h l]
    rw [mul_assoc,←pow_succ,hp']
  exact nonneg_of_mul_nonneg_left (he ▸ hA x) (hlQiPowerPositive p hp x hx)

lemma hlQiNonnegativeOfEigens {n : ℕ} (p : ℕ) (hp : p=2 ∨ p=4)
    (A : Fin n → Fin n → Fin n → Fin n → ℝ) (hA : hlQuarticSymmetric A)
    (hR : ∀ r, hlQuarticEigenvalue A p r → 0≤r) : hlQuarticNonnegative A := by
  intro u
  change 0≤hlQiForm A u
  by_contra! hNeg
  have hu : u≠0 := by
    intro e
    rw [e] at hNeg
    simp [hlQiForm] at hNeg
  obtain ⟨a,ha,haP,haS,ha4⟩ := hlQiNormalize p hp u hu
  let q := 4/p
  have hPQ : p*q=4 := by
    rcases hp with rfl|rfl <;> decide
  have hPQR : (p:ℝ)*(q:ℝ)=4 := by exact_mod_cast hPQ
  have hNE : {x : Fin n → ℝ | hlQiNormPower p x=1}.Nonempty := ⟨_,haS⟩
  have hc : Continuous (hlQiForm A) := by unfold hlQiForm; fun_prop
  have hComp := (hlQiSphereCompact p hp).image hc
  obtain ⟨m,hm⟩ := hComp.exists_isLeast (hNE.image (hlQiForm A))
  obtain ⟨x,hx,rfl⟩ := hm.1
  change hlQiNormPower p x=1 at hx
  have hmin (y : Fin n → ℝ) (hy : hlQiNormPower p y=1) :
      hlQiForm A x≤hlQiForm A y := hm.2 ⟨y,hy,rfl⟩
  have hxN : hlQiForm A x<0 := by
    apply (hmin _ haS).trans_lt
    rw [hlQiFormScale]
    exact mul_neg_of_pos_of_neg (by positivity) hNeg
  suffices hEig : hlQuarticEigenvalue A p (hlQiForm A x) by exact hxN.not_ge (hR _ hEig)
  refine ⟨x,hlQiNormNonzero p hp x hx,fun i => ?_⟩
  let f : ℝ → ℝ := fun t => hlQiForm A (hlQiDirection x i t) / (hlQiNormPower p (hlQiDirection x i t))^q
  have h0 : hlQiDirection x i 0=x := by funext j; simp [hlQiDirection]
  have hV : f 0=hlQiForm A x := by simp [f,h0,hx]
  have hIsMin : IsLocalMin f 0 := by
    apply Filter.Eventually.of_forall
    intro t
    rw [hV]
    by_cases he : hlQiDirection x i t=0
    · have hzero : f t=0 := by simp [f,he,hlQiForm]
      rw [hzero]
      exact hxN.le
    · obtain ⟨b,hb,hbP,hbS,hb4⟩ := hlQiNormalize p hp (hlQiDirection x i t) he
      have h := hmin _ hbS
      rw [hlQiFormScale,inv_pow,hb4] at h
      simpa [f,div_eq_mul_inv,mul_comm] using h
  have hD1 := hlQiFormDerivative A hA x i
  have hD2 := (hlQiPowerDerivative p x i).pow q
  have hAt := hD1.div hD2 (by simp [h0,hx])
  have hEq := hIsMin.hasDerivAt_eq_zero hAt
  simp only [Pi.pow_apply,h0,hx,one_pow,mul_one,div_one] at hEq
  have hCoef : (q:ℝ)*((p:ℝ)*x i^(p-1))=4*x i^(p-1) := by
    rw [←mul_assoc,mul_comm (q:ℝ) (p:ℝ),hPQR]
  rw [hCoef] at hEq
  change hlQiContraction A x i=_
  linarith

theorem hlProvePrintedQiEquivalence : hlPrintedQiEquivalence := by
  intro n A hA
  exact ⟨⟨hlQiEigenNonnegative 2 (Or.inl rfl) A,hlQiNonnegativeOfEigens 2 (Or.inl rfl) A hA⟩,
         ⟨hlQiEigenNonnegative 4 (Or.inr rfl) A,hlQiNonnegativeOfEigens 4 (Or.inr rfl) A hA⟩⟩
def hlTwoSlots {n order : ℕ} (X : Fin order → Fin n → ℝ) (a b : Fin order)
    (u v : Fin n → ℝ) : Fin order → Fin n → ℝ :=
  Function.update (Function.update X a u) b v

lemma hlBanachUpdateProduct {n order : ℕ} (X : Fin order → Fin n → ℝ)
    (a : Fin order) (u : Fin n → ℝ) (idx : Fin order → Fin n) :
    (∏ i, Function.update X a u i (idx i)) =
      u (idx a)*(∏ i ∈ Finset.univ.erase a, X i (idx i)) := by
  rw [←Finset.mul_prod_erase Finset.univ (fun i => Function.update X a u i (idx i)) (Finset.mem_univ a),
    Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

lemma hlBanachFormUpdateAdd {n order : ℕ} (T : HlOrderTensor n order)
    (X : Fin order → Fin n → ℝ) (a : Fin order) (u v : Fin n → ℝ) :
    hlOrderTensorForm T (Function.update X a (u+v)) =
      hlOrderTensorForm T (Function.update X a u)+hlOrderTensorForm T (Function.update X a v) := by
  unfold hlOrderTensorForm
  simp only [hlBanachUpdateProduct,←Finset.sum_add_distrib,Pi.add_apply]
  apply Finset.sum_congr rfl
  intro idx _
  ring

lemma hlBanachFormUpdateSub {n order : ℕ} (T : HlOrderTensor n order)
    (X : Fin order → Fin n → ℝ) (a : Fin order) (u v : Fin n → ℝ) :
    hlOrderTensorForm T (Function.update X a (u-v)) =
      hlOrderTensorForm T (Function.update X a u)-hlOrderTensorForm T (Function.update X a v) := by
  unfold hlOrderTensorForm
  simp only [hlBanachUpdateProduct,←Finset.sum_sub_distrib,Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro idx _
  ring

lemma hlBanachFormUpdateSmul {n order : ℕ} (T : HlOrderTensor n order)
    (X : Fin order → Fin n → ℝ) (a : Fin order) (u : Fin n → ℝ) (t : ℝ) :
    hlOrderTensorForm T (Function.update X a (t • u)) =
      t*hlOrderTensorForm T (Function.update X a u) := by
  unfold hlOrderTensorForm
  simp only [hlBanachUpdateProduct,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro idx _
  ring

lemma hlBanachFormPermute {n order : ℕ} (T : HlOrderTensor n order) (hT : hlOrderSymmetry T)
    (X : Fin order → Fin n → ℝ) (e : Equiv.Perm (Fin order)) :
    hlOrderTensorForm T (X ∘ e)=hlOrderTensorForm T X := by
  unfold hlOrderTensorForm
  apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Fin n)))
  intro idx
  have hi : Equiv.arrowCongr e (Equiv.refl (Fin n)) idx = idx ∘ e.symm := rfl
  rw [hi,hT idx e.symm]
  congr 1
  apply Fintype.prod_equiv e
  intro i
  simp

lemma hlTwoSlotsSwap {n order : ℕ} (X : Fin order → Fin n → ℝ)
    {a b : Fin order} (hab : a≠b) (u v : Fin n → ℝ) :
    hlTwoSlots X a b u v ∘ Equiv.swap a b=hlTwoSlots X a b v u := by
  funext i
  by_cases hi : i=a
  · subst i
    simp [hlTwoSlots,hab]
  · by_cases hj : i=b
    · subst i
      simp [hlTwoSlots,hab]
    · simp [hlTwoSlots,hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]

lemma hlBanachTwoUpdateComm {n order : ℕ} (X : Fin order → Fin n → ℝ)
    {a b : Fin order} (hab : a≠b) (u v : Fin n → ℝ) :
    hlTwoSlots X a b u v=hlTwoSlots X b a v u := by
  unfold hlTwoSlots
  exact Function.update_comm (β:=fun _ : Fin order => Fin n → ℝ) hab u v X

lemma hlBanachTwoPolar {n order : ℕ} (T : HlOrderTensor n order) (hT : hlOrderSymmetry T)
    (X : Fin order → Fin n → ℝ) {a b : Fin order} (hab : a≠b)
    (u v : Fin n → ℝ) :
    4*hlOrderTensorForm T (hlTwoSlots X a b u v) =
      hlOrderTensorForm T (hlTwoSlots X a b (u+v) (u+v)) -
        hlOrderTensorForm T (hlTwoSlots X a b (u-v) (u-v)) := by
  let B := fun u v => hlOrderTensorForm T (hlTwoSlots X a b u v)
  have hSymm : B v u=B u v := by
    change hlOrderTensorForm T (hlTwoSlots X a b v u)=_
    rw [←hlTwoSlotsSwap X hab u v,hlBanachFormPermute T hT]
  have ha (w : Fin n → ℝ) : B (u+v) w=B u w+B v w := by
    change hlOrderTensorForm T (hlTwoSlots X a b (u+v) w) =
      hlOrderTensorForm T (hlTwoSlots X a b u w)+hlOrderTensorForm T (hlTwoSlots X a b v w)
    rw [hlBanachTwoUpdateComm X hab (u+v) w,hlBanachTwoUpdateComm X hab u w,
      hlBanachTwoUpdateComm X hab v w]
    exact hlBanachFormUpdateAdd T _ _ _ _
  have hs (w : Fin n → ℝ) : B (u-v) w=B u w-B v w := by
    change hlOrderTensorForm T (hlTwoSlots X a b (u-v) w) =
      hlOrderTensorForm T (hlTwoSlots X a b u w)-hlOrderTensorForm T (hlTwoSlots X a b v w)
    rw [hlBanachTwoUpdateComm X hab (u-v) w,hlBanachTwoUpdateComm X hab u w,
      hlBanachTwoUpdateComm X hab v w]
    exact hlBanachFormUpdateSub T _ _ _ _
  have hb (w : Fin n → ℝ) : B w (u+v)=B w u+B w v := hlBanachFormUpdateAdd T _ b u v
  have ht (w : Fin n → ℝ) : B w (u-v)=B w u-B w v := hlBanachFormUpdateSub T _ b u v
  change 4*B u v = B (u+v) (u+v)-B (u-v) (u-v)
  rw [ha,hs,hb,hb,ht,ht,hSymm]
  ring

lemma hlBanachTwoScale {n order : ℕ} (T : HlOrderTensor n order)
    (X : Fin order → Fin n → ℝ) {a b : Fin order} (hab : a≠b)
    (u v : Fin n → ℝ) (t s : ℝ) :
    hlOrderTensorForm T (hlTwoSlots X a b (t • u) (s • v)) =
      (t*s)*hlOrderTensorForm T (hlTwoSlots X a b u v) := by
  rw [show hlOrderTensorForm T (hlTwoSlots X a b (t • u) (s • v)) =
      s*hlOrderTensorForm T (hlTwoSlots X a b (t • u) v) from
        hlBanachFormUpdateSmul T _ _ _ _,
      hlBanachTwoUpdateComm X hab (t • u) v]
  unfold hlTwoSlots
  rw [hlBanachFormUpdateSmul]
  change s*(t*hlOrderTensorForm T (hlTwoSlots X b a v u)) =
    t*s*hlOrderTensorForm T (hlTwoSlots X a b u v)
  rw [←hlBanachTwoUpdateComm X hab u v]
  ring

lemma hlBanachAllScale {n order : ℕ} (T : HlOrderTensor n order)
    (X : Fin order → Fin n → ℝ) (c : Fin order → ℝ) :
    hlOrderTensorForm T (fun i j => c i*X i j)=(∏ i, c i)*hlOrderTensorForm T X := by
  unfold hlOrderTensorForm
  simp only [Finset.prod_mul_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro idx _
  ring

lemma hlBanachTwoUnit {n order : ℕ} {X : Fin order → Fin n → ℝ}
    (hX : ∀ i, X i∈hlHLZUnit n) {a b : Fin order}
    {u v : Fin n → ℝ} (hu : u∈hlHLZUnit n) (hv : v∈hlHLZUnit n) :
    ∀ i, hlTwoSlots X a b u v i∈hlHLZUnit n := by
  intro i
  by_cases hi : i=b
  · simpa [hlTwoSlots,hi] using hv
  · by_cases hj : i=a
    · subst i
      simpa [hlTwoSlots,hi] using hu
    · simpa [hlTwoSlots,hi,hj] using hX i
lemma hlTwoSlotsBase {n order : ℕ} (X : Fin order → Fin n → ℝ) (a b : Fin order) :
    hlTwoSlots X a b (X a) (X b)=X := by
  funext i
  by_cases hi : i=b
  · simp [hlTwoSlots,hi]
  · by_cases hj : i=a
    · simp [hlTwoSlots,hi,hj]
    · simp [hlTwoSlots,hi,hj]

def hlBanachTotal {n order : ℕ} (X : Fin order → Fin n → ℝ) : Fin n → ℝ :=
  fun j => ∑ i, X i j

def hlBanachOtherTotal {n order : ℕ} (X : Fin order → Fin n → ℝ)
    (a b : Fin order) : Fin n → ℝ :=
  fun j => ∑ i ∈ (Finset.univ.erase a).erase b, X i j

lemma hlBanachSumReplace {n order : ℕ} (X : Fin order → Fin n → ℝ)
    {a b : Fin order} (hab : a≠b) (u v : Fin n → ℝ) :
    hlBanachTotal (hlTwoSlots X a b u v) = hlBanachOtherTotal X a b+(u+v) := by
  funext j
  unfold hlBanachTotal hlBanachOtherTotal
  let Z := hlTwoSlots X a b u v
  have hm : b∈(Finset.univ : Finset (Fin order)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ _⟩
  change (∑ i, Z i j)=(∑ i ∈ (Finset.univ.erase a).erase b, X i j)+(u j+v j)
  rw [←Finset.add_sum_erase _ (fun i => Z i j) (Finset.mem_univ a),
      ←Finset.add_sum_erase _ (fun i => Z i j) hm]
  have ha : Z a=u := by simp [Z,hlTwoSlots,hab]
  have hb : Z b=v := by simp [Z,hlTwoSlots]
  have hc :
      (∑ i∈(Finset.univ.erase a).erase b, Z i j) =
      ∑ i∈(Finset.univ.erase a).erase b, X i j := by
    apply Finset.sum_congr rfl
    intro i hi
    have hnB := (Finset.mem_erase.mp hi).1
    have hnA := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [Z,hlTwoSlots,hnA,hnB]
  rw [ha,hb,hc]
  ring

def hlBanachDot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i, u i*v i

lemma hlBanachScoreExpansion {n : ℕ} (R s : Fin n → ℝ) (b : ℝ) :
    hlHLZSq (R+b • s)=hlHLZSq R+2*b*hlBanachDot R s+b^2*hlHLZSq s := by
  unfold hlHLZSq hlBanachDot
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma hlBanachNormalizeOne {n : ℕ} {s : Fin n → ℝ} (hs : s≠0) :
    ∃ c : ℝ, 0<c ∧ c^2=hlHLZSq s ∧ (c⁻¹ • s)∈hlHLZUnit n ∧ c • (c⁻¹ • s)=s := by
  obtain ⟨c,hc,hc2,hc1,_⟩ := hlQiNormalize 2 (Or.inl rfl) s hs
  refine ⟨c,hc,hc2,hc1,?_⟩
  rw [smul_smul,mul_inv_cancel₀ hc.ne',one_smul]

lemma hlBanachPairAlign {n order : ℕ} (T : HlOrderTensor n order) (hT : hlOrderSymmetry T)
    (X : Fin order → Fin n → ℝ) {a b : Fin order} (hab : a≠b)
    (hX : ∀ i, X i∈hlHLZUnit n)
    (M : ℝ) (hM : ∀ Y : Fin order → Fin n → ℝ, (∀ i, Y i∈hlHLZUnit n) →
      |hlOrderTensorForm T Y|≤M)
    (hTop : |hlOrderTensorForm T X|=M)
    (hTopScore : ∀ Y : Fin order → Fin n → ℝ, (∀ i, Y i∈hlHLZUnit n) →
      |hlOrderTensorForm T Y|=M → hlHLZSq (hlBanachTotal Y) ≤ hlHLZSq (hlBanachTotal X)) :
    X a=X b := by
  let x := X a
  let y := X b
  let R := hlBanachOtherTotal X a b
  let s := x+y
  let B := fun u v => hlOrderTensorForm T (hlTwoSlots X a b u v)
  have hBx : |B x y|=M := by simpa [B,x,y,hlTwoSlotsBase] using hTop
  have hbTotal : hlBanachTotal X=R+s := by
    simpa [x,y,R,s,hlTwoSlotsBase] using hlBanachSumReplace X hab x y
  have hU (k : Fin order) : (-1:ℝ) • X k∈hlHLZUnit n := by
    change (∑ i, ((-1:ℝ)*X k i)^2)=1
    simpa [hlHLZUnit,hlHLZSq] using hX k
  have Bflip : |B ((-1:ℝ) • x) ((-1:ℝ) • y)|=M := by
    change |hlOrderTensorForm T (hlTwoSlots X a b ((-1:ℝ) • x) ((-1:ℝ) • y))|=M
    rw [hlBanachTwoScale T X hab]
    simpa [B] using hBx
  have hFlip := hTopScore _ (hlBanachTwoUnit hX (hU a) (hU b)) Bflip
  rw [hlBanachSumReplace X hab,hbTotal] at hFlip
  have hFlipR :
      hlBanachOtherTotal X a b+((-1:ℝ) • x+(-1:ℝ) • y) = R+(-1:ℝ) • s := by
    funext j
    simp only [s,R,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hFlipR,hlBanachScoreExpansion] at hFlip
  have hTotalRight : hlHLZSq (R+s)=hlHLZSq R+2*hlBanachDot R s+hlHLZSq s := by
    simpa using hlBanachScoreExpansion R s 1
  rw [hTotalRight] at hFlip
  have hDot : 0≤hlBanachDot R s := by nlinarith
  by_contra hxy
  have hdiff : x-y≠0 := sub_ne_zero.mpr hxy
  have uX : hlHLZSq x=1 := hX a
  have uY : hlHLZSq y=1 := hX b
  by_cases hs : s=0
  · have hy : y=(-1:ℝ) • x := by
      have hh : x+y=0 := hs
      simpa using eq_neg_of_add_eq_zero_right hh
    have BnegY : |B x ((-1:ℝ) • y)|=M := by
      change |hlOrderTensorForm T (hlTwoSlots X a b x ((-1:ℝ) • y))|=M
      have q := hlBanachTwoScale T X hab x y 1 (-1)
      simp only [one_smul,one_mul] at q
      rw [q]
      simpa [B] using hBx
    have BnegX : |B ((-1:ℝ) • x) y|=M := by
      change |hlOrderTensorForm T (hlTwoSlots X a b ((-1:ℝ) • x) y)|=M
      have q := hlBanachTwoScale T X hab x y (-1) 1
      simp only [one_smul,mul_one] at q
      rw [q]
      simpa [B] using hBx
    have hPos := hTopScore _ (hlBanachTwoUnit hX (hX a) (hU b)) BnegY
    have hNeg := hTopScore _ (hlBanachTwoUnit hX (hU a) (hX b)) BnegX
    rw [hlBanachSumReplace X hab,hbTotal,hs,add_zero] at hPos hNeg
    change hlHLZSq (R+(x+(-1:ℝ) • y))≤hlHLZSq R at hPos
    change hlHLZSq (R+((-1:ℝ) • x+y))≤hlHLZSq R at hNeg
    rw [hy,smul_smul] at hPos
    rw [hy] at hNeg
    have e1 : x+((-1:ℝ)*(-1:ℝ)) • x = (2:ℝ) • x := by
      funext j
      simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      ring
    have e2 : (-1:ℝ) • x+(-1:ℝ) • x=(-2:ℝ) • x := by
      funext j
      simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      ring
    rw [e1,hlBanachScoreExpansion,uX] at hPos
    rw [e2,hlBanachScoreExpansion,uX] at hNeg
    linarith
  · obtain ⟨c,hc,hcSq,hcUnit,hcX⟩ := hlBanachNormalizeOne hs
    obtain ⟨d,hd,hdSq,hdUnit,hdX⟩ := hlBanachNormalizeOne hdiff
    let p := c⁻¹ • s
    let w := d⁻¹ • (x-y)
    have hu : p∈hlHLZUnit n := hcUnit
    have hv : w∈hlHLZUnit n := hdUnit
    have hPar := hlHLZParallelogram x y
    change hlHLZSq s+hlHLZSq (x-y)=2*(hlHLZSq x+hlHLZSq y) at hPar
    rw [←hcSq,←hdSq,uX,uY] at hPar
    have hcLt : c<2 := by
      have hD : 0<d^2 := by positivity
      nlinarith
    have Bp := hM (hlTwoSlots X a b p p) (hlBanachTwoUnit hX hu hu)
    have Bw := hM (hlTwoSlots X a b w w) (hlBanachTwoUnit hX hv hv)
    change |B p p|≤M at Bp
    change |B w w|≤M at Bw
    have hPolar := hlBanachTwoPolar T hT X hab x y
    change 4*B x y = B s s-B (x-y) (x-y) at hPolar
    have hcR : c • p=s := hcX
    have hdR : d • w=x-y := hdX
    have hBP : B s s=c^2*B p p := by
      rw [←hcR]
      simpa [B,pow_two] using hlBanachTwoScale T X hab p p c c
    have hBW : B (x-y) (x-y)=d^2*B w w := by
      rw [←hdR]
      simpa [B,pow_two] using hlBanachTwoScale T X hab w w d d
    rw [hBP,hBW] at hPolar
    have hLower : 4*M≤c^2*|B p p|+d^2*|B w w| := by
      have he := abs_sub (c^2*B p p) (d^2*B w w)
      rw [←hPolar,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4),hBx,
        abs_mul,abs_mul,abs_of_nonneg (sq_nonneg c),abs_of_nonneg (sq_nonneg d)] at he
      exact he
    have hAbs : |B p p|=M := by
      have h1 : c^2*|B p p|≤c^2*M := mul_le_mul_of_nonneg_left Bp (sq_nonneg c)
      have h2 : d^2*|B w w|≤d^2*M := mul_le_mul_of_nonneg_left Bw (sq_nonneg d)
      have h4 : c^2*M+d^2*M=4*M := by linear_combination M*hPar
      have hGe : c^2*M≤c^2*|B p p| := by linarith
      exact le_antisymm Bp ((mul_le_mul_iff_right₀ (by positivity : 0<c^2)).mp hGe)
    have hScore := hTopScore _ (hlBanachTwoUnit hX hu hu) hAbs
    rw [hlBanachSumReplace X hab,hbTotal] at hScore
    have e : p+p=(2/c) • s := by
      funext j
      simp only [p,Pi.smul_apply,Pi.add_apply,smul_eq_mul,div_eq_mul_inv]
      ring
    rw [show hlBanachOtherTotal X a b=R from rfl,e,hlBanachScoreExpansion,hTotalRight,←hcSq] at hScore
    have hDiv : 1<2/c := (lt_div_iff₀ hc).mpr (by simpa using hcLt)
    have hInc : 0<((2/c)^2-1)*c^2 := by
      apply mul_pos _ (by positivity)
      have hp1 := mul_pos (show 0<2/c-1 by linarith) (show 0<2/c+1 by linarith)
      nlinarith
    have hInc2 : 0≤2*(2/c-1)*hlBanachDot R s := by
      exact mul_nonneg (by linarith) hDot
    nlinarith

lemma hlBanachAttainedDiagonal {n order : ℕ} (hn : 0<n) (ho : 0<order)
    (T : HlOrderTensor n order) (hT : hlOrderSymmetry T) :
    ∃ (M : ℝ) (u : Fin n → ℝ), u∈hlHLZUnit n ∧
      |hlOrderTensorForm T (fun _ => u)|=M ∧
      ∀ Y : Fin order → Fin n → ℝ, (∀ i, Y i∈hlHLZUnit n) → |hlOrderTensorForm T Y|≤M := by
  let U : Set (Fin order → Fin n → ℝ) := Set.pi Set.univ (fun _ => hlHLZUnit n)
  let F := fun Y : Fin order → Fin n → ℝ => |hlOrderTensorForm T Y|
  let D := fun Y : Fin order → Fin n → ℝ => hlHLZSq (hlBanachTotal Y)
  have hUnit : (Pi.single ⟨0,hn⟩ 1 : Fin n → ℝ)∈hlHLZUnit n := by
    simp [hlHLZUnit,hlHLZSq,Pi.single_apply,Finset.sum_ite_eq']
  have hN : U.Nonempty := ⟨fun _ => _,fun _ _ => hUnit⟩
  have hCU : IsCompact U := isCompact_univ_pi (fun _ => hlQiSphereCompact 2 (Or.inl rfl))
  have hCF : Continuous F := by unfold F hlOrderTensorForm; fun_prop
  have hCD : Continuous D := by unfold D hlHLZSq hlBanachTotal; fun_prop
  obtain ⟨M,hM⟩ := (hCU.image hCF).exists_isGreatest (hN.image F)
  let U' := U∩{Y | F Y=M}
  have hN' : U'.Nonempty := by
    obtain ⟨Y,hY,hYM⟩ := hM.1
    exact ⟨Y,hY,hYM⟩
  have hC' : IsCompact U' := hCU.inter_right (isClosed_eq hCF continuous_const)
  obtain ⟨m,hm⟩ := (hC'.image hCD).exists_isGreatest (hN'.image D)
  obtain ⟨X,hX,hDX⟩ := hm.1
  have ux (i : Fin order) : X i∈hlHLZUnit n := hX.1 i (Set.mem_univ _)
  have hTop : |hlOrderTensorForm T X|=M := hX.2
  have upper (Y : Fin order → Fin n → ℝ) (hY : ∀ i, Y i∈hlHLZUnit n) :
      |hlOrderTensorForm T Y|≤M := hM.2 ⟨Y,fun i _ => hY i,rfl⟩
  have score (Y : Fin order → Fin n → ℝ) (hY : ∀ i, Y i∈hlHLZUnit n)
      (hYM : |hlOrderTensorForm T Y|=M) : D Y≤D X := by
    rw [hDX]
    exact hm.2 ⟨Y,⟨fun i _ => hY i,hYM⟩,rfl⟩
  let a : Fin order := ⟨0,ho⟩
  have hc : X=fun _ => X a := by
    funext b
    by_cases h : b=a
    · simp [h]
    · exact hlBanachPairAlign T hT X h ux M upper hTop score
  refine ⟨M,X a,ux a,?_,upper⟩
  exact (congrArg F hc).symm.trans hTop

lemma hlBanachSpectralNormalize {n order : ℕ} (T : HlOrderTensor n order)
    (Y : Fin order → Fin n → ℝ) (hY : ∀ i, Y i≠0) :
    ∃ X : Fin order → Fin n → ℝ, (∀ i, X i∈hlHLZUnit n) ∧
      hlOrderSpectralQuotient T Y=|hlOrderTensorForm T X| := by
  let c : Fin order → ℝ := fun i => Real.sqrt (hlHLZSq (Y i))
  have hc (i : Fin order) : 0<c i := Real.sqrt_pos_of_pos (hlQiPowerPositive 2 (Or.inl rfl) (Y i) (hY i))
  let X : Fin order → Fin n → ℝ := fun i j => (c i)⁻¹*Y i j
  have hUnit (i : Fin order) : X i∈hlHLZUnit n := by
    change hlQiNormPower 2 (fun j => (c i)⁻¹*Y i j)=1
    have hSq : (c i)^2=hlHLZSq (Y i) := Real.sq_sqrt (hlHLZSqNonneg _)
    rw [hlQiNormScale,inv_pow,hSq]
    exact inv_mul_cancel₀ (hlQiPowerPositive 2 (Or.inl rfl) (Y i) (hY i)).ne'
  refine ⟨X,hUnit,?_⟩
  have hEq : hlOrderTensorForm T X = (∏ i, (c i)⁻¹)*hlOrderTensorForm T Y :=
    hlBanachAllScale T Y (fun i => (c i)⁻¹)
  unfold hlOrderSpectralQuotient
  change |hlOrderTensorForm T Y|/(∏ i, c i)=_
  rw [hEq,abs_mul,Finset.prod_inv_distrib,abs_inv,
    abs_of_nonneg (Finset.prod_nonneg fun i _ => (hc i).le),div_eq_inv_mul]

lemma hlBanachDiagonalQuotient {n order : ℕ} (T : HlOrderTensor n order) (u : Fin n → ℝ) :
    hlOrderSpectralQuotient T (fun _ => u)=
      |hlOrderTensorForm T (fun _ => u)|/(Real.sqrt (hlHLZSq u))^order := by
  simp [hlOrderSpectralQuotient]

lemma hlBanachUnitQuotient {n order : ℕ} (T : HlOrderTensor n order)
    (X : Fin order → Fin n → ℝ) (hX : ∀ i, X i∈hlHLZUnit n) :
    hlOrderSpectralQuotient T X=|hlOrderTensorForm T X| := by
  have h (i : Fin order) : hlHLZSq (X i)=1 := hX i
  simp [hlOrderSpectralQuotient,h]

theorem hlProvePrintedBanachNorms : hlPrintedBanachNorms := by
  intro n order ho T hT
  have horder : 0<order := by rcases ho with rfl|rfl <;> decide
  by_cases hn : n=0
  · subst n
    let a : Fin order := ⟨0,horder⟩
    have h1 : {r | ∃ vectors : Fin order → Fin 0 → ℝ, (∀ i, vectors i≠0) ∧
        r=hlOrderSpectralQuotient T vectors}=∅ := by
      ext r
      constructor
      · rintro ⟨v,hv,_⟩
        exact False.elim (hv a (funext fun i => Fin.elim0 i))
      · exact False.elim
    have h2 : {r | ∃ u : Fin 0 → ℝ, u≠0 ∧
        r=|hlOrderTensorForm T (fun _ => u)|/(Real.sqrt (hlHLZSq u))^order}=∅ := by
      ext r
      constructor
      · rintro ⟨u,hu,_⟩
        exact False.elim (hu (funext fun i => Fin.elim0 i))
      · exact False.elim
    unfold hlOrderSpectralNorm hlOrderDiagonalNorm
    rw [h1,h2]
  · obtain ⟨M,u,hu,hM,hUpper⟩ := hlBanachAttainedDiagonal (Nat.pos_of_ne_zero hn) horder T hT
    have hu0 := hlQiNormNonzero 2 (Or.inl rfl) u hu
    have hMax (Y : Fin order → Fin n → ℝ) (hY : ∀ i, Y i≠0) :
        hlOrderSpectralQuotient T Y≤M := by
      obtain ⟨X,hX,h⟩ := hlBanachSpectralNormalize T Y hY
      rw [h]
      exact hUpper X hX
    have hEquiv : hlOrderSpectralQuotient T (fun _ => u)=M :=
      (hlBanachUnitQuotient T _ (fun _ => hu)).trans hM
    have h1 : IsGreatest {r | ∃ vectors : Fin order → Fin n → ℝ, (∀ i, vectors i≠0) ∧
        r=hlOrderSpectralQuotient T vectors} M := by
      refine ⟨⟨_,fun _ => hu0,hEquiv.symm⟩,?_⟩
      rintro r ⟨Y,hY,rfl⟩
      exact hMax Y hY
    have h2 : IsGreatest {r | ∃ u : Fin n → ℝ, u≠0 ∧
        r=|hlOrderTensorForm T (fun _ => u)|/(Real.sqrt (hlHLZSq u))^order} M := by
      refine ⟨⟨u,hu0,?_⟩,?_⟩
      · rw [←hlBanachDiagonalQuotient]
        exact hEquiv.symm
      · rintro r ⟨v,hv,hr⟩
        rw [hr,←hlBanachDiagonalQuotient]
        exact hMax _ (fun _ => hv)
    exact h1.csSup_eq.trans h2.csSup_eq.symm

def hlOrderFrobSq {n order : ℕ} (T : HlOrderTensor n order) : ℝ := ∑ idx, (T idx)^2

lemma hlBanachOuterNormOne {n order : ℕ} (X : Fin order → Fin n → ℝ)
    (hX : ∀ i, X i∈hlHLZUnit n) :
    (∑ idx : Fin order → Fin n, (∏ i, X i (idx i))^2) = 1 := by
  have e (idx : Fin order → Fin n) :
      (∏ i, X i (idx i))^2=∏ i, (X i (idx i))^2 := by
    simp [pow_two,Finset.prod_mul_distrib]
  simp only [e]
  rw [←Fintype.prod_sum (κ:=fun _ : Fin order => Fin n) (fun i j => (X i j)^2)]
  have h (i : Fin order) : (∑ j, (X i j)^2)=1 := hX i
  simp [h]

lemma hlOrderErrorSquare {n order : ℕ} (T : HlOrderTensor n order) (σ : ℝ)
    (X : Fin order → Fin n → ℝ) (hX : ∀ i, X i∈hlHLZUnit n) :
    (hlOrderRankOneError T σ X)^2=hlOrderFrobSq T-2*σ*hlOrderTensorForm T X+σ^2 := by
  unfold hlOrderRankOneError
  rw [Real.sq_sqrt (Finset.sum_nonneg fun idx _ => sq_nonneg _)]
  have eq (idx : Fin order → Fin n) :
      (T idx-σ*(∏ k, X k (idx k)))^2 =
      (T idx)^2-(2*σ)*(T idx*(∏ k, X k (idx k)))+σ^2*(∏ k, X k (idx k))^2 := by ring
  simp only [eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    hlBanachOuterNormOne X hX,mul_one,hlOrderFrobSq,hlOrderTensorForm]

theorem hlProvePrintedBanachApproximation : hlPrintedBanachApproximation := by
  intro n hn T hT
  obtain ⟨M,u,hu,huM,hMax⟩ := hlBanachAttainedDiagonal hn (by decide : 0<3) T hT
  have hM : 0≤M := huM ▸ abs_nonneg _
  have hV : ∃ v∈hlHLZUnit n, hlOrderTensorForm T (fun _ => v)=M := by
    by_cases h : 0≤hlOrderTensorForm T (fun _ => u)
    · exact ⟨u,hu,(abs_of_nonneg h).symm.trans huM⟩
    · refine ⟨(-1:ℝ) • u,?_,?_⟩
      · change (∑ i, ((-1:ℝ)*u i)^2)=1
        simpa [hlHLZUnit,hlHLZSq] using hu
      · have he := hlBanachAllScale T (fun _ => u) (fun _ => (-1:ℝ))
        have hProd : (∏ _ : Fin 3, (-1:ℝ))= -1 := by norm_num [Fin.prod_univ_succ]
        rw [hProd] at he
        change hlOrderTensorForm T (fun _ => fun j => (-1:ℝ)*u j) = M
        exact he.trans ((neg_one_mul _).trans ((abs_of_nonpos (le_of_not_ge h)).symm.trans huM))
  obtain ⟨v,hv,hvM⟩ := hV
  let Y : Fin 3 → Fin n → ℝ := fun _ => v
  let r := hlOrderRankOneError T M Y
  have hY (i : Fin 3) : Y i∈hlHLZUnit n := hv
  have hr : r^2 = hlOrderFrobSq T-M^2 := by
    rw [show r=hlOrderRankOneError T M Y from rfl,hlOrderErrorSquare T M Y hY]
    rw [show hlOrderTensorForm T Y=M from hvM]
    ring
  have hr₀ : 0≤r := Real.sqrt_nonneg _
  have hCompare (σ : ℝ) (hσ : 0≤σ) (X : Fin 3 → Fin n → ℝ)
      (hX : ∀ i, X i∈hlHLZUnit n) : r≤hlOrderRankOneError T σ X := by
    apply (sq_le_sq₀ hr₀ (Real.sqrt_nonneg _)).mp
    change r^2≤(hlOrderRankOneError T σ X)^2
    rw [hr,hlOrderErrorSquare T σ X hX]
    have hL : hlOrderTensorForm T X≤M := (le_abs_self _).trans (hMax X hX)
    have hB := mul_nonneg hσ (sub_nonneg.mpr hL)
    nlinarith [sq_nonneg (σ-M)]
  exact ⟨r,M,⟨⟨M,hM,Y,hY,rfl⟩,by
      rintro z ⟨σ,hσ,X,hX,rfl⟩; exact hCompare σ hσ X hX⟩,
    ⟨⟨M,hM,v,hv,rfl⟩,by
      rintro z ⟨σ,hσ,w,hw,rfl⟩; exact hCompare σ hσ (fun _ => w) (fun _ => hw)⟩,
    hM,Y,v,hY,hv,rfl,rfl⟩
def hlRankOneSimple {n m l : ℕ} (T : Fin n → Fin m → Fin l → ℝ) : Prop :=
  ∃ (u : Fin n → ℝ) (v : Fin m → ℝ) (w : Fin l → ℝ),
    ∀ i j k, T i j k=u i*v j*w k

def hlRankOnePolynomialIdentities {n m l : ℕ} (T : Fin n → Fin m → Fin l → ℝ) : Prop :=
  ∀ p q r i j k, T p q r*(T i j k)^2 = T p j k*T i q k*T i j r

lemma hlRankOneIdentitiesEquiv {n m l : ℕ} (T : Fin n → Fin m → Fin l → ℝ) :
    hlRankOneSimple T ↔ hlRankOnePolynomialIdentities T := by
  constructor
  · rintro ⟨u,v,w,h⟩ p q r i j k
    simp only [h]
    ring
  · intro h
    by_cases hT : T=0
    · exact ⟨0,0,0,fun i j k => by simp [hT]⟩
    · have hSome : ∃ i j k, T i j k≠0 := by
        by_contra! hZero
        exact hT (funext fun i => funext fun j => funext fun k => hZero i j k)
      obtain ⟨i,j,k,hijk⟩ := hSome
      refine ⟨fun p => T p j k,fun q => T i q k/T i j k, fun r => T i j r/T i j k,?_⟩
      intro p q r
      field_simp
      linear_combination h p q r i j k

lemma hlRankOneAtMostOneEquiv {n m l : ℕ} (T : Fin n → Fin m → Fin l → ℝ) :
    (∃ r : ℕ, r≤1 ∧ hlRankDecomposable T r) ↔ hlRankOneSimple T := by
  constructor
  · rintro ⟨r,hr,u,v,w,h⟩
    interval_cases r
    · exact ⟨0,0,0,fun i j k => by simpa using h i j k⟩
    · exact ⟨u 0,v 0,w 0,fun i j k => by simpa [Fin.sum_univ_one] using h i j k⟩
  · rintro ⟨u,v,w,h⟩
    exact ⟨1,le_rfl,(fun _ => u),(fun _ => v),(fun _ => w),
      fun i j k => by simpa [Fin.sum_univ_one] using h i j k⟩

def hlPrintedRankOneClosed : Prop :=
  ∀ n m l : ℕ, IsClosed {T : Fin n → Fin m → Fin l → ℝ | ∃ r : ℕ, r≤1 ∧ hlRankDecomposable T r}

theorem hlProvePrintedRankOneClosed : hlPrintedRankOneClosed := by
  intro n m l
  have hEq :
      {T : Fin n → Fin m → Fin l → ℝ | ∃ r : ℕ, r≤1 ∧ hlRankDecomposable T r} =
       ⋂ p, ⋂ q, ⋂ r, ⋂ i, ⋂ j, ⋂ k,
       {T : Fin n → Fin m → Fin l → ℝ | T p q r*(T i j k)^2=T p j k*T i q k*T i j r} := by
    ext T
    simp only [Set.mem_setOf_eq,Set.mem_iInter,hlRankOneAtMostOneEquiv,hlRankOneIdentitiesEquiv,
      hlRankOnePolynomialIdentities]
  rw [hEq]
  apply isClosed_iInter
  intro p
  apply isClosed_iInter
  intro q
  apply isClosed_iInter
  intro r
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro k
  exact isClosed_eq (by fun_prop) (by fun_prop)
abbrev HlColorCoordinates (n : ℕ) := Fin n ⊕ (Fin n ⊕ Unit)

def hlColorXIndex {n : ℕ} (i : Fin n) : HlColorCoordinates n := .inl i
def hlColorYIndex {n : ℕ} (i : Fin n) : HlColorCoordinates n := .inr (.inl i)
def hlColorZIndex (n : ℕ) : HlColorCoordinates n := .inr (.inr ())

def hlMatrixUnit {R ι : Type} [One R] [Zero R] [DecidableEq ι] (i j k l : ι) : R :=
  if k=i ∧ l=j then 1 else 0

def hlColorCoefficient {R : Type} [CommRing R] {n : ℕ} (G : HlSimpleGraph n) (i : Fin n) (a : Fin 4) :
    HlColorCoordinates n → HlColorCoordinates n → R :=
  let z := hlColorZIndex n
  let x := hlColorXIndex
  let y := hlColorYIndex
  let d := hlMatrixUnit (R:=R)
  ![d (x i) (y i)-d z z, d (y i) z-d (x i) (x i), d (x i) z-d (y i) (y i),
    ∑ j ∈ (Finset.univ.filter fun j => G.adjacent i j=true),
      (d (x i) (x i)+d (x i) (x j)+d (x j) (x j))] a

def hlColorPacked {R : Type} [Zero R] {n : ℕ} (x y : Fin n → R) (z : R) :
    HlColorCoordinates n → R :=
  Sum.elim x (Sum.elim y (fun _ => z))

lemma hlColorPackedNonzero {R : Type} [Zero R] {n : ℕ} (x y : Fin n → R) (z : R) :
    hlColorPacked x y z≠0 ↔ x≠0 ∨ y≠0 ∨ z≠0 := by
  constructor
  · intro h
    by_contra! he
    apply h
    funext i
    rcases i with i|i <;> try rcases i with i|i <;> simp [hlColorPacked,he.1,he.2.1,he.2.2]
  · intro h he
    have ex : x=0 := funext fun i => congrFun he (hlColorXIndex i)
    have ey : y=0 := funext fun i => congrFun he (hlColorYIndex i)
    have ez : z=0 := congrFun he (hlColorZIndex n)
    exact h.elim (fun h => h ex) (fun h => h.elim (fun h => h ey) (fun h => h ez))

lemma hlQuadMatrixUnit {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (x : ι → R) (i j : ι) : hlQuad (hlMatrixUnit i j) x=x i*x j := by
  unfold hlQuad hlMatrixUnit
  simp only [ite_mul,zero_mul,one_mul,ite_and,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,Finset.sum_ite_irrel,Finset.sum_const_zero]

lemma hlQuadMatrixAdd {R ι : Type} [CommRing R] [Fintype ι] (A B : ι → ι → R) (x : ι → R) :
    hlQuad (A+B) x=hlQuad A x+hlQuad B x := by
  simp [hlQuad,add_mul,Finset.sum_add_distrib]

lemma hlQuadMatrixSub {R ι : Type} [CommRing R] [Fintype ι] (A B : ι → ι → R) (x : ι → R) :
    hlQuad (A-B) x=hlQuad A x-hlQuad B x := by
  simp [hlQuad,sub_mul,Finset.sum_sub_distrib]

lemma hlQuadMatrixSum {R ι I : Type} [CommRing R] [Fintype ι] (p : Finset I)
    (A : I → ι → ι → R) (x : ι → R) :
    hlQuad (∑ a ∈ p, A a) x=∑ a ∈ p, hlQuad (A a) x := by
  classical
  induction p using Finset.induction_on with
  | empty => simp [hlQuad]
  | @insert i p h ih => rw [Finset.sum_insert h,hlQuadMatrixAdd,ih,Finset.sum_insert h]

lemma hlColorCoefficientsExact {n : ℕ} (G : HlSimpleGraph n) (x y : Fin n → ℂ) (z : ℂ) :
    (∀ i : Fin n, ∀ a : Fin 4, hlQuad (hlColorCoefficient G i a) (hlColorPacked x y z)=0) ↔
    hlColorPolynomials G x y z := by
  have e0 (i : Fin n) :
      hlQuad (hlColorCoefficient G i 0) (hlColorPacked x y z)=x i*y i-z^2 := by
    simp [hlColorCoefficient,hlQuadMatrixSub,hlQuadMatrixUnit,hlColorPacked,
      hlColorXIndex,hlColorYIndex,hlColorZIndex,pow_two]
  have e1 (i : Fin n) :
      hlQuad (hlColorCoefficient G i 1) (hlColorPacked x y z)=y i*z-(x i)^2 := by
    simp [hlColorCoefficient,hlQuadMatrixSub,hlQuadMatrixUnit,hlColorPacked,
      hlColorXIndex,hlColorYIndex,hlColorZIndex,pow_two]
  have e2 (i : Fin n) :
      hlQuad (hlColorCoefficient G i 2) (hlColorPacked x y z)=x i*z-(y i)^2 := by
    simp [hlColorCoefficient,hlQuadMatrixSub,hlQuadMatrixUnit,hlColorPacked,
      hlColorXIndex,hlColorYIndex,hlColorZIndex,pow_two]
  have e3 (i : Fin n) :
      hlQuad (hlColorCoefficient G i 3) (hlColorPacked x y z) =
      ∑ j ∈ (Finset.univ.filter fun j => G.adjacent i j=true), ((x i)^2+x i*x j+(x j)^2) := by
    simp [hlColorCoefficient,hlQuadMatrixSum,hlQuadMatrixAdd,hlQuadMatrixUnit,hlColorPacked,
      hlColorXIndex,pow_two]
  constructor
  · intro h
    exact ⟨fun i => ⟨e0 i ▸ h i 0,e1 i ▸ h i 1,e2 i ▸ h i 2⟩,fun i => e3 i ▸ h i 3⟩
  · intro h i a
    fin_cases a
    · exact (e0 i).symm ▸ (h.1 i).1
    · exact (e1 i).symm ▸ (h.1 i).2.1
    · exact (e2 i).symm ▸ (h.1 i).2.2
    · exact (e3 i).symm ▸ h.2 i

theorem hlColorCoefficientComplexEquivalence {n : ℕ} (G : HlSimpleGraph n) :
    hlQuadFeasible (fun (k : Fin n × Fin 4) => hlColorCoefficient (R:=ℂ) G k.1 k.2) ↔
    hlThreeColorable G := by
  rw [←hlProveColorEncoding n G]
  constructor
  · rintro ⟨u,hu,h⟩
    let x : Fin n → ℂ := fun i => u (hlColorXIndex i)
    let y : Fin n → ℂ := fun i => u (hlColorYIndex i)
    let z : ℂ := u (hlColorZIndex n)
    have hPacked : hlColorPacked x y z=u := by
      funext i
      rcases i with i|i
      · rfl
      · rcases i with i|i
        · rfl
        · cases i
          rfl
    exact ⟨x,y,z,(hlColorPackedNonzero x y z).mp (hPacked.symm ▸ hu),
      (hlColorCoefficientsExact G x y z).mp (fun i a => hPacked.symm ▸ h (i,a))⟩
  · rintro ⟨x,y,z,h,hp⟩
    exact ⟨hlColorPacked x y z,(hlColorPackedNonzero x y z).mpr h,
      fun k => (hlColorCoefficientsExact G x y z).mpr hp k.1 k.2⟩

lemma hlColorCoefficientMatrixCount (n : ℕ) :
    Fintype.card (Fin n × Fin 4)=4*n ∧ Fintype.card (HlColorCoordinates n)=2*n+1 := by
  simp only [HlColorCoordinates,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,Fintype.card_unit]
  omega

def hlColorBothCoordinateGap : Prop :=
  ∀ a b : Fin 3, a≠b →
    (3/2:ℝ)≤|(hlColorValue a).re-(hlColorValue b).re| ∧
    (3/2:ℝ)≤|(hlColorValue a).im-(hlColorValue b).im|

theorem hlRefuteColorBothCoordinateGap : ¬hlColorBothCoordinateGap := by
  intro h
  have he := (h 1 2 (by decide)).1
  norm_num [hlColorValue] at he

theorem hlColorCoordinateGap (a b : Fin 3) (h : a≠b) :
    (3/2:ℝ)≤|(hlColorValue a).re-(hlColorValue b).re| ∨
    (3/2:ℝ)≤|(hlColorValue a).im-(hlColorValue b).im| := by
  have hS : (3/2:ℝ)<Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)]
  fin_cases a <;> fin_cases b <;> try exact False.elim (h rfl)
  all_goals norm_num [hlColorValue,Fin.isValue]
  · rw [show Real.sqrt 3/2-(-Real.sqrt 3/2)=Real.sqrt 3 by ring,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    first | exact hS.le | exact Or.inl hS
  · rw [show -Real.sqrt 3/2-Real.sqrt 3/2= -Real.sqrt 3 by ring,abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    first | exact hS.le | exact Or.inl hS

theorem hlColorRecoveryUnique (R I : ℝ) (a b : Fin 3)
    (h₁ : |R-(hlColorValue a).re|<3/4) (h₂ : |I-(hlColorValue a).im|<3/4)
    (h₃ : |R-(hlColorValue b).re|<3/4) (h₄ : |I-(hlColorValue b).im|<3/4) : a=b := by
  by_contra h
  rcases hlColorCoordinateGap a b h with hr|hi
  · have e := abs_sub_le (hlColorValue a).re R (hlColorValue b).re
    rw [abs_sub_comm (hlColorValue a).re R] at e
    linarith
  · have e := abs_sub_le (hlColorValue a).im I (hlColorValue b).im
    rw [abs_sub_comm (hlColorValue a).im I] at e
    linarith

noncomputable def hlColorCoordinateEquiv (n : ℕ) : HlColorCoordinates n ≃ Fin (2*n+1) :=
  Fintype.equivFinOfCardEq (hlColorCoefficientMatrixCount n).2

abbrev HlColorMinorPair (n : ℕ) := HlNesterovPairs (2*n+1)
abbrev HlColorSlice (n : ℕ) := HlColorMinorPair n ⊕ (Fin n × Fin 4)

noncomputable def hlColorMinorTensor {R : Type} [CommRing R] {n : ℕ} (G : HlSimpleGraph n) :
    HlColorSlice n → HlColorCoordinates n → HlColorCoordinates n → R :=
  let f := (hlColorCoordinateEquiv n).symm
  Sum.elim (fun p => hlMatrixUnit (f p.val.1) (f p.val.2)-hlMatrixUnit (f p.val.2) (f p.val.1))
    (fun k => hlColorCoefficient G k.1 k.2)

lemma hlColorSliceCount (n : ℕ) : Fintype.card (HlColorSlice n)=n*(2*n+5) := by
  simp only [HlColorSlice,HlColorMinorPair,Fintype.card_sum,hlNesterovPairCount,
    (hlColorCoefficientMatrixCount n).1]
  have h0 : 2*n+1-1=2*n := by omega
  rw [h0,show (2*n+1)*(2*n) = 2*((2*n+1)*n) by ring]
  rw [Nat.mul_div_cancel_left _ (by decide : 0<2)]
  ring

def hlColorMatrixBilin {R ι : Type} [CommRing R] [Fintype ι] (A : ι → ι → R) (v w : ι → R) : R :=
  ∑ i, ∑ j, A i j*v i*w j

lemma hlColorBilinUnit {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (v w : ι → R) (i j : ι) : hlColorMatrixBilin (hlMatrixUnit i j) v w=v i*w j := by
  unfold hlColorMatrixBilin hlMatrixUnit
  simp only [ite_mul,zero_mul,one_mul,ite_and,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,Finset.sum_ite_irrel,Finset.sum_const_zero]

lemma hlColorBilinSub {R ι : Type} [CommRing R] [Fintype ι]
    (A B : ι → ι → R) (v w : ι → R) :
    hlColorMatrixBilin (A-B) v w=hlColorMatrixBilin A v w-hlColorMatrixBilin B v w := by
  simp [hlColorMatrixBilin,sub_mul,Finset.sum_sub_distrib]

lemma hlColorBilinScale {R ι : Type} [CommRing R] [Fintype ι]
    (A : ι → ι → R) (v w : ι → R) (t : R) :
    hlColorMatrixBilin A (fun i => t*v i) w=t*hlColorMatrixBilin A v w := by
  simp only [hlColorMatrixBilin,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma hlColorMinorsProportional {n : ℕ}
    (v w : HlColorCoordinates n → ℂ) (hv : v≠0) (hw : w≠0)
    (h : ∀ i j : HlColorCoordinates n, v i*w j=v j*w i) :
    ∃ c : ℂ, c≠0 ∧ v=(fun i => c*w i) := by
  have hNZ : ∃ q, w q≠0 := by
    by_contra! h
    exact hw (funext h)
  obtain ⟨q,hq⟩ := hNZ
  let c := v q/w q
  have hc : c*w q=v q := div_mul_cancel₀ _ hq
  have hvw : v=fun i => c*w i := by
    funext i
    apply mul_right_cancel₀ hq
    calc
      v i*w q = v q*w i := h i q
      _ = (c*w i)*w q := by rw [←hc]; ring
  refine ⟨c,?_,hvw⟩
  intro e
  apply hv
  rw [hvw]
  funext i
  simp [e]

lemma hlColorMinorEquations {n : ℕ} (G : HlSimpleGraph n)
    (v w : HlColorCoordinates n → ℂ) :
    (∀ p : HlColorMinorPair n, hlColorMatrixBilin (hlColorMinorTensor G (.inl p)) v w=0) ↔
      ∀ i j : HlColorCoordinates n, v i*w j=v j*w i := by
  let f := hlColorCoordinateEquiv n
  have hEq (p : HlColorMinorPair n) :
      hlColorMatrixBilin (hlColorMinorTensor G (.inl p)) v w =
        v (f.symm p.val.1)*w (f.symm p.val.2)-v (f.symm p.val.2)*w (f.symm p.val.1) := by
    simp [hlColorMinorTensor,f,hlColorBilinSub,hlColorBilinUnit]
  constructor
  · intro hp i j
    rcases lt_trichotomy (f i) (f j) with e|e|e
    · have hh := hp ⟨(f i,f j),e⟩
      simpa [hEq,sub_eq_zero] using hh
    · rw [f.injective e]
    · have hh := hp ⟨(f j,f i),e⟩
      have eq : v j*w i=v i*w j := by simpa [hEq,sub_eq_zero] using hh
      exact eq.symm
  · intro h p
    exact (hEq p).trans (sub_eq_zero.mpr (h _ _))

lemma hlColorMinorFreeMode {n : ℕ} (hn : 0<n)
    (A : HlColorSlice n → HlColorCoordinates n → HlColorCoordinates n → ℂ)
    (v w : HlColorCoordinates n → ℂ)
    (h : ∀ a, hlColorMatrixBilin (A a) v w=0) :
    ∃ u : HlColorSlice n → ℂ, u≠0 ∧ hlTriSlices A u v w := by
  let L : (HlColorSlice n → ℂ) →ₗ[ℂ] ((HlColorCoordinates n ⊕ HlColorCoordinates n) → ℂ) :=
    { toFun := fun u => Sum.elim (fun j => ∑ i, ∑ k, A i j k*u i*w k)
        (fun k => ∑ i, ∑ j, A i j k*u i*v j)
      map_add' := by
        intro x y
        funext q
        rcases q with q|q <;> simp [mul_add,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro t x
        funext q
        rcases q with q|q <;> simp only [Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,smul_eq_mul,
          RingHom.id_apply,Finset.mul_sum] <;>
          apply Finset.sum_congr rfl <;> intro i _ <;>
          apply Finset.sum_congr rfl <;> intro j _ <;> ring }
  have hr : Module.finrank ℂ ((HlColorCoordinates n ⊕ HlColorCoordinates n) → ℂ) <
      Module.finrank ℂ (HlColorSlice n → ℂ) := by
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_sum,
      (hlColorCoefficientMatrixCount n).2,hlColorSliceCount]
    nlinarith
  obtain ⟨u,hu,hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=L) hr)
  have huL := LinearMap.mem_ker.mp hu
  exact ⟨u,hu0,⟨h,fun j => congrFun huL (.inl j),fun k => congrFun huL (.inr k)⟩⟩

theorem hlColorBilinearTensorEquivalence {n : ℕ} (hn : 0<n) (G : HlSimpleGraph n) :
    hlTriFeasible (hlColorMinorTensor (R:=ℂ) G) ↔ hlThreeColorable G := by
  let A := hlColorMinorTensor (R:=ℂ) G
  rw [←hlColorCoefficientComplexEquivalence G]
  constructor
  · rintro ⟨u,v,w,hu,hv,hw,h⟩
    obtain ⟨c,hc,he⟩ := hlColorMinorsProportional v w hv hw
      ((hlColorMinorEquations G v w).mp (fun p => h.1 (.inl p)))
    refine ⟨w,hw,fun a => ?_⟩
    have h' := h.1 (.inr a)
    change hlColorMatrixBilin (hlColorCoefficient G a.1 a.2) v w=0 at h'
    rw [he,hlColorBilinScale] at h'
    exact ((mul_eq_zero.mp h').resolve_left hc)
  · rintro ⟨v,hv,h⟩
    have hRows (a : HlColorSlice n) : hlColorMatrixBilin (A a) v v=0 := by
      rcases a with a|a
      · exact (hlColorMinorEquations G v v).mpr (fun i j => mul_comm _ _) a
      · exact h a
    obtain ⟨u,hu,hs⟩ := hlColorMinorFreeMode hn A v v hRows
    exact ⟨u,v,v,hu,hv,hv,hs⟩
def hlGaussianVecBits (xs : List (ℚ × ℚ)) : HlBits :=
  hlBitPrefix (hlEncodeNatural xs.length) ++ xs.flatMap (fun (a,b) => hlEncodeRat a++hlEncodeRat b)

def hlGaussianTripleVecBits (xs : List (ℚ × ℚ) × List (ℚ × ℚ) × List (ℚ × ℚ)) : HlBits :=
  hlBitPrefix (hlGaussianVecBits xs.1) ++ hlBitPrefix (hlGaussianVecBits xs.2.1) ++
    hlGaussianVecBits xs.2.2

def hlComplexRat (ab : ℚ × ℚ) : ℂ := ⟨ab.1,ab.2⟩

def hlListRatioApprox {F : Type} [Field F] [Norm F] {n : ℕ} (errorBound : ℝ)
    (embed : ℚ × ℚ → F) (x : Fin n → F) (z : List (ℚ × ℚ)) : Prop :=
  ∃ h : z.length=n,
    let y : Fin n → F := fun i => embed (z.get ⟨i.val,h.symm ▸ i.isLt⟩)
    y≠0 ∧ ∀ i j, x j≠0 → y j≠0 ∧ ‖y i/y j-x i/x j‖<errorBound

def hlTripleApprox {F : Type} [Field F] [Norm F] (embed : ℚ×ℚ → F) (errorBound : ℝ) : Prop :=
  ∃ f : HlBits → List (ℚ × ℚ) × List (ℚ × ℚ) × List (ℚ × ℚ),
    Nonempty (Turing.TM2ComputableInPolyTime id hlGaussianTripleVecBits f) ∧
    ∀ n m l : ℕ, ∀ A : Fin n → Fin m → Fin l → ℚ,
      let T : Fin n → Fin m → Fin l → F := fun i j k => (A i j k:F)
      let out := f (hlRationalTensorBits A)
      hlPrintedSingularValue 1 T 0 →
        ∃ u v w, hlPrintedSingularVectors 1 T 0 u v w ∧
          hlListRatioApprox errorBound embed u out.1 ∧
          hlListRatioApprox errorBound embed v out.2.1 ∧
          hlListRatioApprox errorBound embed w out.2.2

def hlPrintedTripleApproxHardness : Prop :=
  ¬hlPEqualsNP →
    ¬hlTripleApprox (fun x : ℚ×ℚ => (x.1:ℝ)) (3/4) ∧
    ¬hlTripleApprox hlComplexRat (Real.sqrt 3/2)

def hlPrintedTripleApproxNoPTAS : Prop :=
  ¬hlPEqualsNP →
    (¬∀ ε : ℝ, 0<ε → hlTripleApprox (fun x : ℚ×ℚ => (x.1:ℝ)) ε) ∧
    (¬∀ ε : ℝ, 0<ε → hlTripleApprox hlComplexRat ε)

def hlGaussianTensorBits {n m l : ℕ} (A : Fin n → Fin m → Fin l → ℚ × ℚ) : HlBits :=
  hlEncodePair (hlRationalTensorBits (fun i j k => (A i j k).1),
    hlRationalTensorBits (fun i j k => (A i j k).2))

def hlPrintedStableSizeApprox (epsilon : ℝ) : Prop :=
  ∃ f : HlBits → ℕ, Nonempty (Turing.TM2ComputableInPolyTime id hlEncodeNatural f) ∧
    ∀ n : ℕ, 0<n → ∀ E : Finset (Fin n × Fin n),
      (∀ e∈E, e.1<e.2) → ∀ α : ℕ,
      (∃ C : Finset (Fin n), hlNesterovStable E C ∧ C.card=α) →
      (∀ B : Finset (Fin n), hlNesterovStable E B → B.card≤α) →
      ∀ G : HlSimpleGraph n, (∀ i j, G.adjacent i j=true ↔ (i,j)∈E ∨ (j,i)∈E) →
        let k := f (hlGraphBits G)
        k≤α ∧ (α:ℝ)≤(k:ℝ)*(n:ℝ)^(1-epsilon)

def hlPrintedHastadZuckermanHardness : Prop :=
  ∀ epsilon : ℝ, 0<epsilon → (¬hlPEqualsNP → ¬hlPrintedStableSizeApprox epsilon)

noncomputable def hlQuadraticThreshold (a b d : ℚ) : ℝ := (a:ℝ)+(b:ℝ)*Real.sqrt (d:ℝ)

def hlSymmetricTensorThreshold (test : ∀ n : ℕ, (Fin n → Fin n → Fin n → ℚ) → ℝ → Prop) : Set HlBits :=
  {s | ∃ n : ℕ, 0<n ∧ ∃ A : Fin n → Fin n → Fin n → ℚ, ∃ a b d : ℚ,
    hlSymmetricCubic A ∧ 0≤d ∧
    s=hlBitPrefix (hlRationalTensorBits A)++hlEncodeRat a++hlEncodeRat b++hlEncodeRat d ∧
    test n A (hlQuadraticThreshold a b d)}

def hlSymLargestEigenDecision : Set HlBits :=
  hlSymmetricTensorThreshold (fun _ A r =>
    IsGreatest {s | ∃ x, hlEigenvector (fun i j k => (A i j k:ℝ)) s x} r)

def hlSymLargestSingularDecision : Set HlBits :=
  hlSymmetricTensorThreshold (fun _ A r =>
    IsGreatest {s | hlPrintedSingularValue 1 (fun i j k => (A i j k:ℝ)) s} r)

def hlSymSpectralNormDecision : Set HlBits :=
  hlSymmetricTensorThreshold (fun _ A r => hlRationalSpectralNorm A=r)

def hlSymBestRankOneDecision : Set HlBits :=
  hlSymmetricTensorThreshold (fun n A r =>
    IsLeast (hlBanachSymmErrors (fun (idx : Fin 3 → Fin n) => (A (idx 0) (idx 1) (idx 2):ℝ))) r)

def hlPrintedSymmetricDecisionHardness : Prop :=
  hlCookHard hlSymLargestEigenDecision ∧ hlCookHard hlSymLargestSingularDecision ∧
    hlCookHard hlSymSpectralNormDecision ∧ hlCookHard hlSymBestRankOneDecision

def hlIntegralPrimitiveGeomDet (n m l : ℕ) (P : MvPolynomial (Fin n × Fin m × Fin l) ℤ) : Prop :=
  hlGeometricHyperdeterminant n m l (MvPolynomial.map (Int.castRingHom ℂ) P) ∧
    ∀ d : ℕ, (∀ idx, d ∣ (P.coeff idx).natAbs) → d≤1

def hlGaussianHyperdetZero (cube : Bool) : Set HlBits :=
  {s | ∃ n m l : ℕ, ∃ A : Fin n → Fin m → Fin l → ℚ × ℚ,
    0<n ∧ 0<m ∧ 0<l ∧ (cube=true → n=m ∧ m=l) ∧ hlGKZShape n m l ∧
    s=hlGaussianTensorBits A ∧
    (∃ P, hlIntegralPrimitiveGeomDet n m l P ∧
      MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
        (fun (i : Fin n × Fin m × Fin l) => hlComplexRat (A i.1 i.2.1 i.2.2)) P=0)}

noncomputable def hlComplexTensorNorm {n m l : ℕ} (A : Fin n → Fin m → Fin l → ℂ) : ℝ :=
  sSup {r | ∃ (u : Fin n → ℂ) (v : Fin m → ℂ) (w : Fin l → ℂ),
    u≠0 ∧ v≠0 ∧ w≠0 ∧ r=‖hlTri A u v w‖/
      (Real.sqrt (∑ i, ‖u i‖^2)*Real.sqrt (∑ j, ‖v j‖^2)*Real.sqrt (∑ k, ‖w k‖^2))}

def hlGaussianHyperdetDistanceThreshold (cube : Bool) : Set HlBits :=
  {s | ∃ n m l : ℕ, ∃ A : Fin n → Fin m → Fin l → ℚ × ℚ, ∃ r : ℚ,
    0<n ∧ 0<m ∧ 0<l ∧ (cube=true → n=m ∧ m=l) ∧ hlGKZShape n m l ∧
    s=hlEncodePair (hlGaussianTensorBits A,hlEncodeRat r) ∧
      IsLeast {d | ∃ X : Fin n → Fin m → Fin l → ℂ, hlModesStr X ∧
        d=hlComplexTensorNorm (fun i j k => hlComplexRat (A i j k)-X i j k)} (r:ℝ)}

def hlBinaryHyperdetMagnitudeOracle (cube : Bool) (s : HlBits) : Set HlBits :=
  {b | ∃ n m l : ℕ, ∃ A : Fin n → Fin m → Fin l → Bool,
    0<n ∧ 0<m ∧ 0<l ∧ (cube=true → n=m ∧ m=l) ∧ hlGKZShape n m l ∧
    s=hlRationalTensorBits (fun i j k => if A i j k then 1 else 0) ∧
    ∃ P : MvPolynomial (Fin n × Fin m × Fin l) ℤ, hlIntegralPrimitiveGeomDet n m l P ∧
      b=hlEncodeNatural ((MvPolynomial.eval (fun (i : Fin n × Fin m × Fin l) =>
        if A i.1 i.2.1 i.2.2 then 1 else 0) P).natAbs)}

def hlGeometricHyperdetVNPHardness (cube : Bool) : Prop :=
  ∃ n m l : ℕ → ℕ, ∃ family : ∀ d : ℕ, MvPolynomial (Fin (n d) × Fin (m d) × Fin (l d)) ℤ,
    (∀ d, 0<n d ∧ 0<m d ∧ 0<l d ∧ hlGKZShape (n d) (m d) (l d) ∧
      (cube=true → n d=m d ∧ m d=l d) ∧ hlIntegralPrimitiveGeomDet (n d) (m d) (l d) (family d)) ∧
    hlVNPHard (fun d => MvPolynomial.map (Int.castRingHom ℂ) (family d))

def hlPrintedHyperdetDecisionParts : Prop :=
  ∀ cube : Bool, hlCookHard (hlGaussianHyperdetZero cube) ∧
    hlCookHard (hlGaussianHyperdetDistanceThreshold cube) ∧
    hlSharpPHard (hlBinaryHyperdetMagnitudeOracle cube) ∧ hlGeometricHyperdetVNPHardness cube

def hlPrintedRemark94IrrationalInputs : Prop :=
  ∀ v l : ℕ, 1≤l → l≤v →
    (∃ d : ℚ, 0≤d ∧ hlPrintedSymmetricEigenInput l=2*Real.sqrt (d:ℝ)) ∧
      (¬∃ q : ℚ, hlPrintedSymmetricEigenInput l=(q:ℝ))

theorem hlRefutePrintedRemark94IrrationalInputs : ¬hlPrintedRemark94IrrationalInputs := by
  intro h
  exact (h 1 1 le_rfl le_rfl).2 ⟨0,hlPrintedSymmetricEigenInputOne⟩

def hlLargestPrintedEigenValues {n : ℕ} (A : Fin n → Fin n → Fin n → ℚ) : Set ℝ :=
  {r | ∃ x, hlEigenvector (fun i j k => (A i j k:ℝ)) r x}

def hlLargestPrintedSingularValues {n : ℕ} (A : Fin n → Fin n → Fin n → ℚ) : Set ℝ :=
  {r | hlPrintedSingularValue 1 (fun i j k => (A i j k:ℝ)) r}

def hlSymmetricValueFPTAS
    (values : ∀ n : ℕ, (Fin n → Fin n → Fin n → ℚ) → Set ℝ) (maximize : Bool) : Prop :=
  ∃ f : HlBits × ℚ → ℚ,
    Nonempty (Turing.TM2ComputableInPolyTime hlEncodePaddedPrecision hlEncodeRat f) ∧
    ∀ n : ℕ, 0<n → ∀ A : Fin n → Fin n → Fin n → ℚ, hlSymmetricCubic A →
      ∀ e : ℚ, 0<e → e<1 →
        ∃ value : ℝ,
          let result := (f (hlRationalTensorBits A,e):ℝ)
          if maximize then IsGreatest (values n A) value ∧ (1-(e:ℝ))*value≤result ∧ result≤value
          else IsLeast (values n A) value ∧ value≤result ∧ result≤(1+(e:ℝ))*value

def hlPrintedSymmetricEigenNoFPTAS : Prop :=
  ¬hlPEqualsNP → ¬hlSymmetricValueFPTAS (fun _ A => hlLargestPrintedEigenValues A) true

def hlPrintedSymmetricResults : Prop :=
  hlPrintedSymmetricDecisionHardness ∧
    (¬hlPEqualsNP →
      ¬hlSymmetricValueFPTAS (fun _ A => hlLargestPrintedEigenValues A) true ∧
      ¬hlSymmetricValueFPTAS (fun _ A => hlLargestPrintedSingularValues A) true ∧
      ¬hlSymmetricValueFPTAS (fun _ A => {hlRationalSpectralNorm A}) true ∧
      ¬hlSymmetricValueFPTAS (fun n A =>
        hlBanachSymmErrors (fun (idx : Fin 3 → Fin n) => (A (idx 0) (idx 1) (idx 2):ℝ))) false)
lemma hlSingularLinearSupport {n : ℕ} (g u : Fin n → ℝ) (M : ℝ)
    (hu : u∈hlHLZUnit n) (he : hlBanachDot u g=M) (hM : 0≤M)
    (hMax : ∀ v∈hlHLZUnit n, hlBanachDot v g≤M) : ∀ i, g i=M*u i := by
  by_cases hg : g=0
  · have hM0 : M=0 := by
      rw [hg] at he
      simpa [hlBanachDot] using he.symm
    simp [hg,hM0]
  · obtain ⟨c,hc,hcSq,hcUnit,_⟩ := hlBanachNormalizeOne hg
    have hDot : hlBanachDot (c⁻¹ • g) g=c := by
      simp only [hlBanachDot,Pi.smul_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum]
      simp_rw [←pow_two]
      change c⁻¹*hlHLZSq g=c
      rw [←hcSq,pow_two,←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
    have hC : c≤M := hDot ▸ hMax _ hcUnit
    have hgSq : hlHLZSq g≤M^2 := by
      rw [←hcSq]
      exact (sq_le_sq₀ hc.le hM).mpr hC
    have hU : hlHLZSq u=1 := hu
    have hExpand : hlHLZSq (g-M • u)=hlHLZSq g-2*M*hlBanachDot u g+M^2*hlHLZSq u := by
      unfold hlHLZSq hlBanachDot
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
        ←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hd : hlHLZSq (g-M • u)=0 := by
      apply le_antisymm _ (hlHLZSqNonneg _)
      rw [hExpand,he,hU]
      nlinarith
    have hEq : g-M • u=0 := hlHLZSqZero _ hd
    intro i
    exact congrFun (sub_eq_zero.mp hEq) i

lemma hlSingularBasis {n m l : ℕ} (A : Fin n → Fin m → Fin l → ℝ)
    (i : Fin n) (j : Fin m) (k : Fin l) (s : ℝ) :
    hlTri A (Pi.single i s) (Pi.single j 1) (Pi.single k 1)=s*A i j k := by
  unfold hlTri
  simp only [Pi.single_apply,mul_ite,ite_mul,mul_zero,zero_mul,mul_one,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

lemma hlTriSecondContraction {n m l : ℕ} (A : Fin n → Fin m → Fin l → ℝ)
    (u : Fin n → ℝ) (v : Fin m → ℝ) (w : Fin l → ℝ) :
    hlTri A u v w = hlBanachDot v (fun j => ∑ i, ∑ k, A i j k*u i*w k) := by
  have h := hlTriFactorSecond A u v w
  exact h

lemma hlTriThirdContraction {n m l : ℕ} (A : Fin n → Fin m → Fin l → ℝ)
    (u : Fin n → ℝ) (v : Fin m → ℝ) (w : Fin l → ℝ) :
    hlTri A u v w = hlBanachDot w (fun k => ∑ i, ∑ j, A i j k*u i*v j) := by
  exact hlTriFactorThird A u v w

theorem hlPrintedSingularNonzeroReal {n m l : ℕ} (A : Fin n → Fin m → Fin l → ℝ)
    (hA : A≠0) (σ : ℝ) (hσ : σ≠0) : hlPrintedSingularValue 1 A σ := by
  obtain ⟨i,j,k,hijk⟩ : ∃ i j k, A i j k≠0 := by
    by_contra! h
    exact hA (funext fun i => funext fun j => funext fun k => h i j k)
  let S : Set ((Fin n → ℝ) × ((Fin m → ℝ) × (Fin l → ℝ))) :=
    hlHLZUnit n ×ˢ (hlHLZUnit m ×ˢ hlHLZUnit l)
  let F : (Fin n → ℝ) × ((Fin m → ℝ) × (Fin l → ℝ)) → ℝ :=
    fun X => hlTri A X.1 X.2.1 X.2.2
  have hc : IsCompact S :=
    (hlQiSphereCompact 2 (Or.inl rfl)).prod
      ((hlQiSphereCompact 2 (Or.inl rfl)).prod (hlQiSphereCompact 2 (Or.inl rfl)))
  have hF : Continuous F := by
    unfold F hlTri
    fun_prop
  let s : ℝ := if 0<A i j k then 1 else -1
  have hs : s^2=1 := by unfold s; split_ifs <;> norm_num
  have hsP : 0<s*A i j k := by
    unfold s
    split_ifs with hh
    · simpa using hh
    · nlinarith [lt_of_le_of_ne (le_of_not_gt hh) hijk]
  let X : (Fin n → ℝ) × ((Fin m → ℝ) × (Fin l → ℝ)) :=
    (Pi.single i s,Pi.single j 1,Pi.single k 1)
  have hX : X∈S := by
    change hlHLZSq X.1=1 ∧ hlHLZSq X.2.1=1 ∧ hlHLZSq X.2.2=1
    refine ⟨?_,?_,?_⟩ <;>
      simp [X,hlHLZSq,Pi.single_apply,ite_pow,Finset.sum_ite_eq',hs]
  have hNE : S.Nonempty := ⟨X,hX⟩
  obtain ⟨M,hM⟩ := (hc.image hF).exists_isGreatest (hNE.image F)
  obtain ⟨W,hW,rfl⟩ := hM.1
  let u := W.1
  let v := W.2.1
  let w := W.2.2
  let r := F W
  have hr : 0<r := hsP.trans_le ((hlSingularBasis A i j k s) ▸ hM.2 ⟨X,hX,rfl⟩)
  have hu : u∈hlHLZUnit n := hW.1
  have hv : v∈hlHLZUnit m := hW.2.1
  have hw : w∈hlHLZUnit l := hW.2.2
  have hUnit1 (x : Fin n → ℝ) (hx : x∈hlHLZUnit n) :
      hlBanachDot x (fun i => ∑ j, ∑ k, A i j k*v j*w k)≤r := by
    unfold hlBanachDot
    rw [←hlTriFactorFirst]
    exact hM.2 ⟨(x,v,w),⟨hx,hv,hw⟩,rfl⟩
  have hUnit2 (y : Fin m → ℝ) (hy : y∈hlHLZUnit m) :
      hlBanachDot y (fun j => ∑ i, ∑ k, A i j k*u i*w k)≤r := by
    rw [←hlTriSecondContraction]
    exact hM.2 ⟨(u,y,w),⟨hu,hy,hw⟩,rfl⟩
  have hUnit3 (z : Fin l → ℝ) (hz : z∈hlHLZUnit l) :
      hlBanachDot z (fun k => ∑ i, ∑ j, A i j k*u i*v j)≤r := by
    rw [←hlTriThirdContraction]
    exact hM.2 ⟨(u,v,z),⟨hu,hv,hz⟩,rfl⟩
  have hS1 := hlSingularLinearSupport _ u r hu (hlTriFactorFirst A u v w).symm hr.le hUnit1
  have hS2 := hlSingularLinearSupport _ v r hv (hlTriSecondContraction A u v w).symm hr.le hUnit2
  have hS3 := hlSingularLinearSupport _ w r hw (hlTriThirdContraction A u v w).symm hr.le hUnit3
  have hSing : hlPrintedSingularValue 1 A r := by
    refine ⟨u,v,w,hlQiNormNonzero 2 (Or.inl rfl) u hu,hlQiNormNonzero 2 (Or.inl rfl) v hv,
      hlQiNormNonzero 2 (Or.inl rfl) w hw,?_⟩
    simpa only [pow_one] using And.intro hS1 (And.intro hS2 hS3)
  exact (hlPrintedSingularAllNonzeroSame A r σ hr.ne' hσ).mp hSing

theorem hlPrintedSingularNonzeroCriterion {n m l : ℕ} (A : Fin n → Fin m → Fin l → ℝ)
    (σ : ℝ) (hσ : σ≠0) : hlPrintedSingularValue 1 A σ ↔ A≠0 := by
  constructor
  · rintro ⟨u,v,w,hu,_,_,h1,_,_⟩ hA
    apply hu
    funext i
    have h := h1 i
    rw [hA] at h
    simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,pow_one] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hσ
  · exact fun hA => hlPrintedSingularNonzeroReal A hA σ hσ

theorem hlPrintedRealSingularNoGreatest {n m l : ℕ} (A : Fin n → Fin m → Fin l → ℝ)
    (hA : A≠0) (r : ℝ) : ¬IsGreatest {s | hlPrintedSingularValue 1 A s} r := by
  intro h
  have hp : (0:ℝ)<abs r + 1 := by positivity
  have hs := hlPrintedSingularNonzeroReal A hA (abs r + 1) hp.ne'
  have he : abs r + 1≤r := h.2 hs
  linarith [le_abs_self r]

lemma hlPrintedEigenScale {R : Type} [Field R] {n : ℕ}
    {A : Fin n → Fin n → Fin n → R} {lambda : R} {x : Fin n → R}
    (t : R) (ht : t≠0) (h : hlEigenvector A lambda x) :
    hlEigenvector A (t*lambda) (fun i => t*x i) := by
  obtain ⟨hx,hEq⟩ := h
  refine ⟨hlPrintedSingularScaleNonzero t ht x hx,fun k => ?_⟩
  rw [hlPrintedSingularScaleContraction (fun i j => A i j k) x x t,hEq]
  ring

theorem hlPrintedEigenNonzeroSame {R : Type} [Field R] {n : ℕ}
    (A : Fin n → Fin n → Fin n → R) (a b : R) (ha : a≠0) (hb : b≠0) :
    (∃ x, hlEigenvector A a x) ↔ ∃ y, hlEigenvector A b y := by
  have h (r s : R) (hr : r≠0) (hs : s≠0) :
      (∃ x, hlEigenvector A r x) → ∃ y, hlEigenvector A s y := by
    rintro ⟨x,hx⟩
    have he := hlPrintedEigenScale (s/r) (div_ne_zero hs hr) hx
    rw [div_mul_cancel₀ _ hr] at he
    exact ⟨_,he⟩
  exact ⟨h a b ha hb,h b a hb ha⟩

theorem hlPrintedEigenNoGreatest {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ)
    (a : ℝ) (ha : a≠0) (hx : ∃ x, hlEigenvector A a x) (r : ℝ) :
    ¬IsGreatest {s | ∃ x, hlEigenvector A s x} r := by
  intro h
  have hp : (0:ℝ)<abs r+1 := by positivity
  have he := (hlPrintedEigenNonzeroSame A a (abs r+1) ha hp.ne').mp hx
  have hle : abs r+1≤r := h.2 he
  linarith [le_abs_self r]

theorem hlPrintedSymmetricNoGreatestWitness :
    ∃ n : ℕ, ∃ A : Fin n → Fin n → Fin n → ℝ, hlSymmetricCubic A ∧
      ∀ r : ℝ, ¬IsGreatest {s | ∃ x, hlEigenvector A s x} r := by
  let A : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ => 1
  have hr : ∃ x, hlEigenvector A 1 x := by
    refine ⟨fun _ => 1,?_,fun _ => ?_⟩
    · intro he
      have e := congrFun he 0
      norm_num at e
    · norm_num [A,Fin.sum_univ_one]
  exact ⟨1,A,⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩,hlPrintedEigenNoGreatest A 1 one_ne_zero hr⟩

def hlOrderThreeTensor {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ) : HlOrderTensor n 3 :=
  fun i => A (i 0) (i 1) (i 2)

lemma hlOrderThreeSymmetry {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ) (hA : hlSymmetricCubic A) :
    hlOrderSymmetry (hlOrderThreeTensor A) := by
  have hSwap (i j : Fin 3) (idx : Fin 3 → Fin n) :
      hlOrderThreeTensor A (idx ∘ Equiv.swap i j)=hlOrderThreeTensor A idx := by
    fin_cases i <;> fin_cases j <;> norm_num [hlOrderThreeTensor,Function.comp,Equiv.swap_apply_def]
    all_goals
      first
      | exact hA.1 _ _ _
      | exact hA.2 _ _ _
      | exact (hA.1 _ _ _).trans ((hA.2 _ _ _).trans (hA.1 _ _ _))
  intro idx e
  revert idx
  induction e using Equiv.Perm.swap_induction_on with
  | one =>
    intro idx
    rfl
  | swap_mul π i j _ ih =>
    intro idx
    change hlOrderThreeTensor A ((idx ∘ Equiv.swap i j) ∘ π)=_
    exact (ih _).trans (hSwap _ _ _)

def hlThreeIndices (n : ℕ) : (Fin 3 → Fin n) ≃ (Fin n × Fin n × Fin n) where
  toFun := fun f => (f 0,f 1,f 2)
  invFun := fun e => ![e.1,e.2.1,e.2.2]
  left_inv := by
    intro f
    funext i
    fin_cases i <;> simp
  right_inv := by intro p; simp

lemma hlOrderThreeForm {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ) (X : Fin 3 → Fin n → ℝ) :
    hlOrderTensorForm (hlOrderThreeTensor A) X=hlTri A (X 0) (X 1) (X 2) := by
  unfold hlOrderTensorForm hlTri
  calc
    _ = ∑ p : Fin n × Fin n × Fin n, A p.1 p.2.1 p.2.2 * (X 0 p.1 * X 1 p.2.1 * X 2 p.2.2) := by
      apply Fintype.sum_equiv (hlThreeIndices n)
      intro i
      simp [hlOrderThreeTensor,hlThreeIndices,Fin.prod_univ_succ,mul_assoc]
    _ = _ := by rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]

theorem hlPrintedSymmetricNonzeroEigenEverywhere {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ)
    (hA : hlSymmetricCubic A) (h0 : A≠0) (lambda : ℝ) (hl : lambda≠0) :
    ∃ x, hlEigenvector A lambda x := by
  obtain ⟨i,j,k,he⟩ : ∃ i j k, A i j k≠0 := by
    by_contra! h
    exact h0 (funext fun i => funext fun j => funext fun k => h i j k)
  let T := hlOrderThreeTensor A
  obtain ⟨M,u,hu,hM,hMax⟩ :=
    hlBanachAttainedDiagonal (Nat.zero_lt_of_lt i.isLt) (by decide : 0<3) T (hlOrderThreeSymmetry A hA)
  have hUnit (p : Fin n) : (Pi.single p 1 : Fin n → ℝ)∈hlHLZUnit n := by
    simp [hlHLZUnit,hlHLZSq,Pi.single_apply,Finset.sum_ite_eq']
  let X : Fin 3 → Fin n → ℝ := ![Pi.single i 1,Pi.single j 1,Pi.single k 1]
  have hX : ∀ k, X k∈hlHLZUnit n := by
    intro k
    fin_cases k <;> simpa [X] using hUnit _
  have hM0 : 0<M := by
    have h := hMax X hX
    have e : hlOrderTensorForm T X=A i j k := by
      unfold T
      rw [hlOrderThreeForm]
      simpa [X] using hlSingularBasis A i j k 1
    rw [e] at h
    exact (abs_pos.mpr he).trans_le h
  have hV : ∃ v∈hlHLZUnit n, hlOrderTensorForm T (fun _ => v)=M := by
    by_cases h : 0≤hlOrderTensorForm T (fun _ => u)
    · exact ⟨u,hu,(abs_of_nonneg h).symm.trans hM⟩
    · refine ⟨(-1:ℝ) • u,?_,?_⟩
      · change (∑ i, ((-1:ℝ)*u i)^2)=1
        simpa [hlHLZUnit,hlHLZSq] using hu
      · have he' := hlBanachAllScale T (fun _ => u) (fun _ => (-1:ℝ))
        have e : (∏ _ : Fin 3, (-1:ℝ))= -1 := by norm_num [Fin.prod_univ_succ]
        rw [e] at he'
        change hlOrderTensorForm T (fun _ => fun j => (-1:ℝ)*u j)=M
        exact he'.trans ((neg_one_mul _).trans ((abs_of_nonpos (le_of_not_ge h)).symm.trans hM))
  obtain ⟨v,hv,hvM⟩ := hV
  let g : Fin n → ℝ := fun k => ∑ i, ∑ j, A i j k*v i*v j
  have hBound (w : Fin n → ℝ) (hw : w∈hlHLZUnit n) : hlBanachDot w g≤M := by
    let Y : Fin 3 → Fin n → ℝ := ![v,v,w]
    have huY (i : Fin 3) : Y i∈hlHLZUnit n := by
      fin_cases i
      · exact hv
      · exact hv
      · exact hw
    have hEq : hlOrderTensorForm T Y=hlBanachDot w g := by
      unfold T
      rw [hlOrderThreeForm]
      exact hlTriThirdContraction A v v w
    exact (le_abs_self _).trans (hEq ▸ hMax Y huY)
  have hDot : hlBanachDot v g=M := by
    unfold T at hvM
    rw [hlOrderThreeForm] at hvM
    exact (hlTriThirdContraction A v v v).symm.trans hvM
  have hE : ∃ x, hlEigenvector A M x :=
    ⟨v,hlQiNormNonzero 2 (Or.inl rfl) v hv,hlSingularLinearSupport g v M hv hDot hM0.le hBound⟩
  exact (hlPrintedEigenNonzeroSame A M lambda hM0.ne' hl).mp hE

theorem hlPrintedLargestEigenUndefinedOnRationalInput :
    ¬hlSymmetricValueFPTAS (fun _ A => hlLargestPrintedEigenValues A) true := by
  rintro ⟨f,hFPTIME,hf⟩
  let A : Fin 1 → Fin 1 → Fin 1 → ℚ := fun _ _ _ => 1
  let B : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ => 1
  have hB : (fun i j k => (A i j k:ℝ))=B := by funext i j k; simp [A,B]
  have hPos : ∃ x, hlEigenvector B 1 x := by
    refine ⟨fun _ => 1,?_,fun _ => ?_⟩
    · intro he
      have h := congrFun he 0
      norm_num at h
    · norm_num [B,Fin.sum_univ_one]
  obtain ⟨r,hr⟩ := hf 1 (by decide) A ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
    (1/2) (by norm_num) (by norm_num)
  have hMax : IsGreatest (hlLargestPrintedEigenValues A) r := by simpa only [ite_true] using hr.1
  unfold hlLargestPrintedEigenValues at hMax
  rw [hB] at hMax
  exact hlPrintedEigenNoGreatest B 1 one_ne_zero hPos r hMax

theorem hlPrintedLargestSingularUndefinedOnRationalInput :
    ¬hlSymmetricValueFPTAS (fun _ A => hlLargestPrintedSingularValues A) true := by
  rintro ⟨f,hFPTIME,hf⟩
  let A : Fin 1 → Fin 1 → Fin 1 → ℚ := fun _ _ _ => 1
  let B : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ => 1
  have hB : (fun i j k => (A i j k:ℝ))=B := by funext i j k; simp [A,B]
  have hPos : B≠0 := by
    intro he
    have h := congrFun (congrFun (congrFun he 0) 0) 0
    norm_num [B] at h
  obtain ⟨r,hr⟩ := hf 1 (by decide) A ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
    (1/2) (by norm_num) (by norm_num)
  have hMax : IsGreatest (hlLargestPrintedSingularValues A) r := by simpa only [ite_true] using hr.1
  unfold hlLargestPrintedSingularValues at hMax
  rw [hB] at hMax
  exact hlPrintedRealSingularNoGreatest B hPos r hMax

open scoped BigOperators

def hlPrintedCombDetThree {R : Type} [CommRing R] {n : ℕ}
    (A : Fin n → Fin n → Fin n → R) : R :=
  ∑ p : Equiv.Perm (Fin n), ∑ q : Equiv.Perm (Fin n),
    ((Equiv.Perm.sign (p*q):ℤ):R)*(∏ i, A i (p i) (q i))

def hlCombDeltaTensor {R : Type} [CommRing R] {n : ℕ} (i j k : Fin n) : R :=
  if i=j ∧ i=k then 1 else 0

lemma hlPrintedCombDetThreeDiag {R : Type} [CommRing R] (n : ℕ) :
    hlPrintedCombDetThree (hlCombDeltaTensor (R:=R) (n:=n))=1 := by
  classical
  have hzero (p q : Equiv.Perm (Fin n)) (hn : p≠1 ∨ q≠1) :
      (∏ i, hlCombDeltaTensor (R:=R) i (p i) (q i))=0 := by
    obtain ⟨i,hi⟩ : ∃ i, i≠p i ∨ i≠q i := by
      by_contra! h
      rcases hn with hn|hn
      · exact hn (Equiv.ext (fun i => (h i).1.symm))
      · exact hn (Equiv.ext (fun i => (h i).2.symm))
    rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp [hlCombDeltaTensor,show ¬(i=p i ∧ i=q i) from fun h => hi.elim (fun e => e h.1) (fun e => e h.2)]
  unfold hlPrintedCombDetThree
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp [hlCombDeltaTensor]
    · intro q _ hq
      rw [hzero _ q (Or.inr hq),mul_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · intro p _ hp
    apply Finset.sum_eq_zero
    intro q _
    rw [hzero p q (Or.inl hp),mul_zero]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

def hlPrintedOddCombDetZero : Prop :=
  ∀ n : ℕ, ∀ A : Fin n → Fin n → Fin n → ℂ, hlPrintedCombDetThree A=0

theorem hlRefutePrintedOddCombDetZero : ¬hlPrintedOddCombDetZero := by
  intro h
  have h0 := h 2 hlCombDeltaTensor
  rw [hlPrintedCombDetThreeDiag] at h0
  exact one_ne_zero h0

def hlPrintedInverseFeasible : Prop :=
  ∀ n : ℕ, ∀ A : Matrix (Fin n) (Fin n) ℂ, A.det≠0 →
    ∀ X : Matrix (Fin n) (Fin n) ℂ, A*X=1 → X*A=1 → X.det=0

theorem hlRefutePrintedInverseFeasible : ¬hlPrintedInverseFeasible := by
  intro h
  have e : (1:Matrix (Fin 1) (Fin 1) ℂ).det=0 :=
    h 1 1 (by simp) 1 (by simp) (by simp)
  simp at e
def hlPrintedCliqueValueFormula : Prop :=
  ∀ n l : ℕ, 0<n → 0<l → ∀ E : Finset (Fin n × Fin n), (∀ e∈E, e.1<e.2) →
    ∀ ω : ℕ, (∃ C : Finset (Fin n), hlMSClique E C ∧ C.card=ω) →
      (∀ C : Finset (Fin n), hlMSClique E C → C.card≤ω) →
      let r := 1+((ω:ℝ)-l)/((l:ℝ)*ω)
      IsGreatest (hlMSMValues E l) r ∧
        (r=1 ↔ l=ω) ∧ (1<r ↔ l<ω) ∧ (r<1 ↔ ω<l)

theorem hlProvePrintedCliqueValueFormula : hlPrintedCliqueValueFormula := by
  intro n l hn hl E hE ω hω hmax
  dsimp only
  have hl' : (0:ℝ)<l := by exact_mod_cast hl
  have hωPos : 0<ω := by
    obtain ⟨C,hC,hCPos,_⟩ := hlMSLargestClique hn E
    exact hCPos.trans_le (hmax C hC)
  have hω' : (0:ℝ)<ω := by exact_mod_cast hωPos
  have hProd : (0:ℝ)<(l:ℝ)*ω := mul_pos hl' hω'
  obtain ⟨V,hV,hEq⟩ := hlProvePrintedMotzkinStraus n E hn hE ω hω hmax
  obtain ⟨x,hx,hxV⟩ := hV.1
  have hVal : 1/(l:ℝ)+2*V=1+((ω:ℝ)-l)/((l:ℝ)*ω) := by
    rw [←hEq]
    field_simp
    ring
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · refine ⟨x,hx,?_⟩
    change hlMSQuad (fun i j => hlMSAdj E i j+1/(l:ℝ)) x=_
    rw [hlMSQuadAdj E hE x l hx]
    change (∑ e∈E, x e.1*x e.2)=V at hxV
    rw [hxV,hVal]
  · rintro _ ⟨x,hx,rfl⟩
    change hlMSQuad (fun i j => hlMSAdj E i j+1/(l:ℝ)) x≤_
    rw [hlMSQuadAdj E hE x l hx,←hVal]
    linarith [show (∑ e∈E, x e.1*x e.2)≤V from hV.2 ⟨x,hx,rfl⟩]
  · constructor
    · intro e
      have ee : ((ω:ℝ)-l)/((l:ℝ)*ω)=0 := by linarith
      have hz := (div_eq_zero_iff.mp ee).resolve_right hProd.ne'
      exact_mod_cast (sub_eq_zero.mp hz).symm
    · intro e
      subst l
      simp
  · rw [lt_add_iff_pos_right,div_pos_iff_of_pos_right hProd,sub_pos]
    exact_mod_cast (Iff.rfl : l<ω ↔ l<ω)
  · constructor
    · intro h
      have hh : ((ω:ℝ)-l)/((l:ℝ)*ω)<0 := by linarith
      have hh' : (ω:ℝ)-l < 0*(l*ω) := (div_lt_iff₀ hProd).mp hh
      rw [zero_mul,sub_neg] at hh'
      exact_mod_cast hh'
    · intro h
      have h' : (ω:ℝ)<l := by exact_mod_cast h
      have hh := div_neg_of_neg_of_pos (sub_neg.mpr h') hProd
      linarith

abbrev HlCliqueEdge {n : ℕ} (E : Finset (Fin n × Fin n)) := {e : Fin n × Fin n // e∈E}
abbrev HlCliqueSliceIndex {n : ℕ} (E : Finset (Fin n × Fin n)) (l : ℕ) :=
  Fin l ⊕ (HlCliqueEdge E × Fin 2)

noncomputable def hlCliqueOptSlice {n : ℕ} (E : Finset (Fin n × Fin n)) (l : ℕ) :
    HlCliqueSliceIndex E l → Fin n → Fin n → ℝ :=
  Sum.elim (fun _ => hlMSIdentity l) (fun e => hlMSEdgeMatrix e.1.val)

noncomputable def hlCliqueCorrectedScore {n l : ℕ} (E : Finset (Fin n × Fin n))
    (u v : Fin n → ℝ) (w : HlCliqueSliceIndex E l → ℝ) : ℝ :=
  ∑ k, hlHLZBilin (hlCliqueOptSlice E l k) u v*w k

def hlCliqueCorrectedValues {n : ℕ} (E : Finset (Fin n × Fin n)) (l : ℕ) : Set ℝ :=
  {r | ∃ (u v : Fin n → ℝ) (w : HlCliqueSliceIndex E l → ℝ),
    u∈hlHLZUnit n ∧ v∈hlHLZUnit n ∧ (∑ k, (w k)^2)=1 ∧ r=hlCliqueCorrectedScore E u v w}

lemma hlCliqueEdgeSum {n : ℕ} (E : Finset (Fin n × Fin n)) (g : Fin n × Fin n → ℝ) :
    (∑ e : HlCliqueEdge E, g e.val)=∑ e∈E, g e := by
  apply Finset.sum_bij (fun e _ => e.val)
  · exact fun e _ => e.property
  · exact fun e _ d _ h => Subtype.ext h
  · exact fun e he => ⟨⟨e,he⟩,Finset.mem_univ _,rfl⟩
  · exact fun _ _ => rfl

lemma hlCliqueOptSliceSymm {n l : ℕ} (E : Finset (Fin n × Fin n))
    (a : HlCliqueSliceIndex E l) (i j : Fin n) :
    hlCliqueOptSlice E l a i j=hlCliqueOptSlice E l a j i := by
  rcases a with a|a
  · simp [hlCliqueOptSlice,hlMSIdentity,eq_comm]
  · unfold hlCliqueOptSlice
    dsimp [hlMSEdgeMatrix]
    ring

lemma hlCliqueOptDiag {n l : ℕ} (E : Finset (Fin n × Fin n)) (u : Fin n → ℝ) :
    (∑ k : HlCliqueSliceIndex E l, (hlHLZBilin (hlCliqueOptSlice E l k) u u)^2) =
    (∑ _ : Fin l, (hlMSQuad (hlMSIdentity l) u)^2) +
      2*(∑ e∈E, (hlMSQuad (hlMSEdgeMatrix e) u)^2) := by
  rw [Fintype.sum_sum_type]
  simp only [hlCliqueOptSlice,Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type,
    Fin.sum_univ_two,←two_mul,←Finset.mul_sum]
  rw [hlCliqueEdgeSum E (fun e => (hlHLZBilin (hlMSEdgeMatrix e) u u)^2)]
  rfl

lemma hlCliqueBilinBound {n l : ℕ} (E : Finset (Fin n × Fin n))
    (u v : Fin n → ℝ) (hu : u∈hlHLZUnit n) (hv : v∈hlHLZUnit n)
    (M : ℝ) (hM : IsGreatest (hlMSNValues E l) M) :
    (∑ k : HlCliqueSliceIndex E l, (hlHLZBilin (hlCliqueOptSlice E l k) u v)^2)≤M := by
  let e := Fintype.equivFin (HlCliqueSliceIndex E l)
  let A := fun (k : Fin (Fintype.card (HlCliqueSliceIndex E l))) => hlCliqueOptSlice E l (e.symm k)
  have hQ (w : Fin n → ℝ) (hw : w∈hlHLZUnit n) : hlHLZDiagValue A w≤M := by
    have hEq : hlHLZDiagValue A w =
        ∑ k : HlCliqueSliceIndex E l, (hlHLZBilin (hlCliqueOptSlice E l k) w w)^2 := by
      unfold hlHLZDiagValue
      apply Fintype.sum_equiv e.symm
      intro k
      rfl
    rw [hEq,hlCliqueOptDiag]
    exact hM.2 ⟨w,hw,rfl⟩
  have h := hlHLZBilinLeDiag A (fun k i j => hlCliqueOptSliceSymm E (e.symm k) i j) hu hv M hQ
  have hEq : (∑ k, (hlHLZBilin (A k) u v)^2) =
      ∑ k : HlCliqueSliceIndex E l, (hlHLZBilin (hlCliqueOptSlice E l k) u v)^2 := by
    apply Fintype.sum_equiv e.symm
    intro k
    rfl
  exact hEq ▸ h

theorem hlCliqueCorrectedAttains {n l : ℕ} (E : Finset (Fin n × Fin n)) (hl : 0<l)
    (M : ℝ) (hM : IsGreatest (hlMSNValues E l) M) :
    IsGreatest (hlCliqueCorrectedValues E l) (Real.sqrt M) := by
  obtain ⟨u,hu,hUM⟩ := hM.1
  let f := fun k : HlCliqueSliceIndex E l => hlHLZBilin (hlCliqueOptSlice E l k) u u
  have hSum : (∑ k, (f k)^2)=M := (hlCliqueOptDiag E u).trans hUM.symm
  have hl' : (0:ℝ)<l := by exact_mod_cast hl
  have hPlus : 0<M := by
    rw [hUM,hlMSNObjective hl E u hu]
    have hn : 0≤∑ e∈E, (u e.1)^2*(u e.2)^2 :=
      Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith [div_pos zero_lt_one hl']
  let c := Real.sqrt M
  have hc : 0<c := Real.sqrt_pos_of_pos hPlus
  have hc2 : c^2=M := Real.sq_sqrt hPlus.le
  let w := fun k => f k/c
  have hw : (∑ k, (w k)^2)=1 := by
    simp only [w]
    simp_rw [div_pow]
    simp only [div_eq_mul_inv,←Finset.sum_mul,hc2,hSum]
    exact mul_inv_cancel₀ hPlus.ne'
  have hFit : hlCliqueCorrectedScore E u u w=c := by
    unfold hlCliqueCorrectedScore
    change (∑ k, f k*(f k/c))=c
    simp only [div_eq_mul_inv,←mul_assoc,←Finset.sum_mul,←pow_two,hSum,←hc2]
    rw [pow_two,mul_assoc,mul_inv_cancel₀ hc.ne',mul_one]
  refine ⟨⟨u,u,w,hu,hu,hw,hFit.symm⟩,?_⟩
  rintro r ⟨v,w,z,hv,hw,hz,rfl⟩
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k => hlHLZBilin (hlCliqueOptSlice E l k) v w) z
  rw [hz,mul_one] at hCS
  have hBound := hCS.trans (hlCliqueBilinBound E v w hv hw M hM)
  by_cases hN : 0≤hlCliqueCorrectedScore E v w z
  · apply (sq_le_sq₀ hN (Real.sqrt_nonneg _)).mp
    simpa only [Real.sq_sqrt hPlus.le,hlCliqueCorrectedScore] using hBound
  · exact (le_of_not_ge hN).trans (Real.sqrt_nonneg _)
def hlCubicGrammian {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ) : Prop :=
  ∃ r : ℕ, ∃ (w : Fin r → ℝ) (v : Fin r → Fin n → ℝ), (∀ p, 0≤w p) ∧
    ∀ i j k, A i j k=∑ p, w p*v p i*v p j*v p k

def hlCubicPolarVec {n : ℕ} (x y z : Fin n → ℝ) : Fin 7 → Fin n → ℝ :=
  ![x+y+z,x+y,x+z,y+z,x,y,z]

def hlCubicPolarSign : Fin 7 → ℝ := ![1,-1,-1,-1,1,1,1]

lemma hlCubicPolarIdentity {n : ℕ} (x y z : Fin n → ℝ) (i j k : Fin n) :
    (∑ p : Fin 7, hlCubicPolarSign p*(hlCubicPolarVec x y z p i)*
      (hlCubicPolarVec x y z p j)*(hlCubicPolarVec x y z p k)) =
    x i*y j*z k+x i*z j*y k+y i*x j*z k+y i*z j*x k+z i*x j*y k+z i*y j*x k := by
  simp [hlCubicPolarVec,hlCubicPolarSign,Fin.sum_univ_succ]
  ring

lemma hlCubicIndicatorExpand {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ) (i j k : Fin n) :
    (∑ p, ∑ q, ∑ r, A p q r*(Pi.single p 1 : Fin n → ℝ) i*(Pi.single q 1 : Fin n → ℝ) j*(Pi.single r 1 : Fin n → ℝ) k)=A i j k := by
  simp only [Pi.single_apply,mul_ite,ite_mul,mul_zero,zero_mul,mul_one,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_ite_irrel,Finset.sum_const_zero]

lemma hlCubicSymmPermutations {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ)
    (h : hlSymmetricCubic A) (i j k : Fin n) :
    A i k j=A i j k ∧ A j i k=A i j k ∧ A k i j=A i j k ∧ A j k i=A i j k ∧ A k j i=A i j k :=
  ⟨(h.2 i j k).symm,(h.1 i j k).symm,(h.1 k i j).trans (h.2 i k j),
    (h.2 j k i).trans (h.1 j i k),
    (h.1 k j i).trans ((h.2 j k i).trans (h.1 j i k))⟩

lemma hlCubicGrammianFromSigned {n : ℕ} {I : Type} [Fintype I]
    (A : Fin n → Fin n → Fin n → ℝ) (w : I → ℝ) (v : I → Fin n → ℝ)
    (h : ∀ i j k, A i j k=∑ p, w p*v p i*v p j*v p k) : hlCubicGrammian A := by
  classical
  let e := (Fintype.equivFin I).symm
  let v' : I → Fin n → ℝ := fun p => if 0≤w p then v p else -v p
  refine ⟨Fintype.card I,fun p => |w (e p)|,fun p => v' (e p),
    fun _ => abs_nonneg _,fun i j k => ?_⟩
  rw [h]
  apply Fintype.sum_equiv e.symm
  intro p
  simp only [Equiv.apply_symm_apply]
  by_cases he : 0≤w p
  · simp [v',he,abs_of_nonneg he]
  · simp [v',he,abs_of_nonpos (le_of_not_ge he)]

def hlPrintedOddRealGram : Prop :=
  ∀ n : ℕ, ∀ A : Fin n → Fin n → Fin n → ℝ, hlSymmetricCubic A → hlCubicGrammian A

theorem hlProvePrintedOddRealGram : hlPrintedOddRealGram := by
  intro n A hA
  let X (r : Fin n) : Fin n → ℝ := Pi.single r 1
  let weight (p : Fin n × Fin n × Fin n × Fin 7) : ℝ :=
    (A p.1 p.2.1 p.2.2.1/6)*hlCubicPolarSign p.2.2.2
  let vector (p : Fin n × Fin n × Fin n × Fin 7) : Fin n → ℝ :=
    hlCubicPolarVec (X p.1) (X p.2.1) (X p.2.2.1) p.2.2.2
  apply hlCubicGrammianFromSigned A weight vector
  intro i j k
  simp only [Fintype.sum_prod_type,weight,vector]
  have applyPolar (p q r : Fin n) :
      (∑ a : Fin 7, A p q r/6*hlCubicPolarSign a*
        hlCubicPolarVec (X p) (X q) (X r) a i*
        hlCubicPolarVec (X p) (X q) (X r) a j*
        hlCubicPolarVec (X p) (X q) (X r) a k) =
      (A p q r/6)*(X p i*X q j*X r k + X p i*X r j*X q k + X q i*X p j*X r k +
        X q i*X r j*X p k+X r i*X p j*X q k+X r i*X q j*X p k) := by
    rw [←hlCubicPolarIdentity,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp_rw [applyPolar]
  simp only [div_eq_mul_inv,Finset.sum_add_distrib,mul_add]
  have finiteCollapse (i' j' k' : Fin n) :
      (∑ p, ∑ q, ∑ r, A p q r*(6⁻¹:ℝ)*(X p i'*X q j'*X r k')) = A i' j' k'/6 := by
    calc
      _ = (∑ p, ∑ q, ∑ r, A p q r*X p i'*X q j'*X r k')*(6⁻¹:ℝ) := by
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro q _
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ = _ := by rw [show (∑ p, ∑ q, ∑ r, A p q r*X p i'*X q j'*X r k')=A i' j' k' from
        hlCubicIndicatorExpand A i' j' k',div_eq_mul_inv]
  have h2 : (∑ p, ∑ q, ∑ r, A p q r*(6⁻¹:ℝ)*(X p i*X r j*X q k))=A i k j/6 := by
    rw [←finiteCollapse i k j]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro r _
    ring
  have h3 : (∑ p, ∑ q, ∑ r, A p q r*(6⁻¹:ℝ)*(X q i*X p j*X r k))=A j i k/6 := by
    rw [←finiteCollapse j i k]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro r _
    ring
  have h4 : (∑ p, ∑ q, ∑ r, A p q r*(6⁻¹:ℝ)*(X q i*X r j*X p k))=A k i j/6 := by
    rw [←finiteCollapse k i j]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro r _
    ring
  have h5 : (∑ p, ∑ q, ∑ r, A p q r*(6⁻¹:ℝ)*(X r i*X p j*X q k))=A j k i/6 := by
    rw [←finiteCollapse j k i]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro r _
    ring
  have h6 : (∑ p, ∑ q, ∑ r, A p q r*(6⁻¹:ℝ)*(X r i*X q j*X p k))=A k j i/6 := by
    rw [←finiteCollapse k j i]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [h2,h3,h4,h5,h6,finiteCollapse i j k]
  rcases hlCubicSymmPermutations A hA i j k with ⟨s1,s2,s3,s4,s5⟩
  rw [s1,s2,s3,s4,s5]
  ring

open scoped ComplexOrder InnerProductSpace


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

lemma hlMatrixNormUnit (x : E) (h : x≠0) :
    ‖((‖x‖:ℂ)⁻¹ • x : E)‖=1 := by
  have hp := norm_pos_iff.mpr h
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le,inv_mul_cancel₀ hp.ne']

lemma hlMatrixNormRecover (x : E) (h : x≠0) :
    (‖x‖:ℂ) • ((‖x‖:ℂ)⁻¹ • x)=x := by
  have hR : ‖x‖≠0 := (norm_pos_iff.mpr h).ne'
  have hc : (‖x‖:ℂ)≠0 := by exact_mod_cast hR
  rw [smul_smul,mul_inv_cancel₀ hc,one_smul]

lemma hlMatrixNormAttained [Nontrivial E] (B : E →L[ℂ] E) :
    ∃ v : E, ‖v‖=1 ∧ ‖B v‖=‖B‖ := by
  let S : Set E := Metric.sphere 0 1
  let F : E → ℝ := fun x => ‖B x‖
  have hN : S.Nonempty := by
    obtain ⟨x,hx⟩ := exists_ne (0:E)
    exact ⟨_,by simpa [S,Metric.mem_sphere,dist_zero_right] using hlMatrixNormUnit x hx⟩
  letI : ProperSpace E := FiniteDimensional.proper ℂ E
  have hC : IsCompact S := isCompact_sphere _ _
  have hF : Continuous F := B.continuous.norm
  obtain ⟨m,hm⟩ := (hC.image hF).exists_isGreatest (hN.image F)
  obtain ⟨v,hv,hvm⟩ := hm.1
  have hv₁ : ‖v‖=1 := by simpa [S,Metric.mem_sphere,dist_zero_right] using hv
  have hm₀ : 0≤m := hvm ▸ norm_nonneg (B v)
  have hbound : ‖B‖≤m := by
    apply B.opNorm_le_bound hm₀
    intro x
    by_cases hx : x=0
    · simp [hx]
    · let u := ((‖x‖:ℂ)⁻¹ • x : E)
      have hu : ‖u‖=1 := hlMatrixNormUnit x hx
      have huS : u∈S := by simpa [S,Metric.mem_sphere,dist_zero_right] using hu
      have hLe : ‖B u‖≤m := hm.2 ⟨u,huS,rfl⟩
      have he : x=(‖x‖:ℂ) • u := (hlMatrixNormRecover x hx).symm
      calc
        ‖B x‖ = ‖x‖*‖B u‖ := by
          rw [congrArg B he,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
        _ ≤ m*‖x‖ := by
          rw [mul_comm m]
          exact mul_le_mul_of_nonneg_left hLe (norm_nonneg _)
  have hb : ‖B v‖≤‖B‖ := by simpa [hv₁] using B.le_opNorm v
  have e : ‖B v‖=m := hvm
  exact ⟨v,hv₁,le_antisymm hb (e.symm ▸ hbound)⟩

def hlMatrixSingularDistances (A : E ≃L[ℂ] E) : Set ℝ :=
  {c | ∃ X : E →L[ℂ] E, (∃ u : E, u≠0 ∧ X u=0) ∧ c=‖A.toContinuousLinearMap-X‖}

lemma hlMatrixSingularLower (A : E ≃L[ℂ] E) (X : E →L[ℂ] E)
    (u : E) (hu : ‖u‖=1) (hx : X u=0) (hpos : 0<‖A.symm.toContinuousLinearMap‖) :
    ‖A.symm.toContinuousLinearMap‖⁻¹≤‖A.toContinuousLinearMap-X‖ := by
  let B := A.symm.toContinuousLinearMap
  have h1 : ‖u‖≤‖B‖*‖A u‖ := by
    simpa [B] using B.le_opNorm (A u)
  have h2 : ‖A u‖≤‖A.toContinuousLinearMap-X‖ := by
    simpa [hx,hu] using (A.toContinuousLinearMap-X).le_opNorm u
  have h := h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  rw [hu] at h
  rw [←one_div]
  apply (div_le_iff₀ hpos).mpr
  simpa [B,mul_comm] using h

theorem hlProvePrintedMatrixDistanceFormula [Nontrivial E] (A : E ≃L[ℂ] E) :
    IsLeast (hlMatrixSingularDistances A) (‖A.symm.toContinuousLinearMap‖⁻¹) := by
  let B := A.symm.toContinuousLinearMap
  obtain ⟨v,hv,hvB⟩ := hlMatrixNormAttained B
  have hv0 : v≠0 := by intro h; simp [h] at hv
  have hBv : B v≠0 := by
    intro h
    apply hv0
    exact A.symm.injective (h.trans (A.symm.map_zero).symm)
  have hB : 0<‖B‖ := by rw [←hvB]; exact norm_pos_iff.mpr hBv
  let u := ((‖B v‖:ℂ)⁻¹ • B v : E)
  have hu : ‖u‖=1 := hlMatrixNormUnit (B v) hBv
  have hu0 : u≠0 := by intro h; simp [h] at hu
  let x := A u
  have hnormx : ‖x‖=‖B‖⁻¹ := by
    change ‖A ((‖B v‖:ℂ)⁻¹ • B v)‖=_
    rw [A.map_smul,show A (B v)=v from A.apply_symm_apply v,norm_smul,norm_inv,
      Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),hv,mul_one,hvB]
  let R := (innerSL ℂ u).smulRight x
  let X := A.toContinuousLinearMap-R
  have hXu : X u=0 := by
    change A u-(innerSL ℂ u u) • x=0
    rw [innerSL_apply_apply,inner_self_eq_norm_sq_to_K,hu]
    simp [x]
  have hR : ‖R‖≤‖x‖ := by
    apply R.opNorm_le_bound (norm_nonneg x)
    intro z
    change ‖(innerSL ℂ u z) • x‖≤‖x‖*‖z‖
    rw [norm_smul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg x)
    simpa [innerSL_apply_apply,hu] using norm_inner_le_norm u z
  have he : A.toContinuousLinearMap-X=R := by
    dsimp [X]
    abel
  have hEqual : ‖A.toContinuousLinearMap-X‖=‖B‖⁻¹ := by
    apply le_antisymm _ (hlMatrixSingularLower A X u hu hXu hB)
    rw [he,←hnormx]
    exact hR
  refine ⟨⟨X,⟨u,hu0,hXu⟩,hEqual.symm⟩,?_⟩
  rintro r ⟨X',⟨z,hz,hX'z⟩,rfl⟩
  let z' := ((‖z‖:ℂ)⁻¹ • z : E)
  have hUnit : ‖z'‖=1 := hlMatrixNormUnit z hz
  have hz' : X' z'=0 := by simp [z',hX'z]
  exact hlMatrixSingularLower A X' z' hUnit hz' hB

noncomputable def hlMatrixPermExponent {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (Fin n × Fin n) →₀ ℕ :=
  ∑ i, Finsupp.single (i,p i) 1

lemma hlMatrixPermExponentEntry {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    hlMatrixPermExponent p (i,j)=(if p i=j then 1 else 0) := by
  classical
  unfold hlMatrixPermExponent
  simp [Finset.sum_apply',Finsupp.single_apply,Prod.mk.injEq,ite_and,Finset.sum_ite_eq']

lemma hlMatrixPermExponentInj (n : ℕ) :
    Function.Injective (hlMatrixPermExponent (n:=n)) := by
  intro p q e
  apply Equiv.ext
  intro i
  have h := congrFun (congrArg (fun f : (Fin n × Fin n) →₀ ℕ => (f : (Fin n × Fin n) → ℕ)) e) (i,p i)
  change hlMatrixPermExponent p (i,p i)=hlMatrixPermExponent q (i,p i) at h
  rw [hlMatrixPermExponentEntry,hlMatrixPermExponentEntry,if_pos rfl] at h
  split at h
  · rename_i e'
    exact e'.symm
  · omega

noncomputable def hlMatrixPermutationPolynomial (n : ℕ) (w : Equiv.Perm (Fin n) → ℤ) :
    MvPolynomial (Fin n × Fin n) ℤ :=
  ∑ p, MvPolynomial.monomial (hlMatrixPermExponent p) (w p)

lemma hlMatrixPermutationPolynomialView (n : ℕ) (w : Equiv.Perm (Fin n) → ℤ) :
    hlMatrixPermutationPolynomial n w =
      ∑ p, MvPolynomial.C (w p)*(∏ i, MvPolynomial.X (i,p i)) := by
  unfold hlMatrixPermutationPolynomial
  apply Finset.sum_congr rfl
  intro p _
  have h := MvPolynomial.monomial_sum_prod (R:=ℤ)
    (Finset.univ : Finset (Fin n)) (fun i => Finsupp.single (i,p i) 1) (fun _ => (1:ℤ))
  simp only [Finset.prod_const_one] at h
  calc
    _ = MvPolynomial.C (w p)*MvPolynomial.monomial (hlMatrixPermExponent p) 1 := by
      rw [MvPolynomial.C_mul_monomial,mul_one]
    _ = _ := by
      rw [hlMatrixPermExponent,h]
      rfl

lemma hlMatrixPermutationPolySupport (n : ℕ) (w : Equiv.Perm (Fin n) → ℤ)
    (h : ∀ p, w p≠0) :
    (hlMatrixPermutationPolynomial n w).support =
      Finset.univ.image (hlMatrixPermExponent (n:=n)) := by
  classical
  ext e
  rw [MvPolynomial.mem_support_iff,Finset.mem_image]
  simp only [Finset.mem_univ,true_and]
  unfold hlMatrixPermutationPolynomial
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  constructor
  · intro hn
    by_contra! hc
    apply hn
    exact Finset.sum_eq_zero (fun p _ => if_neg (fun e => hc p e))
  · rintro ⟨p,rfl⟩
    rw [Finset.sum_eq_single p]
    · simpa using h p
    · intro q _ hq
      exact if_neg (fun e => hq ((hlMatrixPermExponentInj n) e))
    · intro he
      exact False.elim (he (Finset.mem_univ _))

def hlPrintedMatrixMonomialNumber : Prop :=
  ∀ n : ℕ,
    (hlMatrixPermutationPolynomial n (fun _ => 1)).support.card=n.factorial ∧
    (hlMatrixPermutationPolynomial n (fun p => (Equiv.Perm.sign p:ℤ))).support.card=n.factorial

theorem hlProvePrintedMatrixMonomialNumber : hlPrintedMatrixMonomialNumber := by
  intro n
  constructor
  · rw [hlMatrixPermutationPolySupport n (fun _ => 1) (fun _ => one_ne_zero),
      Finset.card_image_of_injective _ (hlMatrixPermExponentInj n),Finset.card_univ,
      Fintype.card_perm,Fintype.card_fin]
  · rw [hlMatrixPermutationPolySupport n _ (fun _ => Units.ne_zero _),
      Finset.card_image_of_injective _ (hlMatrixPermExponentInj n),Finset.card_univ,
      Fintype.card_perm,Fintype.card_fin]

def hlMatrixTracePair {n : ℕ} (A B : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j*B j i

def hlPrintedMatrixPositivityDual : Prop :=
  ∀ n : ℕ, ∀ A : Fin n → Fin n → ℝ,
    hlMatrixCopositive A ↔ ∀ B : Fin n → Fin n → ℝ,
      hlMatrixCompletelyPositive B → 0≤hlMatrixTracePair A B

theorem hlProvePrintedMatrixPositivityDual : hlPrintedMatrixPositivityDual := by
  intro n A
  constructor
  · intro hA B hB
    obtain ⟨r,W,hn,hW⟩ := hB
    have ex : hlMatrixTracePair A B =
        ∑ p, hlHLZBilin A (fun i => W i p) (fun j => W j p) := by
      unfold hlMatrixTracePair hlHLZBilin
      simp only [hW,Finset.mul_sum]
      calc
        _ = ∑ i, ∑ p, ∑ j, A i j*(W j p*W i p) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = ∑ p, ∑ i, ∑ j, A i j*(W j p*W i p) := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro p _
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
    rw [ex]
    exact Finset.sum_nonneg (fun p _ => hA (fun i => W i p) (fun i => hn i p))
  · intro h y hy
    let B : Fin n → Fin n → ℝ := fun i j => y i*y j
    have hB : hlMatrixCompletelyPositive B := by
      exact ⟨1,(fun i _ => y i),(fun i _ => hy i),fun i j => by simp [B,Fin.sum_univ_one]⟩
    have he : hlMatrixTracePair A B = hlHLZBilin A y y := by
      unfold hlMatrixTracePair hlHLZBilin
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold B
      ring
    exact he ▸ h B hB

open Filter Topology

def hlBilinearLeastSquares {n : ℕ} (A B C : Fin n → Fin n → Fin n → ℚ)
    (alpha beta gamma : Fin n → ℚ) (x y z : Fin n → ℝ) : ℝ :=
  ∑ k, (((∑ i, ∑ j, (A k i j:ℝ)*x i*y j)-(alpha k:ℝ))^2 +
    ((∑ i, ∑ j, (B k i j:ℝ)*y i*z j)-(beta k:ℝ))^2 +
    ((∑ i, ∑ j, (C k i j:ℝ)*z i*x j)-(gamma k:ℝ))^2)

def hlNonattainedBLS (x y z : ℝ) : ℝ :=
  (x*y-1)^2+(y*z-1)^2+(z*x)^2

lemma hlNonattainedBLSPositive (x y z : ℝ) : 0<hlNonattainedBLS x y z := by
  have h0 : 0≤hlNonattainedBLS x y z := by unfold hlNonattainedBLS; positivity
  refine lt_of_le_of_ne h0 ?_
  intro h
  have hxy : x*y=1 := by
    have h' : (x*y-1)^2=0 := by unfold hlNonattainedBLS at h; nlinarith [sq_nonneg (x*y-1),sq_nonneg (y*z-1),sq_nonneg (z*x)]
    have hs : (x*y-1)*(x*y-1)=0 := by simpa [pow_two] using h'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hs).elim id id)
  have hyz : y*z=1 := by
    have h' : (y*z-1)^2=0 := by unfold hlNonattainedBLS at h; nlinarith [sq_nonneg (x*y-1),sq_nonneg (y*z-1),sq_nonneg (z*x)]
    have hs : (y*z-1)*(y*z-1)=0 := by simpa [pow_two] using h'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hs).elim id id)
  have hzx : z*x=0 := by
    have h' : (z*x)^2=0 := by unfold hlNonattainedBLS at h; nlinarith [sq_nonneg (x*y-1),sq_nonneg (y*z-1),sq_nonneg (z*x)]
    have hs : (z*x)*(z*x)=0 := by simpa [pow_two] using h'
    exact (mul_eq_zero.mp hs).elim id id
  rcases mul_eq_zero.mp hzx with hz|hx
  · norm_num [hz] at hyz
  · norm_num [hx] at hxy

lemma hlNonattainedBLSInfZero :
    Tendsto (fun N : ℕ => hlNonattainedBLS (N:ℝ)⁻¹ (N:ℝ) (N:ℝ)⁻¹)
      atTop (𝓝 0) := by
  have hInv : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hP := hInv.pow 4
  simp only [zero_pow (by decide : (4:ℕ)≠0),Pi.pow_apply] at hP
  apply hP.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  unfold hlNonattainedBLS
  rw [inv_mul_cancel₀ hn,mul_inv_cancel₀ hn]
  ring

def hlPrintedBLSMinimumAlwaysExists : Prop :=
  ∀ n : ℕ, ∀ A B C : Fin n → Fin n → Fin n → ℚ,
    ∀ alpha beta gamma : Fin n → ℚ,
      ∃ x y z : Fin n → ℝ, ∀ u v w : Fin n → ℝ,
        hlBilinearLeastSquares A B C alpha beta gamma x y z≤
          hlBilinearLeastSquares A B C alpha beta gamma u v w

theorem hlRefutePrintedBLSMinimumAlwaysExists : ¬hlPrintedBLSMinimumAlwaysExists := by
  intro h
  obtain ⟨x,y,z,hmin⟩ := h 1 (fun _ _ _ => 1) (fun _ _ _ => 1) (fun _ _ _ => 1)
    (fun _ => 1) (fun _ => 1) (fun _ => 0)
  have htest (N : ℕ) : hlNonattainedBLS (x 0) (y 0) (z 0) ≤
      hlNonattainedBLS (N:ℝ)⁻¹ (N:ℝ) (N:ℝ)⁻¹ := by
    simpa [hlBilinearLeastSquares,hlNonattainedBLS,Fin.sum_univ_one] using
      hmin (fun _ => (N:ℝ)⁻¹) (fun _ => (N:ℝ)) (fun _ => (N:ℝ)⁻¹)
  have he := ge_of_tendsto hlNonattainedBLSInfZero (Eventually.of_forall htest)
  exact (hlNonattainedBLSPositive (x 0) (y 0) (z 0)).not_ge he
lemma hlRectTriScale {n m l : ℕ} (A : Fin n → Fin m → Fin l → ℝ)
    (u : Fin n → ℝ) (v : Fin m → ℝ) (w : Fin l → ℝ) (a b c : ℝ) :
    hlTri A (a • u) (b • v) (c • w)=(a*b*c)*hlTri A u v w := by
  unfold hlTri
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma hlRectSpectralNormalize {n m l : ℕ} (A : Fin n → Fin m → Fin l → ℝ)
    {u : Fin n → ℝ} {v : Fin m → ℝ} {w : Fin l → ℝ} (hu : u≠0) (hv : v≠0) (hw : w≠0) :
    ∃ (x : Fin n → ℝ) (y : Fin m → ℝ) (z : Fin l → ℝ),
      x∈hlHLZUnit n ∧ y∈hlHLZUnit m ∧ z∈hlHLZUnit l ∧
      |hlTri A u v w|/(Real.sqrt (hlHLZSq u)*Real.sqrt (hlHLZSq v)*Real.sqrt (hlHLZSq w))=
        |hlTri A x y z| := by
  obtain ⟨a,ha,haS,hx,hax⟩ := hlBanachNormalizeOne hu
  obtain ⟨b,hb,hbS,hy,hby⟩ := hlBanachNormalizeOne hv
  obtain ⟨c,hc,hcS,hz,hcz⟩ := hlBanachNormalizeOne hw
  have hA : Real.sqrt (hlHLZSq u)=a := by rw [←haS,Real.sqrt_sq_eq_abs,abs_of_pos ha]
  have hB : Real.sqrt (hlHLZSq v)=b := by rw [←hbS,Real.sqrt_sq_eq_abs,abs_of_pos hb]
  have hC : Real.sqrt (hlHLZSq w)=c := by rw [←hcS,Real.sqrt_sq_eq_abs,abs_of_pos hc]
  refine ⟨_,_,_,hx,hy,hz,?_⟩
  rw [hA,hB,hC,hlRectTriScale,abs_mul,abs_of_nonneg
    (by positivity : 0≤a⁻¹*b⁻¹*c⁻¹)]
  field_simp

set_option maxHeartbeats 1200000 in
lemma hlRectSpectralAttainment {n m l : ℕ} (A : Fin n → Fin m → Fin l → ℝ)
    (hn : 0<n) (hm : 0<m) (hl : 0<l) :
    ∃ (u : Fin n → ℝ) (v : Fin m → ℝ) (w : Fin l → ℝ),
      u∈hlHLZUnit n ∧ v∈hlHLZUnit m ∧ w∈hlHLZUnit l ∧
      0≤hlNormViaSup A ∧ hlTri A u v w=hlNormViaSup A ∧
      ∀ (x : Fin n → ℝ) (y : Fin m → ℝ) (z : Fin l → ℝ),
        x∈hlHLZUnit n → y∈hlHLZUnit m → z∈hlHLZUnit l → |hlTri A x y z|≤hlNormViaSup A := by
  let S : Set ((Fin n → ℝ) × ((Fin m → ℝ) × (Fin l → ℝ))) :=
    hlHLZUnit n ×ˢ (hlHLZUnit m ×ˢ hlHLZUnit l)
  let F : (Fin n → ℝ) × ((Fin m → ℝ) × (Fin l → ℝ)) → ℝ := fun X => |hlTri A X.1 X.2.1 X.2.2|
  have hUnit (k : ℕ) (hk : 0<k) : (Pi.single ⟨0,hk⟩ 1 : Fin k → ℝ)∈hlHLZUnit k := by
    simp [hlHLZUnit,hlHLZSq,Pi.single_apply,Finset.sum_ite_eq']
  have hC : IsCompact S := (hlQiSphereCompact 2 (Or.inl rfl)).prod
    ((hlQiSphereCompact 2 (Or.inl rfl)).prod (hlQiSphereCompact 2 (Or.inl rfl)))
  have hF : Continuous F := by unfold F hlTri; fun_prop
  have hN : S.Nonempty :=
    ⟨(Pi.single ⟨0,hn⟩ 1,Pi.single ⟨0,hm⟩ 1,Pi.single ⟨0,hl⟩ 1),
      ⟨hUnit n hn,hUnit m hm,hUnit l hl⟩⟩
  obtain ⟨M,hM⟩ := (hC.image hF).exists_isGreatest (hN.image F)
  obtain ⟨W,hW,hFM⟩ := hM.1
  let u := W.1
  let v := W.2.1
  let w := W.2.2
  have hu : u∈hlHLZUnit n := hW.1
  have hv : v∈hlHLZUnit m := hW.2.1
  have hw : w∈hlHLZUnit l := hW.2.2
  have he : |hlTri A u v w|=M := hFM
  have hUpper (x : Fin n → ℝ) (y : Fin m → ℝ) (z : Fin l → ℝ)
      (hx : x∈hlHLZUnit n) (hy : y∈hlHLZUnit m) (hz : z∈hlHLZUnit l) :
      |hlTri A x y z|≤M := hM.2 ⟨(x,y,z),⟨hx,hy,hz⟩,rfl⟩
  have hUnitNorm : hlHLZSq u=1 ∧ hlHLZSq v=1 ∧ hlHLZSq w=1 := ⟨hu,hv,hw⟩
  have hGreatest : IsGreatest
      {p : ℝ | ∃ (x : Fin n → ℝ) (y : Fin m → ℝ) (z : Fin l → ℝ),
        x≠0 ∧ y≠0 ∧ z≠0 ∧
        p=|hlTri A x y z|/(Real.sqrt (hlHLZSq x)*Real.sqrt (hlHLZSq y)*Real.sqrt (hlHLZSq z))}
        M := by
    refine ⟨⟨u,v,w,hlQiNormNonzero 2 (Or.inl rfl) u hu,
      hlQiNormNonzero 2 (Or.inl rfl) v hv,hlQiNormNonzero 2 (Or.inl rfl) w hw,?_⟩,?_⟩
    · simp [hUnitNorm.1,hUnitNorm.2.1,hUnitNorm.2.2,he]
    · rintro r ⟨x,y,z,hx,hy,hz,rfl⟩
      obtain ⟨x',y',z',hx',hy',hz',eq⟩ := hlRectSpectralNormalize A hx hy hz
      rw [eq]
      exact hUpper x' y' z' hx' hy' hz'
  have hSpectral : hlNormViaSup A=M := hGreatest.csSup_eq
  rw [hSpectral]
  have hM0 : 0≤M := he ▸ abs_nonneg _
  by_cases hPos : 0≤hlTri A u v w
  · exact ⟨u,v,w,hu,hv,hw,hM0,(abs_of_nonneg hPos).symm.trans he,hUpper⟩
  · let x : Fin n → ℝ := (-1:ℝ) • u
    have hUx : x∈hlHLZUnit n := by
      change (∑ i, ((-1:ℝ)*u i)^2)=1
      simpa [hlHLZUnit,hlHLZSq] using hu
    have hx : hlTri A x v w=M := by
      have eq := hlRectTriScale A u v w (-1) 1 1
      simp only [one_smul,mul_one] at eq
      change hlTri A ((-1:ℝ) • u) v w=M
      exact eq.trans ((neg_one_mul _).trans ((abs_of_nonpos (le_of_not_ge hPos)).symm.trans he))
    exact ⟨x,v,w,hUx,hv,hw,hM0,hx,hUpper⟩

noncomputable def hlRectRankOneError {n m l : ℕ} (A : Fin n → Fin m → Fin l → ℝ)
    (σ : ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) (w : Fin l → ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ∑ k, (A i j k-σ*(u i*v j*w k))^2)

def hlRectRankOneValues {n m l : ℕ} (A : Fin n → Fin m → Fin l → ℝ) : Set ℝ :=
  {r | ∃ σ : ℝ, 0≤σ ∧ ∃ (u : Fin n → ℝ) (v : Fin m → ℝ) (w : Fin l → ℝ),
    u∈hlHLZUnit n ∧ v∈hlHLZUnit m ∧ w∈hlHLZUnit l ∧ r=hlRectRankOneError A σ u v w}

def hlRectTensorSq {n m l : ℕ} (A : Fin n → Fin m → Fin l → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, (A i j k)^2

lemma hlRectRankOneSquare {n m l : ℕ} (A : Fin n → Fin m → Fin l → ℝ) (σ : ℝ)
    {u : Fin n → ℝ} {v : Fin m → ℝ} {w : Fin l → ℝ}
    (hu : u∈hlHLZUnit n) (hv : v∈hlHLZUnit m) (hw : w∈hlHLZUnit l) :
    (hlRectRankOneError A σ u v w)^2=hlRectTensorSq A-2*σ*hlTri A u v w+σ^2 := by
  have hUnit : hlHLZSq u=1 ∧ hlHLZSq v=1 ∧ hlHLZSq w=1 := ⟨hu,hv,hw⟩
  have hTot : (∑ i, ∑ j, ∑ k, (u i*v j*w k)^2)=1 := by
    simp only [mul_pow,←Finset.mul_sum]
    change (∑ i, ∑ j, (u i)^2*(v j)^2*hlHLZSq w)=1
    rw [hUnit.2.2]
    simp only [mul_one]
    have hsum (i : Fin n) : (∑ j, (u i)^2*(v j)^2)=(u i)^2*hlHLZSq v :=
      (Finset.mul_sum _ _ _).symm
    simp_rw [hsum,hUnit.2.1,mul_one]
    exact hUnit.1
  unfold hlRectRankOneError
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg
    fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have e (i j k) : (A i j k-σ*(u i*v j*w k))^2 =
      (A i j k)^2-2*σ*(A i j k*(u i*v j*w k))+σ^2*(u i*v j*w k)^2 := by ring
  simp only [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    hTot,mul_one,hlRectTensorSq,hlTri]

def hlPrintedBestRectRankOneCoeff : Prop :=
  ∀ n m l : ℕ, 0<n → 0<m → 0<l → ∀ A : Fin n → Fin m → Fin l → ℝ,
    ∃ (u : Fin n → ℝ) (v : Fin m → ℝ) (w : Fin l → ℝ),
    u∈hlHLZUnit n ∧ v∈hlHLZUnit m ∧ w∈hlHLZUnit l ∧
    IsLeast (hlRectRankOneValues A) (hlRectRankOneError A (hlNormViaSup A) u v w)

theorem hlProvePrintedBestRectRankOneCoeff : hlPrintedBestRectRankOneCoeff := by
  intro n m l hn hm hl A
  obtain ⟨u,v,w,hu,hv,hw,hσ,hσEq,hσUpper⟩ := hlRectSpectralAttainment A hn hm hl
  let σ := hlNormViaSup A
  refine ⟨u,v,w,hu,hv,hw,⟨⟨σ,hσ,u,v,w,hu,hv,hw,rfl⟩,?_⟩⟩
  rintro z ⟨t,ht,x,y,z,hx,hy,hz,rfl⟩
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
  change (hlRectRankOneError A σ u v w)^2 ≤ (hlRectRankOneError A t x y z)^2
  rw [hlRectRankOneSquare A σ hu hv hw,hlRectRankOneSquare A t hx hy hz,hσEq]
  have hB : hlTri A x y z≤σ := (le_abs_self _).trans (hσUpper x y z hx hy hz)
  nlinarith [sq_nonneg (t-σ),mul_nonneg ht (sub_nonneg.mpr hB)]
def hlNormalizedColorData {n : ℕ} (G : HlSimpleGraph n) :=
  {p : (Fin n → ℂ) × (Fin n → ℂ) // hlColorPolynomials G p.1 p.2 1}

def hlProperColorData {n : ℕ} (G : HlSimpleGraph n) :=
  {c : Fin n → Fin 3 // hlProperColors G c}

lemma hlNormalizedColorRecovery {n : ℕ} (G : HlSimpleGraph n) (x y : Fin n → ℂ)
    (h : hlColorPolynomials G x y 1) :
    ∃ c : Fin n → Fin 3, hlProperColors G c ∧ (∀ i, hlColorValue (c i)=x i) ∧
      ∀ i, y i=(x i)^2 := by
  classical
  have hY (i : Fin n) : y i=(x i)^2 := by
    have e := (h.1 i).2.1
    simpa [sub_eq_zero] using e
  have hX (i : Fin n) : (x i)^3=1 := by
    have e := (h.1 i).1
    rw [hY i] at e
    rw [show x i^3 = x i*x i^2 by ring]
    simpa [sub_eq_zero] using e
  choose c hc using fun i => hlAllCubeRoots (x i) (hX i)
  refine ⟨c,?_,hc,hY⟩
  intro i j hij he
  have e : x j=x i := (hc j).symm.trans ((congrArg hlColorValue he).symm.trans (hc i))
  let S := Finset.univ.filter (fun j : Fin n => G.adjacent i j=true)
  let T := S.filter (fun j : Fin n => x j=x i)
  have hT : j∈T := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,e⟩
  have hTerm (k : Fin n) : (x i)^2+x i*x k+(x k)^2 = if x k=x i then 3*(x i)^2 else 0 := by
    split
    · rename_i eq
      rw [eq]
      ring
    · rename_i eq
      exact hlDistinctCubeCross (hX i) (hX k) (fun h => eq h.symm)
  have H := h.2 i
  change (∑ k∈S, ((x i)^2+x i*x k+(x k)^2))=0 at H
  rw [Finset.sum_congr rfl (fun k _ => hTerm k),←Finset.sum_filter] at H
  change (∑ _k∈T, 3*(x i)^2)=0 at H
  simp only [Finset.sum_const,nsmul_eq_mul] at H
  have hTN : (T.card:ℂ)≠0 := by exact_mod_cast (Finset.card_pos.mpr ⟨j,hT⟩).ne'
  exact (mul_ne_zero hTN (mul_ne_zero (by norm_num) (pow_ne_zero _ (hlCubeNonzero (hX i))))) H

lemma hlProperToNormalized {n : ℕ} (G : HlSimpleGraph n) (c : Fin n → Fin 3)
    (hc : hlProperColors G c) :
    hlColorPolynomials G (fun i => hlColorValue (c i)) (fun i => (hlColorValue (c i))^2) 1 := by
  let x := fun i => hlColorValue (c i)
  change hlColorPolynomials G x (fun i => (x i)^2) 1
  constructor
  · intro i
    have H := hlColorCubed (c i)
    change (x i)^3=1 at H
    refine ⟨?_,?_,?_⟩
    · calc
        _ = (x i)^3-1 := by ring
        _ = 0 := by rw [H,sub_self]
    · ring
    · calc
        _ = x i-x i*(x i)^3 := by ring
        _ = 0 := by simp [H]
  · intro i
    apply Finset.sum_eq_zero
    intro j hj
    exact hlDistinctCubeCross (hlColorCubed _) (hlColorCubed _)
      (fun h => hc i j (Finset.mem_filter.mp hj).2 (hlColorValueInj h))

noncomputable def hlColorNormalizedBijection {n : ℕ} (G : HlSimpleGraph n) :
    hlNormalizedColorData G ≃ hlProperColorData G where
  toFun p := ⟨(hlNormalizedColorRecovery G p.val.1 p.val.2 p.property).choose,
    (hlNormalizedColorRecovery G p.val.1 p.val.2 p.property).choose_spec.1⟩
  invFun c := ⟨⟨fun i => hlColorValue (c.val i),fun i => (hlColorValue (c.val i))^2⟩,
    hlProperToNormalized G c.val c.property⟩
  left_inv p := by
    let h := hlNormalizedColorRecovery G p.val.1 p.val.2 p.property
    have hX := h.choose_spec.2.1
    have hY := h.choose_spec.2.2
    apply Subtype.ext
    apply Prod.ext
    · exact funext hX
    · funext i
      exact (congrArg (fun x : ℂ => x^2) (hX i)).trans (hY i).symm
  right_inv c := by
    apply Subtype.ext
    funext i
    apply hlColorValueInj
    exact (hlNormalizedColorRecovery G (fun k => hlColorValue (c.val k))
      (fun k => (hlColorValue (c.val k))^2) (hlProperToNormalized G c.val c.property)).choose_spec.2.1 i

theorem hlColorEncodedCountEquality {n : ℕ} (G : HlSimpleGraph n) :
    Nat.card (hlNormalizedColorData G)=Nat.card (hlProperColorData G) :=
  Nat.card_congr (hlColorNormalizedBijection G)
def hlPrintedGraphTensorOutOfGKZ : Prop :=
  ∀ v : ℕ, 0<v → ¬hlGKZShape (v*(2*v+5)) (2*v+1) (2*v+1)

theorem hlProvePrintedGraphTensorOutOfGKZ : hlPrintedGraphTensorOutOfGKZ := by
  intro v hv h
  have h0 : (2*v+1)+(2*v+1)-1=4*v+1 := by omega
  have hL := h.1
  rw [h0] at hL
  nlinarith

theorem hlCubicGKZShapes (n : ℕ) (hn : 0<n) : hlGKZShape n n n := by
  unfold hlGKZShape
  omega

def hlPrintedSymEigenQueriesIncreasing : Prop :=
  ∀ a b : ℕ, 0<a → a<b → hlPrintedSymmetricEigenInput a<hlPrintedSymmetricEigenInput b

theorem hlProvePrintedSymEigenQueriesIncreasing : hlPrintedSymEigenQueriesIncreasing := by
  intro a b ha hab
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast ha.trans hab
  have h' : (a:ℝ)<b := by exact_mod_cast hab
  have hStep : 1/(b:ℝ)<1/(a:ℝ) := by
    apply (div_lt_div_iff₀ hb' ha').mpr
    simpa using h'
  have hx : 0≤(2/3:ℝ)*(1-1/(a:ℝ)) := by
    apply mul_nonneg (by norm_num)
    have h1 : (1:ℝ)≤a := by exact_mod_cast ha
    exact sub_nonneg.mpr ((div_le_iff₀ ha').mpr (by simpa using h1))
  unfold hlPrintedSymmetricEigenInput
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply Real.sqrt_lt_sqrt hx
  nlinarith

def hlPrintedQuarterEpsSuffices : Prop :=
  ∀ N : ℕ, 2≤N → 1/(4*(N:ℝ)^2)≤hlQOneMinusGain N

theorem hlProvePrintedQuarterEpsSuffices : hlPrintedQuarterEpsSuffices := by
  intro N hN
  let t := (N:ℝ)
  have ht : 2≤t := by
    dsimp [t]
    exact_mod_cast hN
  have ht0 : 0<t := by linarith
  have ht1 : 0<t-1 := by linarith
  let x := 1/(t*(t-1))
  let s := Real.sqrt (1+x)
  have hX0 : 0<x := by positivity
  have hX : x≤1 := by
    apply (div_le_iff₀ (by positivity : 0<t*(t-1))).mpr
    have e := mul_nonneg (show 0≤t-2 by linarith) (show 0≤t+1 by linarith)
    nlinarith
  have hsSq : s^2=1+x := Real.sq_sqrt (by linarith)
  have hs0 : 0<s := Real.sqrt_pos_of_pos (by positivity)
  have hs1 : s≤3/2 := by nlinarith
  have hsDen : s*(s+1)≤4 := by nlinarith
  have hsD : 0<s*(s+1) := by positivity
  have hIdent : hlQOneMinusGain N=x/(s*(s+1)) := by
    change 1-s⁻¹=x/(s*(s+1))
    field_simp [hs0.ne']
    nlinarith
  rw [hIdent]
  have hA : 1/(4*t^2)≤x/4 := by
    unfold x
    field_simp [ht0.ne',ht1.ne']
    linarith
  exact hA.trans (div_le_div_of_nonneg_left hX0.le hsD hsDen)

def hlPrintedAlternatingMonomial {M : Type} [Monoid M] (A B : M) (blocks : List (ℕ×ℕ)) : M :=
  (blocks.map fun b => A^b.1*B^b.2).prod

theorem hlPrintedCommutingMonomial {M : Type} [Monoid M] (A B : M)
    (h : Commute A B) (blocks : List (ℕ×ℕ)) :
    hlPrintedAlternatingMonomial A B blocks =
    A^(blocks.map Prod.fst).sum*B^(blocks.map Prod.snd).sum := by
  induction blocks with
  | nil => simp [hlPrintedAlternatingMonomial]
  | cons b blocks ih =>
    unfold hlPrintedAlternatingMonomial at ih ⊢
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    rw [ih,pow_add,pow_add]
    calc
      _ = A^b.1*(B^b.2*A^(blocks.map Prod.fst).sum)*B^(blocks.map Prod.snd).sum := by
        simp only [mul_assoc]
      _ = _ := by
        rw [((h.pow_pow (blocks.map Prod.fst).sum b.2).symm).eq]
        simp only [mul_assoc]

def hlNoncommutingWord {M : Type} [Monoid M] (A B : M) (word : List Bool) : M :=
  (word.map (fun b => if b then B else A)).prod

lemma hlNoncommutingWordAppend {M : Type} [Monoid M] (A B : M) (a b : List Bool) :
    hlNoncommutingWord A B (a++b)=hlNoncommutingWord A B a*hlNoncommutingWord A B b := by
  simp [hlNoncommutingWord,List.map_append,List.prod_append]

lemma hlNoncommutingWordReplicate {M : Type} [Monoid M] (A B : M) (c : Bool) (n : ℕ) :
    hlNoncommutingWord A B (List.replicate n c)=(if c then B else A)^n := by
  induction n with
  | zero => simp [hlNoncommutingWord]
  | succ n ih =>
    cases c <;> simp [hlNoncommutingWord,List.replicate_succ,pow_succ']

theorem hlPrintedAlternatingWordsEquivalent {M : Type} [Monoid M] (A B : M) (target : M) :
    (∃ blocks, hlPrintedAlternatingMonomial A B blocks=target) ↔
      ∃ word, hlNoncommutingWord A B word=target := by
  constructor
  · rintro ⟨blocks,rfl⟩
    induction blocks with
    | nil => exact ⟨[],by simp [hlNoncommutingWord,hlPrintedAlternatingMonomial]⟩
    | cons b blocks ih =>
      obtain ⟨word,hword⟩ := ih
      refine ⟨List.replicate b.1 false++List.replicate b.2 true++word,?_⟩
      rw [hlNoncommutingWordAppend,hlNoncommutingWordAppend,hlNoncommutingWordReplicate,
        hlNoncommutingWordReplicate,hword]
      simp [hlPrintedAlternatingMonomial]
  · rintro ⟨word,rfl⟩
    induction word with
    | nil => exact ⟨[],by simp [hlNoncommutingWord,hlPrintedAlternatingMonomial]⟩
    | cons c word ih =>
      obtain ⟨blocks,hblocks⟩ := ih
      cases c
      · exact ⟨(1,0)::blocks,by simp [hlNoncommutingWord,hlPrintedAlternatingMonomial] at hblocks ⊢; rw [hblocks]⟩
      · exact ⟨(0,1)::blocks,by simp [hlNoncommutingWord,hlPrintedAlternatingMonomial] at hblocks ⊢; rw [hblocks]⟩

theorem hlPrintedUnivariateNilpotence {R : Type} [Semiring R] (a : R) :
    (∃ n : ℕ, a^n=0) ↔ IsNilpotent a := Iff.rfl

theorem hlComplexSingleEntryMatricesCommute (A B : Matrix (Fin 1) (Fin 1) ℂ) : Commute A B := by
  change A*B=B*A
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply,mul_comm]
def hlPrintedSymGraphPairRank {v : ℕ} (a b : Fin v) : ℕ :=
  a.val * v - (a.val+1)*a.val/2 + b.val-a.val

abbrev hlPrintedTriplePermutations (i j k a b c : ℕ) : Prop :=
  (i=a ∧ j=b ∧ k=c) ∨ (i=a ∧ j=c ∧ k=b) ∨ (i=b ∧ j=a ∧ k=c) ∨
    (i=b ∧ j=c ∧ k=a) ∨ (i=c ∧ j=a ∧ k=b) ∨ (i=c ∧ j=b ∧ k=a)

def hlPrintedSymGraphCoefficient {v : ℕ} (E : Finset (Fin v × Fin v))
    (i j k : Fin (v+v*(v-1)/2)) : ℚ :=
  if ∃ a b : Fin v, a<b ∧ (a,b)∉E ∧
      hlPrintedTriplePermutations i.val j.val k.val a.val b.val (v+hlPrintedSymGraphPairRank a b-1)
  then 1 else 0

def hlPrintedOneEdgeGraph : Finset (Fin 3 × Fin 3) := {(0,1)}

theorem hlPrintedOneEdgeGraphAlpha :
    IsGreatest {r : ℕ | ∃ C : Finset (Fin 3),
      hlNesterovStable hlPrintedOneEdgeGraph C ∧ C.card=r} 2 := by
  constructor
  · refine ⟨{0,2},?_,by decide⟩
    intro i hi j hj hij
    fin_cases i <;> fin_cases j <;> simp_all [hlPrintedOneEdgeGraph]
  · intro r hr
    obtain ⟨C,hC,rfl⟩ := hr
    have htop : C.card≤3 := by simpa using Finset.card_le_univ C
    by_contra! hgt
    have hfull : C.card=3 := by omega
    have hCuniv : C=Finset.univ := Finset.eq_univ_of_card C (by simpa using hfull)
    subst C
    exact (hC 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by decide)).1 (by
      simp [hlPrintedOneEdgeGraph])

def hlPrintedOneEdgeQueryVector (i : Fin 6) : ℚ :=
  if i=0 ∨ i=2 ∨ i=4 then 2/3 else 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem hlPrintedOneEdgeQueryEigen :
    ∃ x : Fin 6 → ℝ, hlEigenvector
      (fun (i j k : Fin 6) => (hlPrintedSymGraphCoefficient hlPrintedOneEdgeGraph i j k:ℝ))
      (hlPrintedSymmetricEigenInput 3) x := by
  refine ⟨fun i => (hlPrintedOneEdgeQueryVector i:ℝ),?_,?_⟩
  · intro hz
    have h0 := congrFun hz (0:Fin 6)
    norm_num [hlPrintedOneEdgeQueryVector] at h0
  · intro k
    have hQ : ∀ k : Fin 6,
        (∑ i : Fin 6, ∑ j : Fin 6, hlPrintedSymGraphCoefficient hlPrintedOneEdgeGraph i j k *
          hlPrintedOneEdgeQueryVector i * hlPrintedOneEdgeQueryVector j) =
        (4/3:ℚ)*hlPrintedOneEdgeQueryVector k := by
      intro k
      fin_cases k <;>
        norm_num [Fin.sum_univ_succ, hlPrintedSymGraphCoefficient, hlPrintedSymGraphPairRank,
          hlPrintedOneEdgeGraph, hlPrintedOneEdgeQueryVector, Fin.exists_fin_succ,
          hlPrintedTriplePermutations]
    rw [hlPrintedSymmetricEigenInputThree]
    change (∑ i : Fin 6, ∑ j : Fin 6,
        ((hlPrintedSymGraphCoefficient hlPrintedOneEdgeGraph i j k:ℚ):ℝ) *
          (hlPrintedOneEdgeQueryVector i:ℝ) * (hlPrintedOneEdgeQueryVector j:ℝ)) =
      ((4/3:ℚ):ℝ)*(hlPrintedOneEdgeQueryVector k:ℝ)
    simpa only [Rat.cast_sum, Rat.cast_mul] using congrArg (fun t : ℚ => (t:ℝ)) (hQ k)

def hlPrintedSymmetricTrialRecoversAlpha : Prop :=
  ∀ (v : ℕ) (E : Finset (Fin v × Fin v)) (α : ℕ), 0<v →
    (∀ e∈E, e.1<e.2) →
    IsGreatest {r : ℕ | ∃ C : Finset (Fin v), hlNesterovStable E C ∧ C.card=r} α →
    IsGreatest {l : ℕ | 0<l ∧ l≤v ∧ ∃ x : Fin (v+v*(v-1)/2) → ℝ,
      hlEigenvector (fun i j k => (hlPrintedSymGraphCoefficient E i j k:ℝ))
        (hlPrintedSymmetricEigenInput l) x} α

theorem hlRefutePrintedSymmetricTrialRecoversAlpha : ¬hlPrintedSymmetricTrialRecoversAlpha := by
  intro h
  have hmax := h 3 hlPrintedOneEdgeGraph 2 (by decide) (by
    intro e he
    have : e=(0,1) := by simpa [hlPrintedOneEdgeGraph] using he
    rw [this]
    decide) hlPrintedOneEdgeGraphAlpha
  have hbad := hmax.2 (show 3∈{l : ℕ | 0<l ∧ l≤3 ∧ ∃ x : Fin 6 → ℝ,
      hlEigenvector (fun i j k => (hlPrintedSymGraphCoefficient hlPrintedOneEdgeGraph i j k:ℝ))
        (hlPrintedSymmetricEigenInput l) x} from ⟨by decide,by decide,hlPrintedOneEdgeQueryEigen⟩)
  omega

theorem hlProveLiteralPrintedSymmetricEigenNoFPTAS : hlPrintedSymmetricEigenNoFPTAS :=
  fun _ => hlPrintedLargestEigenUndefinedOnRationalInput

open MeasureTheory

def hlCommutingMatrixCoords {n : ℕ} (A B : Fin n → Fin n → ℂ) : Prop :=
  @Commute (Matrix (Fin n) (Fin n) ℂ) _ A B

def hlPrintedCommutingPairsNull : Prop :=
  ∀ n : ℕ, 0 < n →
    volume {AB : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) |
      hlCommutingMatrixCoords AB.1 AB.2} = 0

theorem hlRefutePrintedCommutingPairsNull : ¬hlPrintedCommutingPairsNull := by
  intro h
  have hzero := h 1 (by decide)
  let s := {AB : (Fin 1 → Fin 1 → ℂ) × (Fin 1 → Fin 1 → ℂ) |
    hlCommutingMatrixCoords AB.1 AB.2}
  have hs : s = Set.univ := by
    ext AB
    let A : Matrix (Fin 1) (Fin 1) ℂ := AB.1
    let B : Matrix (Fin 1) (Fin 1) ℂ := AB.2
    simp only [Set.mem_univ, iff_true]
    change hlCommutingMatrixCoords AB.1 AB.2
    change A * B = B * A
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    simp [Matrix.mul_apply, mul_comm]
  change volume s = 0 at hzero
  rw [hs] at hzero
  have hc : volume (Set.univ : Set ℂ) ≠ 0 := by
    have hcmp := Complex.volume_preserving_equiv_pi.measure_preimage
      (s := (Set.univ : Set (Fin 2 → ℝ))) MeasurableSet.univ
    change volume (Complex.measurableEquivPi ⁻¹' Set.univ) = _ at hcmp
    rw [Set.preimage_univ] at hcmp
    rw [hcmp]
    change Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)) Set.univ ≠ 0
    rw [Measure.pi_univ]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => by simpa [Real.volume_univ])
  have hrow : volume (Set.univ : Set (Fin 1 → ℂ)) ≠ 0 := by
    change Measure.pi (fun _ : Fin 1 => (volume : Measure ℂ)) Set.univ ≠ 0
    rw [Measure.pi_univ]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hc)
  have hmat : volume (Set.univ : Set (Fin 1 → Fin 1 → ℂ)) ≠ 0 := by
    change Measure.pi (fun _ : Fin 1 => (volume : Measure (Fin 1 → ℂ))) Set.univ ≠ 0
    rw [Measure.pi_univ]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hrow)
  rw [Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod] at hzero
  exact mul_ne_zero hmat hmat hzero
def hlPrintedQuarticCopositiveEquivalence : Prop :=
  ∀ n : ℕ, ∀ A : Fin n → Fin n → ℝ, (∀ i j, A i j=A j i) →
    (hlQuarticNonnegative (hlPrintedQuarticTensor A) ↔ hlMatrixCopositive A)

lemma hlPrintedQuarticContraction {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, hlPrintedQuarticTensor A i j k l*x i*x j*x k*x l) =
      hlHLZBilin A (fun i => (x i)^2) (fun i => (x i)^2) := by
  unfold hlHLZBilin
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have inner (k : Fin n) :
      (∑ l, hlPrintedQuarticTensor A i j k l*x i*x j*x k*x l) =
        if i=k then A i j*x i*x j*x k*x j else 0 := by
    by_cases hi : i=k
    · simp [hlPrintedQuarticTensor, hi, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
    · simp [hlPrintedQuarticTensor, hi]
  simp_rw [inner]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem hlProvePrintedQuarticCopositiveEquivalence : hlPrintedQuarticCopositiveEquivalence := by
  intro n A _
  constructor
  · intro h y hy
    have hx := h (fun i => Real.sqrt (y i))
    rw [hlPrintedQuarticContraction] at hx
    have hys (i : Fin n) : (Real.sqrt (y i))^2=y i := Real.sq_sqrt (hy i)
    simpa only [hys] using hx
  · intro h x
    rw [hlPrintedQuarticContraction]
    exact h (fun i => (x i)^2) (fun i => sq_nonneg (x i))

def hlFrobInnerRect {n m l : ℕ} (A B : Fin n → Fin m → Fin l → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, A i j k * B i j k

def hlPrintedFrobInnerIdentities : Prop :=
  ∀ (n m l : ℕ) (A : Fin n → Fin m → Fin l → ℝ),
    hlRectTensorSq A = hlFrobInnerRect A A ∧
      ∀ (x : Fin n → ℝ) (y : Fin m → ℝ) (z : Fin l → ℝ),
        hlFrobInnerRect A (fun i j k => x i*y j*z k)=hlTri A x y z

theorem hlProvePrintedFrobInnerIdentities : hlPrintedFrobInnerIdentities := by
  intro n m l A
  refine ⟨by simp [hlRectTensorSq,hlFrobInnerRect,pow_two],?_⟩
  intro x y z
  unfold hlFrobInnerRect hlTri
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

def hlPrintedCliqueApproxThreshold : Prop :=
  ∀ (v ω l : ℕ) (a : ℝ), 2≤v → 0<l → l<ω → ω≤v →
    (Real.sqrt (1+1/((v:ℝ)*((v:ℝ)-1))))⁻¹ *
      Real.sqrt (1+((ω:ℝ)-(l:ℝ))/((l:ℝ)*(ω:ℝ))) < a → 1<a

theorem hlProvePrintedCliqueApproxThreshold : hlPrintedCliqueApproxThreshold := by
  intro v ω l a hv hl hω hωv ha
  have hv2 : (2:ℝ)≤v := by exact_mod_cast hv
  have hl0 : (0:ℝ)<l := by exact_mod_cast hl
  have hω0 : (0:ℝ)<ω := by exact_mod_cast hl.trans hω
  have hωv' : (ω:ℝ)≤v := by exact_mod_cast hωv
  have hlo : (l:ℝ)+1≤ω := by exact_mod_cast hω
  have hProd : (l:ℝ)*(ω:ℝ)≤((v:ℝ)-1)*(v:ℝ) := by
    apply mul_le_mul (by linarith) hωv' hω0.le (by linarith)
  have hvP : 0<(v:ℝ)*((v:ℝ)-1) := mul_pos (by linarith) (by linarith)
  have hlP : 0<(l:ℝ)*(ω:ℝ) := mul_pos hl0 hω0
  have hmul : 1*((v:ℝ)*((v:ℝ)-1))≤((ω:ℝ)-(l:ℝ))*((v:ℝ)*((v:ℝ)-1)) :=
    mul_le_mul_of_nonneg_right (by linarith) hvP.le
  have hf : 1/((v:ℝ)*((v:ℝ)-1))≤((ω:ℝ)-(l:ℝ))/((l:ℝ)*(ω:ℝ)) := by
    apply (div_le_div_iff₀ hvP hlP).mpr
    linarith
  have hS : Real.sqrt (1+1/((v:ℝ)*((v:ℝ)-1))) ≤
      Real.sqrt (1+((ω:ℝ)-(l:ℝ))/((l:ℝ)*(ω:ℝ))) := Real.sqrt_le_sqrt (by linarith)
  have hSpos : 0 < Real.sqrt (1+1/((v:ℝ)*((v:ℝ)-1))) := Real.sqrt_pos_of_pos (by positivity)
  have hh := mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr hSpos.le)
  simpa only [inv_mul_cancel₀ hSpos.ne'] using hh.trans_lt ha

open scoped BigOperators

def hlPrintedPositiveIntegerEncoding : Prop :=
  ∀ n : ℕ, ∀ S : (Fin n → ℤ) → Prop,
    (∃ x, S x ∧ ∀ i, 0<x i) ↔
      ∃ (x a b c d : Fin n → ℤ), S x ∧ ∀ i, x i=(a i)^2+(b i)^2+(c i)^2+(d i)^2+1

theorem hlProvePrintedPositiveIntegerEncoding : hlPrintedPositiveIntegerEncoding := by
  intro n S
  constructor
  · rintro ⟨x, hS, hx⟩
    have hRep (i : Fin n) : ∃ a b c d : ℤ, x i=a^2+b^2+c^2+d^2+1 := by
      let m := (x i-1).toNat
      have hm : (m:ℤ)=x i-1 := Int.toNat_of_nonneg (by linarith [hx i])
      obtain ⟨a,b,c,d,hs⟩ := Nat.sum_four_squares m
      have hsZ : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2=(m:ℤ) := by exact_mod_cast hs
      exact ⟨a,b,c,d,by linarith⟩
    choose a b c d h using hRep
    exact ⟨x,a,b,c,d,hS,h⟩
  · rintro ⟨x,a,b,c,d,hS,h⟩
    refine ⟨x,hS,fun i => ?_⟩
    rw [h i]
    positivity

def hlPrintedBinomialPolynomial : Prop :=
  ∀ (R : Type) [CommSemiring R], ∀ (n : ℕ) (x y : R),
    (∑ i ∈ Finset.range (n+1), (n.choose i:R)*x^i*y^(n-i))=(x+y)^n

theorem hlProvePrintedBinomialPolynomial : hlPrintedBinomialPolynomial := by
  intro R _ n x y
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro i _
  ring

abbrev HlGraphTensorCoordinate (v : ℕ) := Fin v ⊕ HlNesterovPairs v

def hlGraphVertexPairSlot {v : ℕ} (E : Finset (Fin v × Fin v))
    (i j : Fin v) (p : HlNesterovPairs v) : ℝ :=
  if p.val∉E ∧ ((i=p.val.1 ∧ j=p.val.2) ∨ (i=p.val.2 ∧ j=p.val.1)) then 1 else 0

def hlGraphTensorPairCoordinates {v : ℕ} (E : Finset (Fin v × Fin v)) :
    HlGraphTensorCoordinate v → HlGraphTensorCoordinate v → HlGraphTensorCoordinate v → ℝ
  | .inl i, .inl j, .inr p => hlGraphVertexPairSlot E i j p
  | .inl i, .inr p, .inl j => hlGraphVertexPairSlot E i j p
  | .inr p, .inl i, .inl j => hlGraphVertexPairSlot E i j p
  | _, _, _ => 0

lemma hlGraphOnePairContraction {v : ℕ} (E : Finset (Fin v × Fin v))
    (x : Fin v → ℝ) (p : HlNesterovPairs v) :
    (∑ i, ∑ j, hlGraphVertexPairSlot E i j p * (x i*x j)) = 2*hlNesterovCoefficient E x p := by
  by_cases he : p.val∈E
  · simp [hlGraphVertexPairSlot,hlNesterovCoefficient,he]
  · have hs (i j : Fin v) : hlGraphVertexPairSlot E i j p * (x i*x j) =
        (if i=p.val.1 ∧ j=p.val.2 then x i*x j else 0) +
        (if i=p.val.2 ∧ j=p.val.1 then x i*x j else 0) := by
      by_cases hleft : i=p.val.1 ∧ j=p.val.2
      · have hright : ¬(i=p.val.2 ∧ j=p.val.1) :=
          fun h => p.property.ne (hleft.1.symm.trans h.1)
        simp [hlGraphVertexPairSlot,he,hleft,hright,p.property.ne,Ne.symm p.property.ne]
      · by_cases hright : i=p.val.2 ∧ j=p.val.1 <;>
          simp [hlGraphVertexPairSlot,he,hleft,hright,p.property.ne,Ne.symm p.property.ne]
    have hone (u w : Fin v) :
        (∑ i : Fin v, ∑ j : Fin v, if i=u ∧ j=w then x i*x j else 0) = x u*x w := by
      have hrow (i : Fin v) :
          (∑ j : Fin v, if i=u ∧ j=w then x i*x j else 0) =
            if i=u then x i*x w else 0 := by
        by_cases hi : i=u <;> simp [hi, Finset.sum_ite_eq, Finset.sum_ite_eq']
      simp_rw [hrow]
      simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
    simp_rw [hs,Finset.sum_add_distrib]
    rw [hone,hone]
    simp only [hlNesterovCoefficient,if_neg he]
    ring

lemma hlGraphPairContractionSum {v : ℕ} (E : Finset (Fin v × Fin v))
    (x : Fin v → ℝ) (y : HlNesterovPairs v → ℝ) :
    (∑ p, ∑ i, ∑ j, hlGraphVertexPairSlot E i j p * (x i*x j) * y p) =
      2*hlNesterovForm E x y := by
  unfold hlNesterovForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  calc
    _ = (∑ i, ∑ j, hlGraphVertexPairSlot E i j p * (x i*x j)) * y p := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
    _ = _ := by rw [hlGraphOnePairContraction]; ring

set_option maxHeartbeats 1000000 in
theorem hlPrintedGraphCubicOnPairCoordinates {v : ℕ} (E : Finset (Fin v × Fin v))
    (x : Fin v → ℝ) (y : HlNesterovPairs v → ℝ) :
    hlTri (hlGraphTensorPairCoordinates E) (Sum.elim x y) (Sum.elim x y) (Sum.elim x y) =
      6*hlNesterovForm E x y := by
  unfold hlTri
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    hlGraphTensorPairCoordinates, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    Finset.sum_add_distrib]
  have h₁ : (∑ i, ∑ j, ∑ p, hlGraphVertexPairSlot E i j p * (x i*x j*y p)) =
      2*hlNesterovForm E x y := by
    calc
      _ = ∑ i, ∑ p, ∑ j, hlGraphVertexPairSlot E i j p * (x i*x j*y p) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = ∑ p, ∑ i, ∑ j, hlGraphVertexPairSlot E i j p * (x i*x j*y p) := by
        rw [Finset.sum_comm]
      _ = _ := by simpa only [mul_assoc] using hlGraphPairContractionSum E x y
  have h₂ : (∑ i, ∑ p, ∑ j, hlGraphVertexPairSlot E i j p * (x i*y p*x j)) =
      2*hlNesterovForm E x y := by
    rw [Finset.sum_comm]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hlGraphPairContractionSum E x y
  have h₃ : (∑ p, ∑ i, ∑ j, hlGraphVertexPairSlot E i j p * (y p*x i*x j)) =
      2*hlNesterovForm E x y := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hlGraphPairContractionSum E x y
  rw [h₁,h₂,h₃]
  ring

def hlGraphPrintedCubicValues {v : ℕ} (E : Finset (Fin v × Fin v)) : Set ℝ :=
  {s | ∃ z : HlGraphTensorCoordinate v → ℝ, (∑ i, (z i)^2)=1 ∧
      s=hlTri (hlGraphTensorPairCoordinates E) z z z}

lemma hlGraphPrintedCubicValuesCorrespondence {v : ℕ} (E : Finset (Fin v × Fin v)) (s : ℝ) :
    s∈hlGraphPrintedCubicValues E ↔ ∃ u∈hlNesterovValues E, s=6*u := by
  constructor
  · rintro ⟨z,hz,hs⟩
    let x : Fin v → ℝ := fun i => z (.inl i)
    let y : HlNesterovPairs v → ℝ := fun i => z (.inr i)
    have hz' : Sum.elim x y = z := by ext (i|p) <;> rfl
    refine ⟨hlNesterovForm E x y, ⟨x,y,?_,rfl⟩,?_⟩
    · simpa only [Fintype.sum_sum_type, hlHLZSq, hlNesterovNormY, x, y] using hz
    · rw [hs, ← hz', hlPrintedGraphCubicOnPairCoordinates]
  · rintro ⟨u,⟨x,y,hxy,rfl⟩,rfl⟩
    refine ⟨Sum.elim x y,?_,(hlPrintedGraphCubicOnPairCoordinates E x y).symm⟩
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hlHLZSq, hlNesterovNormY] using hxy

def hlPrintedGraphCubicMaximum : Prop :=
  ∀ (v : ℕ) (E : Finset (Fin v × Fin v)), 0<v → (∀ e∈E, e.1<e.2) →
    ∀ α : ℕ, (∃ C : Finset (Fin v), hlNesterovStable E C ∧ C.card=α) →
    (∀ B : Finset (Fin v), hlNesterovStable E B → B.card≤α) →
    IsGreatest (hlGraphPrintedCubicValues E) (hlPrintedSymmetricEigenInput α)

theorem hlProvePrintedGraphCubicMaximum : hlPrintedGraphCubicMaximum := by
  intro v E hv hE α hα hMax
  obtain ⟨r,hr,hRel⟩ := hlProvePrintedNesterov v E hv hE α hα hMax
  have hs : Real.sqrt (2/3:ℝ)*Real.sqrt (3/2:ℝ)=1 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤2/3)]
    norm_num
  have hLambda : hlPrintedSymmetricEigenInput α=6*r := by
    unfold hlPrintedSymmetricEigenInput
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2/3), hRel]
    calc
      _ = 6*(Real.sqrt (2/3:ℝ)*Real.sqrt (3/2:ℝ))*r := by ring
      _ = 6*r := by rw [hs,mul_one]
  rw [hLambda]
  constructor
  · exact (hlGraphPrintedCubicValuesCorrespondence E _).mpr ⟨r,hr.1,rfl⟩
  · intro s hS
    obtain ⟨u,hu,rfl⟩ := (hlGraphPrintedCubicValuesCorrespondence E _).mp hS
    exact mul_le_mul_of_nonneg_left (hr.2 hu) (by norm_num)

def hlMatrixRightContract {m n : ℕ} (A : Fin m → Fin n → ℝ) (y : Fin n → ℝ) : Fin m → ℝ :=
  fun i => ∑ j, A i j * y j

def hlMatrixLeftContract {m n : ℕ} (A : Fin m → Fin n → ℝ) (x : Fin m → ℝ) : Fin n → ℝ :=
  fun j => ∑ i, A i j * x i

lemma hlMatrixMatchingProducts {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    hlBanachDot x (hlMatrixRightContract A y) = hlBanachDot y (hlMatrixLeftContract A x) := by
  unfold hlBanachDot hlMatrixRightContract hlMatrixLeftContract
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma hlDotScalarProjection {n : ℕ} (x z : Fin n → ℝ) (σ : ℝ)
    (hx : x∈hlHLZUnit n) (hσ : hlBanachDot x z=σ) :
    (∀ h : Fin n → ℝ, hlBanachDot x h=0 → hlBanachDot h z=0) ↔
      (∀ i, z i=σ*x i) := by
  have hx' : hlHLZSq x=1 := hx
  constructor
  · intro horth
    let w : Fin n → ℝ := fun i => z i-σ*x i
    have hxw : hlBanachDot x w=0 := by
      have hExpand : hlBanachDot x w=hlBanachDot x z-σ*hlHLZSq x := by
        unfold hlBanachDot hlHLZSq
        rw [Finset.mul_sum,←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [w]
        ring
      rw [hExpand,hσ,hx']
      ring
    have hwz := horth w hxw
    have hww : hlHLZSq w=hlBanachDot w z-σ*hlBanachDot x w := by
      unfold hlHLZSq hlBanachDot
      rw [Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [w]
      ring
    have hw : w=0 := hlHLZSqZero w (by rw [hww,hwz,hxw]; ring)
    intro i
    have hi := congrFun hw i
    exact sub_eq_zero.mp hi
  · intro hEq w hw
    have hz : hlBanachDot w z=σ*hlBanachDot x w := by
      unfold hlBanachDot
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hEq i]
      ring
    rw [hz,hw,mul_zero]

def hlPrintedMatrixFirstVariation : Prop :=
  ∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) (σ : ℝ),
    u∈hlHLZUnit m → v∈hlHLZUnit n → hlBanachDot u (hlMatrixRightContract A v)=σ →
    ((∀ (h : Fin m → ℝ) (k : Fin n → ℝ), hlBanachDot u h=0 → hlBanachDot v k=0 →
      hlBanachDot h (hlMatrixRightContract A v)+hlBanachDot k (hlMatrixLeftContract A u)=0) ↔
    ((∀ i, hlMatrixRightContract A v i=σ*u i) ∧ (∀ j, hlMatrixLeftContract A u j=σ*v j)))

theorem hlProvePrintedMatrixFirstVariation : hlPrintedMatrixFirstVariation := by
  intro m n A u v σ hu hv hσ
  have hσ' := (hlMatrixMatchingProducts A u v).symm.trans hσ
  rw [← hlDotScalarProjection u _ σ hu hσ, ← hlDotScalarProjection v _ σ hv hσ']
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro p hp
      have hh := h p 0 hp (by simp [hlBanachDot])
      simpa [hlBanachDot] using hh
    · intro q hq
      have hh := h 0 q (by simp [hlBanachDot]) hq
      simpa [hlBanachDot] using hh
  · rintro ⟨hL,hR⟩ p q hp hq
    rw [hL p hp,hR q hq,zero_add]

def hlPrintedAllRealCubicIndefinite : Prop :=
  ∀ (n : ℕ) (T : HlOrderTensor n 3), 0<n → hlOrderSymmetry T →
    (∃ x : Fin n → ℝ, 0 < hlOrderTensorForm T (fun _ => x)) ∧
    (∃ y : Fin n → ℝ, hlOrderTensorForm T (fun _ => y) < 0)

theorem hlRefutePrintedAllRealCubicIndefinite : ¬hlPrintedAllRealCubicIndefinite := by
  intro h
  have hSym : hlOrderSymmetry (fun _ : Fin 3 → Fin 1 => (0:ℝ)) := by
    intro _ _
    rfl
  obtain ⟨⟨x,hx⟩,_⟩ := h 1 _ (by decide) hSym
  simp [hlOrderTensorForm] at hx

def hlTensorGramSum {n d : ℕ} (B : HlOrderTensor n d) : Prop :=
  ∃ (r : ℕ) (w : Fin r → Fin n → ℝ),
    ∀ idx, B idx = ∑ j, ∏ k, w j (idx k)

def hlTensorPairing {n d : ℕ} (A B : HlOrderTensor n d) : ℝ :=
  ∑ idx, A idx * B idx

def hlPrintedGramConeDualPoints : Prop :=
  ∀ (n d : ℕ) (A : HlOrderTensor n d), hlOrderSymmetry A →
    ((∀ x : Fin n → ℝ, 0≤hlOrderTensorForm A (fun _ => x)) ↔
      (∀ B : HlOrderTensor n d, hlOrderSymmetry B → hlTensorGramSum B → 0≤hlTensorPairing A B))

theorem hlProvePrintedGramConeDualPoints : hlPrintedGramConeDualPoints := by
  intro n d A _
  constructor
  · intro ha B _ hB
    obtain ⟨r,w,hw⟩ := hB
    unfold hlTensorPairing
    simp_rw [hw,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_nonneg fun j _ => ha (w j)
  · intro h x
    let B : HlOrderTensor n d := fun idx => ∏ k, x (idx k)
    have hSym : hlOrderSymmetry B := by
      intro idx σ
      exact Equiv.prod_comp σ (fun i => x (idx i))
    have hB : hlTensorGramSum B := ⟨1,fun _ => x,fun idx => by simp [B,Fin.sum_univ_one]⟩
    exact h B hSym hB

def hlPrintedEvenOrderNonnegativeNotGram : Prop :=
  ∀ d : ℕ, 2<d → Even d →
    ∃ f : ℝ → ℝ → ℝ, (∀ x y, f x y=x^(d-2)*y^2) ∧
      (∀ x y, 0≤f x y) ∧
      ¬(∃ r : ℕ, ∃ (a b : Fin r → ℝ), ∀ x y, f x y=∑ j, (a j*x+b j*y)^d)

theorem hlProvePrintedEvenOrderNonnegativeNotGram : hlPrintedEvenOrderNonnegativeNotGram := by
  intro d hd hEven
  have hD0 : d≠0 := by omega
  have hD2 : d-2≠0 := by omega
  have hE2 : Even (d-2) := by
    obtain ⟨k,hk⟩ := hEven
    exact ⟨k-1, by omega⟩
  refine ⟨fun x y => x^(d-2)*y^2, fun _ _ => rfl,
    fun x y => mul_nonneg (hE2.pow_nonneg x) (sq_nonneg y),?_⟩
  rintro ⟨r,a,b,h⟩
  have zeroA : (∑ j, (a j)^d)=0 := by simpa using (h 1 0).symm
  have zeroB : (∑ j, (b j)^d)=0 := by simpa [zero_pow hD2] using (h 0 1).symm
  have eachA (j : Fin r) : a j=0 := by
    apply (pow_eq_zero_iff hD0).mp
    exact ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hEven.pow_nonneg (a k))).mp zeroA) j
      (Finset.mem_univ j)
  have eachB (j : Fin r) : b j=0 := by
    apply (pow_eq_zero_iff hD0).mp
    exact ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hEven.pow_nonneg (b k))).mp zeroB) j
      (Finset.mem_univ j)
  have h11 := h 1 1
  simp [eachA,eachB,zero_pow hD0] at h11

noncomputable def hlAverageOrderPermutations {n d : ℕ} (A : HlOrderTensor n d) : HlOrderTensor n d :=
  fun idx => (∑ e : Equiv.Perm (Fin d), A (idx ∘ e))/(Fintype.card (Equiv.Perm (Fin d)):ℝ)

lemma hlAverageOrderPermutationsSymmetry {n d : ℕ} (A : HlOrderTensor n d) :
    hlOrderSymmetry (hlAverageOrderPermutations A) := by
  intro idx τ
  unfold hlAverageOrderPermutations
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  intro e
  rfl

lemma hlDiagonalContractionPermuteSlots {n d : ℕ} (A : HlOrderTensor n d)
    (x : Fin n → ℝ) (e : Equiv.Perm (Fin d)) :
    hlOrderTensorForm (fun idx => A (idx ∘ e)) (fun _ => x) =
      hlOrderTensorForm A (fun _ => x) := by
  unfold hlOrderTensorForm
  apply Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Fin n)))
  intro idx
  change A (idx ∘ e)*(∏ i, x (idx i)) = A (idx ∘ e)*(∏ i, x (idx (e i)))
  rw [Equiv.prod_comp e (fun i => x (idx i))]

lemma hlAverageOrderPermutationsDiagonal {n d : ℕ} (A : HlOrderTensor n d) (x : Fin n → ℝ) :
    hlOrderTensorForm (hlAverageOrderPermutations A) (fun _ => x) =
      hlOrderTensorForm A (fun _ => x) := by
  have hcard : (Fintype.card (Equiv.Perm (Fin d)):ℝ)≠0 := by
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin d))).ne'
  calc
    _ = (∑ idx : Fin d → Fin n, ∑ e : Equiv.Perm (Fin d), A (idx ∘ e)*(∏ i, x (idx i))) /
        (Fintype.card (Equiv.Perm (Fin d)):ℝ) := by
      simp [hlOrderTensorForm,hlAverageOrderPermutations,div_mul_eq_mul_div,
        Finset.sum_mul,Finset.sum_div]
    _ = (∑ e : Equiv.Perm (Fin d), hlOrderTensorForm (fun idx => A (idx ∘ e)) (fun _ => x)) /
        (Fintype.card (Equiv.Perm (Fin d)):ℝ) := by
      unfold hlOrderTensorForm
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [hlDiagonalContractionPermuteSlots]
      simp [hcard]

lemma hlOuterTermDiagonalIsPower {n d : ℕ} (u x : Fin n → ℝ) :
    hlOrderTensorForm (fun (idx : Fin d → Fin n) => ∏ i, u (idx i)) (fun _ => x) =
      (∑ j, u j*x j)^d := by
  unfold hlOrderTensorForm
  simp_rw [←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (κ := fun _ : Fin d => Fin n) (fun _ j => u j*x j)]
  simp

lemma hlGramRepresentationGivesPowers {n d : ℕ} (B : HlOrderTensor n d)
    (hB : hlTensorGramSum B) : ∃ (r : ℕ) (w : Fin r → Fin n → ℝ),
      ∀ x, hlOrderTensorForm B (fun _ => x) = ∑ j, (∑ i, w j i*x i)^d := by
  obtain ⟨r,w,hw⟩ := hB
  refine ⟨r,w,fun x => ?_⟩
  unfold hlOrderTensorForm
  simp_rw [hw,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => hlOuterTermDiagonalIsPower (d:=d) (w j) x)

lemma hlTwoAxisMonomialHasSymmetricTensor (d : ℕ) (hd : 2<d) :
    ∃ A : HlOrderTensor 2 d, hlOrderSymmetry A ∧
      ∀ x : Fin 2 → ℝ, hlOrderTensorForm A (fun _ => x)=(x 0)^(d-2)*(x 1)^2 := by
  let i₀ : Fin d := ⟨0,by omega⟩
  let i₁ : Fin d := ⟨1,by omega⟩
  have h01 : i₀≠i₁ := fun h => by simpa [i₀,i₁] using congrArg Fin.val h
  let S : Finset (Fin d) := {i₀,i₁}
  let j : Fin d → Fin 2 := fun i => if i∈S then 1 else 0
  let A : HlOrderTensor 2 d := Pi.single j 1
  refine ⟨hlAverageOrderPermutations A,hlAverageOrderPermutationsSymmetry A,fun x => ?_⟩
  rw [hlAverageOrderPermutationsDiagonal]
  have hj (idx : Fin d → Fin 2) : A idx*(∏ i, x (idx i)) = if idx=j then (∏ i, x (j i)) else 0 := by
    by_cases h : idx=j <;> simp [A,Pi.single_apply,h]
  simp only [hlOrderTensorForm,hj,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hS : S.card=2 := by simp [S,h01]
  rw [←Finset.prod_mul_prod_compl S]
  have hleft : (∏ i∈S, x (j i))=(x 1)^2 := by
    calc
      _ = ∏ _i∈S, x 1 := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [j,hi]
      _ = _ := by simp [hS]
  have hright : (∏ i∈Sᶜ, x (j i))=(x 0)^(d-2) := by
    calc
      _ = ∏ _i∈Sᶜ, x 0 := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [j,Finset.mem_compl.mp hi]
      _ = _ := by simp [Finset.card_compl,hS]
  rw [hleft,hright,mul_comm]

def hlPrintedEvenTensorConeStrict : Prop :=
  ∀ d : ℕ, 2<d → Even d →
    (∀ (n : ℕ) (A : HlOrderTensor n d), hlTensorGramSum A →
      ∀ x : Fin n → ℝ, 0≤hlOrderTensorForm A (fun _ => x)) ∧
    (∃ A : HlOrderTensor 2 d, hlOrderSymmetry A ∧
      (∀ x : Fin 2 → ℝ, 0≤hlOrderTensorForm A (fun _ => x)) ∧ ¬hlTensorGramSum A)

theorem hlProvePrintedEvenTensorConeStrict : hlPrintedEvenTensorConeStrict := by
  intro d hd hEven
  constructor
  · intro n A hGram x
    obtain ⟨r,w,hw⟩ := hlGramRepresentationGivesPowers A hGram
    rw [hw x]
    exact Finset.sum_nonneg fun _ _ => hEven.pow_nonneg _
  obtain ⟨A,hs,hEq⟩ := hlTwoAxisMonomialHasSymmetricTensor d hd
  obtain ⟨f,hf,hFnonnegative,hFnotGram⟩ := hlProvePrintedEvenOrderNonnegativeNotGram d hd hEven
  refine ⟨A,hs,fun x => ?_,?_⟩
  · rw [hEq, ← hf]
    exact hFnonnegative _ _
  · intro hG
    obtain ⟨r,w,hw⟩ := hlGramRepresentationGivesPowers A hG
    apply hFnotGram
    refine ⟨r,fun i => w i 0,fun i => w i 1,?_⟩
    intro x y
    have he := hw (![x,y] : Fin 2 → ℝ)
    rw [hEq] at he
    simpa [hf,Fin.sum_univ_succ] using he
def hlFourSlot {n : ℕ} (T : HlOrderTensor n 4) (a b c d : Fin n → ℝ) : ℝ :=
  hlOrderTensorForm T ![a,b,c,d]

lemma hlFourSlotOfVector {n : ℕ} (T : HlOrderTensor n 4) (a b c d : Fin n → ℝ) :
    hlOrderTensorForm T ![a,b,c,d]=hlFourSlot T a b c d := rfl

lemma hlFourSlotExpansion {n : ℕ} (T : HlOrderTensor n 4) (a b c d : Fin n → ℝ) :
    hlFourSlot T a b c d =
      ∑ i : Fin 4 → Fin n, T i * (a (i 0)*b (i 1)*c (i 2)*d (i 3)) := by
  unfold hlFourSlot hlOrderTensorForm
  apply Finset.sum_congr rfl
  intro i _
  simp [Fin.prod_univ_succ,mul_assoc]

lemma hlFourSlotDiagonal {n : ℕ} (T : HlOrderTensor n 4) (x : Fin n → ℝ) :
    hlOrderTensorForm T (fun _ => x)=hlFourSlot T x x x x := by
  have hx : (fun _ : Fin 4 => x)=![x,x,x,x] := by funext i; fin_cases i <;> rfl
  exact congrArg (hlOrderTensorForm T) hx

set_option maxHeartbeats 3000000 in
lemma hlFourSlotDoublePairPolarization {n : ℕ} (T : HlOrderTensor n 4) (hT : hlOrderSymmetry T)
    (x y : Fin n → ℝ) :
    hlFourSlot T (x+y) (x+y) (x+y) (x+y) + hlFourSlot T (x-y) (x-y) (x-y) (x-y) -
      2*hlFourSlot T x x x x - 2*hlFourSlot T y y y y = 12*hlFourSlot T x x y y := by
  have hExpand :
      hlFourSlot T (x+y) (x+y) (x+y) (x+y) + hlFourSlot T (x-y) (x-y) (x-y) (x-y) -
        2*hlFourSlot T x x x x - 2*hlFourSlot T y y y y =
      2*(hlFourSlot T x x y y + hlFourSlot T x y x y + hlFourSlot T x y y x +
        hlFourSlot T y x x y + hlFourSlot T y x y x + hlFourSlot T y y x x) := by
    simp only [hlFourSlotExpansion,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  let e₁ : Equiv.Perm (Fin 4) := Equiv.ofBijective (![0,2,1,3] : Fin 4 → Fin 4) (by decide)
  let e₂ : Equiv.Perm (Fin 4) := Equiv.ofBijective (![0,2,3,1] : Fin 4 → Fin 4) (by decide)
  let e₃ : Equiv.Perm (Fin 4) := Equiv.ofBijective (![2,0,1,3] : Fin 4 → Fin 4) (by decide)
  let e₄ : Equiv.Perm (Fin 4) := Equiv.ofBijective (![2,0,3,1] : Fin 4 → Fin 4) (by decide)
  let e₅ : Equiv.Perm (Fin 4) := Equiv.ofBijective (![2,3,0,1] : Fin 4 → Fin 4) (by decide)
  let V : Fin 4 → Fin n → ℝ := ![x,x,y,y]
  have h₁ : V ∘ e₁ = ![x,y,x,y] := by funext i; fin_cases i <;> rfl
  have h₂ : V ∘ e₂ = ![x,y,y,x] := by funext i; fin_cases i <;> rfl
  have h₃ : V ∘ e₃ = ![y,x,x,y] := by funext i; fin_cases i <;> rfl
  have h₄ : V ∘ e₄ = ![y,x,y,x] := by funext i; fin_cases i <;> rfl
  have h₅ : V ∘ e₅ = ![y,y,x,x] := by funext i; fin_cases i <;> rfl
  rw [hExpand]
  unfold hlFourSlot
  rw [←h₁,←h₂,←h₃,←h₄,←h₅]
  simp_rw [hlBanachFormPermute T hT]
  change 2*(hlOrderTensorForm T V + hlOrderTensorForm T V + hlOrderTensorForm T V +
    hlOrderTensorForm T V + hlOrderTensorForm T V + hlOrderTensorForm T V) =
      12*hlOrderTensorForm T V
  ring

lemma hlFourSlotZeroFromDiagonal {n : ℕ} (T : HlOrderTensor n 4) (hT : hlOrderSymmetry T)
    (h0 : ∀ x : Fin n → ℝ, hlOrderTensorForm T (fun _ => x)=0)
    (a b c d : Fin n → ℝ) : hlFourSlot T a b c d=0 := by
  have hPair (x y : Fin n → ℝ) : hlFourSlot T x x y y=0 := by
    have hh := hlFourSlotDoublePairPolarization T hT x y
    simp only [←hlFourSlotDiagonal,h0] at hh
    linarith
  have hFirst (x y z : Fin n → ℝ) : hlFourSlot T x y z z=0 := by
    let U : Fin 4 → Fin n → ℝ := ![x,y,z,z]
    have hslots (p q : Fin n → ℝ) : hlTwoSlots U 0 1 p q = ![p,q,z,z] := by
      funext i
      fin_cases i <;> simp [hlTwoSlots,U]
    have hh := hlBanachTwoPolar T hT U (a:=0) (b:=1) (by decide) x y
    simp only [hslots,hlFourSlotOfVector,hPair,sub_zero] at hh
    linarith
  let U : Fin 4 → Fin n → ℝ := ![a,b,c,d]
  have hslots (p q : Fin n → ℝ) : hlTwoSlots U 2 3 p q = ![a,b,p,q] := by
    funext i
    fin_cases i <;> simp [hlTwoSlots,U]
  have hh := hlBanachTwoPolar T hT U (a:=2) (b:=3) (by decide) c d
  simp only [hslots,hlFourSlotOfVector,hFirst,sub_zero] at hh
  linarith

lemma hlOrderTensorOnBasis {n d : ℕ} (T : HlOrderTensor n d) (idx : Fin d → Fin n) :
    hlOrderTensorForm T (fun i => Pi.single (idx i) (1:ℝ))=T idx := by
  have hterm (j : Fin d → Fin n) : T j*(∏ i, (Pi.single (idx i) 1 : Fin n → ℝ) (j i)) =
      if j=idx then T idx else 0 := by
    by_cases h : j=idx
    · subst j
      simp
    · obtain ⟨i,hi⟩ : ∃ i, j i≠idx i := by
        by_contra! hh
        exact h (funext hh)
      have hprod : (∏ i, (Pi.single (idx i) 1 : Fin n → ℝ) (j i))=0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Pi.single_apply,hi,Ne.symm hi])
      simp [h,hprod]
  simp [hlOrderTensorForm,hterm,Finset.sum_ite_eq']

theorem hlSymmetricQuarticDeterminedByDiagonal {n : ℕ} (A B : HlOrderTensor n 4)
    (hA : hlOrderSymmetry A) (hB : hlOrderSymmetry B)
    (hDiag : ∀ x : Fin n → ℝ, hlOrderTensorForm A (fun _ => x)=hlOrderTensorForm B (fun _ => x)) :
    A=B := by
  let D : HlOrderTensor n 4 := fun idx => A idx-B idx
  have hD : hlOrderSymmetry D := by intro i e; simp [D,hA i e,hB i e]
  have hD0 (x : Fin n → ℝ) : hlOrderTensorForm D (fun _ => x)=0 := by
    have hh := hDiag x
    simp only [hlOrderTensorForm,D,sub_mul,Finset.sum_sub_distrib]
    rw [←hlOrderTensorForm,←hlOrderTensorForm,hh,sub_self]
  funext idx
  let z : Fin 4 → Fin n → ℝ := fun i => Pi.single (idx i) (1:ℝ)
  have hz : z=![z 0,z 1,z 2,z 3] := by funext i; fin_cases i <;> rfl
  have h := hlOrderTensorOnBasis D idx
  change hlOrderTensorForm D z = D idx at h
  have hZ : hlOrderTensorForm D z=0 := by
    rw [show hlOrderTensorForm D z = hlFourSlot D (z 0) (z 1) (z 2) (z 3) from
      congrArg (hlOrderTensorForm D) hz]
    exact hlFourSlotZeroFromDiagonal D hD hD0 (z 0) (z 1) (z 2) (z 3)
  exact sub_eq_zero.mp (h.symm.trans hZ)

lemma hlQuarticOuterScale {n : ℕ} (c : ℝ) (v : Fin n → ℝ) (idx : Fin 4 → Fin n) :
    (∏ i, (c • v) (idx i)) = c^4*(∏ i, v (idx i)) := by
  simp [Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]

def hlPrintedPositiveNormalizedQuarticGram {n : ℕ} (T : HlOrderTensor n 4) : Prop :=
  ∃ (r : ℕ) (weights : Fin r → ℝ) (v : Fin r → Fin n → ℝ),
    (∀ j, 0<weights j ∧ v j∈hlHLZUnit n) ∧
      ∀ idx, T idx=∑ j, weights j*(∏ i, v j (idx i))

def hlPrintedQuarticSumOfPowers {n : ℕ} (T : HlOrderTensor n 4) : Prop :=
  ∃ (r : ℕ) (w : Fin r → Fin n → ℝ),
    ∀ x, hlOrderTensorForm T (fun _ => x) = ∑ j, (∑ i, w j i*x i)^4

def hlPrintedQuarticGramRepresentationsEquiv : Prop :=
  ∀ (n : ℕ) (T : HlOrderTensor n 4), hlOrderSymmetry T →
    (hlPrintedPositiveNormalizedQuarticGram T ↔ hlPrintedQuarticSumOfPowers T)

set_option maxHeartbeats 1600000 in
theorem hlProvePrintedQuarticGramRepresentationsEquiv : hlPrintedQuarticGramRepresentationsEquiv := by
  intro n T hT
  constructor
  · rintro ⟨r,weights,v,hv,hEq⟩
    let c : Fin r → ℝ := fun j => Real.sqrt (Real.sqrt (weights j))
    have hc (j : Fin r) : (c j)^4=weights j := by
      change (Real.sqrt (Real.sqrt (weights j)))^4=weights j
      rw [show ∀ a : ℝ, a^4=(a^2)^2 by intro a; ring,
        Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (hv j).1.le]
    have hG : hlTensorGramSum T := by
      refine ⟨r,fun j => c j • v j,fun i => ?_⟩
      simpa only [hlQuarticOuterScale,hc] using hEq i
    exact hlGramRepresentationGivesPowers T hG
  · rintro ⟨r,w,hEq⟩
    let B : HlOrderTensor n 4 := fun idx => ∑ j, ∏ i, w j (idx i)
    have hBS : hlOrderSymmetry B := by
      intro idx e
      unfold B
      apply Finset.sum_congr rfl
      intro j _
      exact Equiv.prod_comp e (fun i => w j (idx i))
    have hBP (x : Fin n → ℝ) : hlOrderTensorForm B (fun _ => x) = ∑ j, (∑ i, w j i*x i)^4 := by
      unfold hlOrderTensorForm B
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => hlOuterTermDiagonalIsPower (d:=4) (w j) x)
    have hTB : T=B := hlSymmetricQuarticDeterminedByDiagonal T B hT hBS
      (fun x => (hEq x).trans (hBP x).symm)
    classical
    let I := {j : Fin r // w j≠0}
    let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
    have hScale (j : I) : ∃ c : ℝ, 0<c ∧ c^2=hlHLZSq (w j.val) ∧
        (c⁻¹ • w j.val)∈hlHLZUnit n ∧ c • (c⁻¹ • w j.val)=w j.val :=
      hlBanachNormalizeOne j.property
    choose c hc hcSq hUnit hScaleEq using hScale
    let v : Fin (Fintype.card I) → Fin n → ℝ := fun j => (c (e j))⁻¹ • w (e j).val
    let l : Fin (Fintype.card I) → ℝ := fun j => (c (e j))^4
    refine ⟨Fintype.card I,l,v,fun j => ⟨pow_pos (hc (e j)) _,hUnit (e j)⟩,?_⟩
    intro idx
    have hFilter : ∑ j : Fin r, ∏ i, w j (idx i) = ∑ j : I, ∏ i, w j.val (idx i) := by
      calc
        _ = ∑ j ∈ Finset.univ.filter (fun j => w j≠0), ∏ i, w j (idx i) := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro j _ hj
          have hw0 : w j=0 := by simpa using hj
          simp [hw0,Fin.prod_univ_succ]
        _ = _ := Finset.sum_subtype _ (by simp) _
    calc
      T idx = B idx := congrFun hTB idx
      _ = ∑ j : I, ∏ i, w j.val (idx i) := hFilter
      _ = _ := by
        symm
        apply Fintype.sum_equiv e
        intro j
        change (c (e j))^4*(∏ i, ((c (e j))⁻¹ • w (e j).val) (idx i)) =
          ∏ i, w (e j).val (idx i)
        rw [←hlQuarticOuterScale,hScaleEq]

open scoped MatrixOrder
open Matrix

def hlPrintedMatrixGramEquiv : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
    ((∀ x : Fin n → ℝ, 0≤x ⬝ᵥ (A *ᵥ x)) ↔
      ∃ (r : ℕ) (B : Matrix (Fin r) (Fin n) ℝ), A=B.transpose*B)

theorem hlProvePrintedMatrixGramEquiv : hlPrintedMatrixGramEquiv := by
  intro n A hA
  constructor
  · intro h
    have hAH : A.IsHermitian := by
      change Aᴴ=A
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hA
    have hAP : A.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hAH,by simpa using h⟩
    have hAN : 0≤A := hAP.nonneg
    let B := CFC.sqrt A
    have hB : B.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
    have hBHE : Bᴴ=B := hB.isHermitian
    have hBA : B*B=A := by simpa only [pow_two,B] using CFC.sq_sqrt A hAN
    exact ⟨n,B,by rw [← Matrix.conjTranspose_eq_transpose_of_trivial B,hBHE,hBA]⟩
  · rintro ⟨r,B,rfl⟩
    have h := Matrix.posSemidef_conjTranspose_mul_self B
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    simpa using h.dotProduct_mulVec_nonneg
def hlPrintedRayleighFirstVariation : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → ℝ), (∀ i j, A i j=A j i) →
    ∀ (u : Fin n → ℝ) (value : ℝ), u∈hlHLZUnit n →
      hlBanachDot u (hlMatrixRightContract A u)=value →
      ((∀ h : Fin n → ℝ, hlBanachDot u h=0 →
        hlBanachDot h (hlMatrixRightContract A u)+hlBanachDot u (hlMatrixRightContract A h)=0) ↔
        (∀ i, hlMatrixRightContract A u i=value*u i))

theorem hlProvePrintedRayleighFirstVariation : hlPrintedRayleighFirstVariation := by
  intro n A hA u value hu hValue
  have hContract : hlMatrixLeftContract A u=hlMatrixRightContract A u := by
    funext j
    unfold hlMatrixLeftContract hlMatrixRightContract
    apply Finset.sum_congr rfl
    intro i _
    rw [hA i j]
  have hPolar (h : Fin n → ℝ) :
      hlBanachDot u (hlMatrixRightContract A h)=hlBanachDot h (hlMatrixRightContract A u) := by
    rw [hlMatrixMatchingProducts,hContract]
  rw [←hlDotScalarProjection u (hlMatrixRightContract A u) value hu hValue]
  constructor
  · intro hVar h hh
    have he := hVar h hh
    rw [hPolar] at he
    linarith
  · intro hVar h hh
    rw [hPolar,hVar h hh,zero_add]

open Matrix

def hlPrintedMatrixBilateralKernel : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    (∃ (x y : Fin n → ℂ), x≠0 ∧ y≠0 ∧ x ᵥ* A=0 ∧ A *ᵥ y=0) ↔ A.det=0

theorem hlProvePrintedMatrixBilateralKernel : hlPrintedMatrixBilateralKernel := by
  intro n A
  constructor
  · rintro ⟨_,y,_,hy,_,hyA⟩
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨y,hy,hyA⟩
  · intro h
    obtain ⟨x,hx,hxA⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    obtain ⟨y,hy,hyA⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    exact ⟨x,y,hx,hy,hxA,hyA⟩
def hlPrintedSpectralIsSingular : Prop :=
  ∀ (n m l : ℕ) (A : Fin n → Fin m → Fin l → ℝ),
    0<n → 0<m → 0<l → hlPrintedSingularValue 1 A (hlNormViaSup A)

theorem hlProvePrintedSpectralIsSingular : hlPrintedSpectralIsSingular := by
  intro n m l A hn hm hl
  obtain ⟨u,v,w,hu,hv,hw,hM,hVal,hMax⟩ := hlRectSpectralAttainment A hn hm hl
  let f : Fin n → ℝ := fun i => ∑ j, ∑ k, A i j k*v j*w k
  let g : Fin m → ℝ := fun j => ∑ i, ∑ k, A i j k*u i*w k
  let h : Fin l → ℝ := fun k => ∑ i, ∑ j, A i j k*u i*v j
  have hfu (x : Fin n → ℝ) : hlBanachDot x f=hlTri A x v w := (hlTriFactorFirst A x v w).symm
  have hgv (y : Fin m → ℝ) : hlBanachDot y g=hlTri A u y w := (hlTriSecondContraction A u y w).symm
  have hhw (z : Fin l → ℝ) : hlBanachDot z h=hlTri A u v z := (hlTriThirdContraction A u v z).symm
  have hFe (x : Fin n → ℝ) (hx : x∈hlHLZUnit n) : hlBanachDot x f≤hlNormViaSup A := by
    rw [hfu]
    exact (le_abs_self _).trans (hMax x v w hx hv hw)
  have hGe (y : Fin m → ℝ) (hy : y∈hlHLZUnit m) : hlBanachDot y g≤hlNormViaSup A := by
    rw [hgv]
    exact (le_abs_self _).trans (hMax u y w hu hy hw)
  have hHe (z : Fin l → ℝ) (hz : z∈hlHLZUnit l) : hlBanachDot z h≤hlNormViaSup A := by
    rw [hhw]
    exact (le_abs_self _).trans (hMax u v z hu hv hz)
  refine ⟨u,v,w,hlQiNormNonzero 2 (Or.inl rfl) u hu,hlQiNormNonzero 2 (Or.inl rfl) v hv,
    hlQiNormNonzero 2 (Or.inl rfl) w hw,?_⟩
  simp only [pow_one]
  exact ⟨hlSingularLinearSupport f u _ hu ((hfu u).trans hVal) hM hFe,
    hlSingularLinearSupport g v _ hv ((hgv v).trans hVal) hM hGe,
    hlSingularLinearSupport h w _ hw ((hhw w).trans hVal) hM hHe⟩

def hlPrintedOptimalCoefficientsAreSpectralExtrema : Prop :=
  ∀ n : ℕ, 0 < n → ∀ A : Fin n → Fin n → Fin n → ℚ, hlSymmetricCubic A →
    ∃ σ lambda : ℝ, 0 ≤ σ ∧ 0 ≤ lambda ∧
      IsGreatest (hlLargestPrintedSingularValues A) σ ∧ IsGreatest (hlLargestPrintedEigenValues A) lambda ∧
      σ = lambda ∧ σ = hlRationalSpectralNorm A ∧
      ∃ (X : Fin 3 → Fin n → ℝ) (v : Fin n → ℝ), (∀ i, X i ∈ hlHLZUnit n) ∧ v ∈ hlHLZUnit n ∧
        IsLeast (hlBanachMixedErrors (hlOrderThreeTensor (fun i j k => (A i j k : ℝ))))
          (hlOrderRankOneError (hlOrderThreeTensor (fun i j k => (A i j k : ℝ))) σ X) ∧
        IsLeast (hlBanachSymmErrors (hlOrderThreeTensor (fun i j k => (A i j k : ℝ))))
          (hlOrderRankOneError (hlOrderThreeTensor (fun i j k => (A i j k : ℝ))) lambda (fun _ => v))

theorem hlRefutePrintedOptimalCoefficientsAreSpectralExtrema :
    ¬hlPrintedOptimalCoefficientsAreSpectralExtrema := by
  intro h
  let A : Fin 1 → Fin 1 → Fin 1 → ℚ := fun _ _ _ => 1
  let B : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ => 1
  have hB : (fun i j k => (A i j k : ℝ)) = B := by
    funext i j k
    simp [A, B]
  have hUnit : ∃ x, hlEigenvector B 1 x := by
    refine ⟨fun _ => 1, ?_, fun _ => ?_⟩
    · intro hzero
      have h0 := congrFun hzero 0
      norm_num at h0
    · norm_num [B, Fin.sum_univ_one]
  obtain ⟨σ, lambda, _, _, hσ, hlambda, _⟩ := h 1 (by decide) A ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  unfold hlLargestPrintedEigenValues at hlambda
  rw [hB] at hlambda
  exact hlPrintedEigenNoGreatest B 1 one_ne_zero hUnit lambda hlambda
noncomputable def hlCliqueReductionTensor {n : ℕ} (E : Finset (Fin n × Fin n)) (l : ℕ) :
    Fin n → Fin n → Fin (Fintype.card (HlCliqueSliceIndex E l)) → ℝ :=
  fun i j k => hlCliqueOptSlice E l ((Fintype.equivFin (HlCliqueSliceIndex E l)).symm k) i j

lemma hlCliqueReductionTensorNonzero {n l : ℕ} (E : Finset (Fin n × Fin n)) (hn : 0 < n) (hl : 0 < l) :
    hlCliqueReductionTensor E l ≠ 0 := by
  intro hz
  let i : Fin n := ⟨0, hn⟩
  let k := Fintype.equivFin (HlCliqueSliceIndex E l) (Sum.inl ⟨0, hl⟩)
  have h := congrFun (congrFun (congrFun hz i) i) k
  have hbad : (1 : ℝ) / (l : ℝ) = 0 := by
    simpa [hlCliqueReductionTensor, k, hlCliqueOptSlice, hlMSIdentity] using h
  exact (div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr hl.ne')) hbad

def hlPrintedCliqueReductionMaximumSingular : Prop :=
  ∀ n : ℕ, 0 < n → ∀ E : Finset (Fin n × Fin n), (∀ e ∈ E, e.1 < e.2) → ∀ l : ℕ, 0 < l → l ≤ n →
    ∃ T : ℝ, IsGreatest (hlCliqueCorrectedValues E l) T ∧
      IsGreatest {r | hlPrintedSingularValue 1 (hlCliqueReductionTensor E l) r} T

theorem hlRefutePrintedCliqueReductionMaximumSingular : ¬hlPrintedCliqueReductionMaximumSingular := by
  intro h
  obtain ⟨T, _, hT⟩ := h 1 (by decide) ∅ (by simp) 1 (by decide) le_rfl
  exact hlPrintedRealSingularNoGreatest _ (hlCliqueReductionTensorNonzero ∅ (by decide) (by decide)) T hT

def hlPrintedExactSingularCliqueRecovery : Prop :=
  ∀ n : ℕ, 0 < n → ∀ E : Finset (Fin n × Fin n), (∀ e ∈ E, e.1 < e.2) → ∀ ω : ℕ,
    IsGreatest {r | ∃ C : Finset (Fin n), hlMSClique E C ∧ C.card = r} ω →
    IsGreatest {l | 0 < l ∧ l ≤ n ∧ hlPrintedSingularValue 1 (hlCliqueReductionTensor E l) 1} ω

theorem hlRefutePrintedExactSingularCliqueRecovery : ¬hlPrintedExactSingularCliqueRecovery := by
  intro h
  have hclique : IsGreatest {r | ∃ C : Finset (Fin 2), hlMSClique ∅ C ∧ C.card = r} 1 := by
    constructor
    · refine ⟨{0}, ?_, by simp⟩
      simp [hlMSClique]
    · rintro r ⟨C, hC, rfl⟩
      apply Finset.card_le_one_iff.mpr
      intro i j hi hj
      by_contra hij
      simpa using hC i hi j hj hij
  have htwo : (2 : ℕ) ∈ {l | 0 < l ∧ l ≤ 2 ∧
      hlPrintedSingularValue 1 (hlCliqueReductionTensor (∅ : Finset (Fin 2 × Fin 2)) l) 1} := by
    exact ⟨by decide, le_rfl, hlPrintedSingularNonzeroReal _
      (hlCliqueReductionTensorNonzero ∅ (by decide) (by decide)) 1 one_ne_zero⟩
  exact (by decide : ¬ (2 : ℕ) ≤ 1) ((h 2 (by decide) ∅ (by simp) 1 hclique).2 htwo)

def hlPrintedCubicScaleRule : Prop :=
  (∀ (F : Type) [Field F] (n : ℕ) (A : Fin n → Fin n → Fin n → F)
    (mu t : F) (x : Fin n → F), t ≠ 0 →
    (hlPrintedEigenvectorPower 2 A mu (fun i => t*x i) ↔ hlPrintedEigenvectorPower 2 A mu x)) ∧
  (∃ n : ℕ, ∃ (A : Fin n → Fin n → Fin n → ℝ) (mu t : ℝ) (x : Fin n → ℝ), t ≠ 0 ∧
    hlEigenvector A mu x ∧ ¬hlEigenvector A mu (fun i => t*x i))

theorem hlProvePrintedCubicScaleRule : hlPrintedCubicScaleRule := by
  constructor
  · intro F _ n A mu t x ht
    have hscale (u : F) (y : Fin n → F) (hu : u ≠ 0) (hy : hlPrintedEigenvectorPower 2 A mu y) :
        hlPrintedEigenvectorPower 2 A mu (fun i => u*y i) := by
      refine ⟨hlPrintedSingularScaleNonzero u hu y hy.1, fun k => ?_⟩
      rw [hlPrintedSingularScaleContraction (fun i j => A i j k) y y u, hy.2 k]
      ring
    constructor
    · intro h
      have ht' := inv_ne_zero ht
      have hx := hscale t⁻¹ (fun i => t*x i) ht' h
      simpa only [← mul_assoc, inv_mul_cancel₀ ht, one_mul] using hx
    · exact hscale t x ht
  · refine ⟨1, fun _ _ _ => 1, 1, 2, fun _ => 1, by norm_num, ⟨?_, ?_⟩, ?_⟩
    · intro h
      have h0 := congrFun h (0 : Fin 1)
      norm_num at h0
    · intro k
      norm_num [Fin.sum_univ_one]
    · intro h
      have h0 := h.2 (0 : Fin 1)
      norm_num [Fin.sum_univ_one] at h0

def hlPrintedL2Constraint {n : ℕ} : Set (Fin n → ℝ) := {x | (∑ i, (x i)^2) = 1}
def hlPrintedL3Constraint {n : ℕ} : Set (Fin n → ℝ) := {x | (∑ i, |x i|^3) = 1}
def hlPrintedCubeConstraint {n : ℕ} : Set (Fin n → ℝ) := {x | (∑ i, (x i)^3) = 1}

def hlPrintedSinglePolynomialZero {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ p : MvPolynomial (Fin n) ℝ, S = {x | MvPolynomial.eval x p = 0}

def hlPrintedEigenConstraintsGeometry : Prop := ∀ n : ℕ,
  IsCompact (hlPrintedL2Constraint (n := n)) ∧ hlPrintedSinglePolynomialZero (hlPrintedL2Constraint (n := n)) ∧
  IsCompact (hlPrintedL3Constraint (n := n)) ∧ hlPrintedSinglePolynomialZero (hlPrintedCubeConstraint (n := n))

theorem hlProvePrintedEigenConstraintsGeometry : hlPrintedEigenConstraintsGeometry := by
  intro n
  have hBox : IsCompact (Set.Icc (fun _ : Fin n => (-1 : ℝ)) (fun _ : Fin n => (1 : ℝ))) := isCompact_Icc
  have hL2 : IsClosed (hlPrintedL2Constraint (n := n)) := by
    unfold hlPrintedL2Constraint
    apply isClosed_eq _ continuous_const
    fun_prop
  have hL3 : IsClosed (hlPrintedL3Constraint (n := n)) := by
    unfold hlPrintedL3Constraint
    apply isClosed_eq _ continuous_const
    fun_prop
  refine ⟨hBox.of_isClosed_subset hL2 ?_, ?_, hBox.of_isClosed_subset hL3 ?_, ?_⟩
  · intro x hx
    have hs : (∑ i, (x i)^2) = 1 := hx
    constructor <;> intro i
    · have hi := Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      rw [hs] at hi
      nlinarith [sq_nonneg (x i + 1)]
    · have hi := Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      rw [hs] at hi
      nlinarith [sq_nonneg (x i - 1)]
  · refine ⟨(∑ i, MvPolynomial.X i ^ 2) - 1, ?_⟩
    ext x
    change (∑ i, (x i)^2) = 1 ↔ MvPolynomial.eval x _ = 0
    simp [sub_eq_zero]
  · intro x hx
    have hs : (∑ i, |x i|^3) = 1 := hx
    have hb (i : Fin n) : |x i| ≤ 1 := by
      have hpow := Finset.single_le_sum (fun j _ => pow_nonneg (abs_nonneg (x j)) 3) (Finset.mem_univ i)
      rw [hs] at hpow
      have : |x i|^3 ≤ (1 : ℝ)^3 := by simpa using hpow
      exact (pow_le_pow_iff_left₀ (abs_nonneg _) zero_le_one (by decide : 3 ≠ 0)).mp this
    exact ⟨fun i => (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩
  · refine ⟨(∑ i, MvPolynomial.X i ^ 3) - 1, ?_⟩
    ext x
    change (∑ i, (x i)^3) = 1 ↔ MvPolynomial.eval x _ = 0
    simp [sub_eq_zero]

def hlPrintedOrderTwoDetIsDeterminant : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    (∑ p : Equiv.Perm (Fin n), Equiv.Perm.sign p • ∏ i, A i (p i)) = A.det

theorem hlProvePrintedOrderTwoDetIsDeterminant : hlPrintedOrderTwoDetIsDeterminant := by
  intro n A
  rw [← Matrix.det_transpose A, Matrix.det_apply]
  rfl

def hlPrintedMatrixRelativeDistanceCondition : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] (A : V ≃L[ℂ] V),
    ∃ delta, IsLeast (hlMatrixSingularDistances A) delta ∧
      delta / ‖A.toContinuousLinearMap‖ = (‖A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖)⁻¹

theorem hlProvePrintedMatrixRelativeDistanceCondition : hlPrintedMatrixRelativeDistanceCondition := by
  intro V _ _ _ _ A
  refine ⟨‖A.symm.toContinuousLinearMap‖⁻¹, hlProvePrintedMatrixDistanceFormula A, ?_⟩
  calc
    ‖A.symm.toContinuousLinearMap‖⁻¹ / ‖A.toContinuousLinearMap‖ =
        (1 / ‖A.symm.toContinuousLinearMap‖) * (1 / ‖A.toContinuousLinearMap‖) := by
      simp only [one_div, div_eq_mul_inv, one_mul]
    _ = (‖A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖)⁻¹ := by
      rw [one_div_mul_one_div_rev, one_div]

noncomputable def claim_1 : Prop := hlPrintedZeroEigenHardness

noncomputable def claim_2 : Prop := hlPrintedColorFigure

theorem refute_claim_2 : ¬ claim_2 := hlRefutePrintedColorFigure

noncomputable def claim_3 : Prop := hlPrintedHardEigenvectorApproximation

noncomputable def claim_4 : Prop := hlPrintedNoEigenvectorPTAS

noncomputable def claim_5 : Prop := hlPrintedSingularHardness

noncomputable def claim_6 : Prop := hlPrintedHyperdeterminantHardness

noncomputable def claim_7 : Prop := hlSpectralNormHardness

noncomputable def claim_8 : Prop := hlApproxSpectralHardness

noncomputable def claim_9 : Prop := hlNoSpectralFPTAS

noncomputable def claim_10 : Prop := hlPrintedRankOneApproximationHardness

noncomputable def claim_11 : Prop := hlStrictRankExample

theorem prove_claim_11 : claim_11 := hlProveStrictRankExample

noncomputable def claim_12 : Prop := hlPrintedRealComplexRankHardness

noncomputable def claim_13 : Prop := hlPrintedEigenvectorCountingHardness

noncomputable def claim_14 : Prop := hlPrintedHomogenizationEquiv

theorem refute_claim_14 : ¬ claim_14 := hlRefutePrintedHomogenization

noncomputable def claim_15 : Prop := hlPrintedAffineIntegerQuadUndecidability

noncomputable def claim_16 : Prop := hlPrintedJonesExplicitQuadratics

noncomputable def claim_17 : Prop := hlPrintedHomogeneousQuadHardness

noncomputable def claim_18 : Prop := hlQuadRealification

theorem prove_claim_18 : claim_18 := hlProveQuadRealification

noncomputable def claim_19 : Prop := hlQuadPadding

theorem prove_claim_19 : claim_19 := hlProveQuadPadding

noncomputable def claim_20 : Prop := hlColorEncodingCorrect

theorem prove_claim_20 : claim_20 := hlProveColorEncoding

noncomputable def claim_21 : Prop := hlCayleyPrintedExample

theorem prove_claim_21 : claim_21 := hlProveCayleyPrintedExample

noncomputable def claim_22 : Prop := hlPrintedGKZ

noncomputable def claim_23 : Prop := hlPrintedMatrixShapeAnalogy

theorem prove_claim_23 : claim_23 := hlProvePrintedMatrixShapeAnalogy

noncomputable def claim_24 : Prop := hlTriRealification

theorem prove_claim_24 : claim_24 := hlProveTriRealification

noncomputable def claim_25 : Prop := hlPrintedBilinearTensorHardness

noncomputable def claim_26 : Prop := hlPrintedTripleBilinearHardness

noncomputable def claim_27 : Prop := hlPrintedBarvinokHardness

noncomputable def claim_28 : Prop := hlPrintedGurvitsHardness

noncomputable def claim_29 : Prop := hlPrintedCombDetVNPHardness

noncomputable def claim_30 : Prop := hlPrintedZeroSingularHardness

noncomputable def claim_31 : Prop := hlPrintedTripleApproxHardness

noncomputable def claim_32 : Prop := hlPrintedTripleApproxNoPTAS

noncomputable def claim_33 : Prop := hlPrintedNonzeroSingularHardness

noncomputable def claim_34 : Prop := hlPrintedMotzkinStraus

theorem prove_claim_34 : claim_34 := hlProvePrintedMotzkinStraus

noncomputable def claim_35 : Prop := hlMotzkinConstructedMaxima

theorem prove_claim_35 : claim_35 := hlProveMotzkinConstructedMaxima

noncomputable def claim_36 : Prop := hlPrintedBanachNorms

theorem prove_claim_36 : claim_36 := hlProvePrintedBanachNorms

noncomputable def claim_37 : Prop := hlHLZPrintedMaxima

theorem prove_claim_37 : claim_37 := hlProveHLZPrintedMaxima

noncomputable def claim_39 : Prop := hlBorderPrintedExample

theorem prove_claim_39 : claim_39 := hlProveBorderPrintedExample

noncomputable def claim_40 : Prop := hlRationalRankSystem

theorem prove_claim_40 : claim_40 := hlProveRationalRankSystem

noncomputable def claim_41 : Prop := hlPrintedExtensionRankHardness

noncomputable def claim_42 : Prop := hlPrintedNesterov

theorem prove_claim_42 : claim_42 := hlProvePrintedNesterov

noncomputable def claim_43 : Prop := hlPrintedSymmetricEigenHardness

noncomputable def claim_44 : Prop := hlPrintedRemark94IrrationalInputs

theorem refute_claim_44 : ¬ claim_44 := hlRefutePrintedRemark94IrrationalInputs

noncomputable def claim_45 : Prop := hlPrintedHastadZuckermanHardness

noncomputable def claim_46 : Prop := hlPrintedSymmetricEigenNoFPTAS

theorem prove_claim_46 : claim_46 := hlProveLiteralPrintedSymmetricEigenNoFPTAS

noncomputable def claim_47 : Prop := hlPrintedBanachApproximation

theorem prove_claim_47 : claim_47 := hlProvePrintedBanachApproximation

noncomputable def claim_48 : Prop := hlPrintedSymmetricResults

noncomputable def claim_49 : Prop := hlPrintedPositiveMatrixHardness

noncomputable def claim_50 : Prop := hlPrintedQuarticHardness

noncomputable def claim_51 : Prop := hlPrintedQiEquivalence

theorem prove_claim_51 : claim_51 := hlProvePrintedQiEquivalence

noncomputable def claim_52 : Prop := hlPrintedQuarticSignatureHardness

noncomputable def claim_53 : Prop := hlPrintedMatrixMortalityUndecidable

noncomputable def claim_55 : Prop := hlPrintedSymRankHardness

noncomputable def claim_56 : Prop := hlPrintedRationalRankUndecidability

noncomputable def claim_59 : Prop := ∀ (F : Type) [Field F] (n : ℕ) (A : Fin n → Fin n → Fin n → F) (eigenvalue t : F) (x : Fin n → F), t ≠ 0 → hlEigenvector A eigenvalue x → hlEigenvector A (t*eigenvalue) (fun i => t*x i)

theorem prove_claim_59 : claim_59 := by intro F _ n A eigenvalue t x ht hx; exact hlPrintedEigenScale t ht hx

noncomputable def claim_60 : Prop := ∀ (F : Type) [Field F] (n m : ℕ) (A : Fin m → Fin (n+1) → Fin (n+1) → F) (u v w : Fin (n+1) → F), hlH3S A u v w → u 0 = 0 ∧ v 0 = 0 ∧ w 0 = 0

theorem prove_claim_60 : claim_60 := by intro F _ n m A u v w h; exact hlH3Claim1 h

noncomputable def claim_61 : Prop := ∀ (F : Type) [Field F] (n m : ℕ) (A : Fin m → Fin (n+1) → Fin (n+1) → F), (¬∃ u v w, hlH3S A u v w) → ((∀ u v w, hlH3SPrime A u v w → ∃ c d : F, c ≠ 0 ∧ d ≠ 0 ∧ (∀ i, v i = c*u i) ∧ (∀ i, w i = d*u i)) ∧ ((∃ u v w, hlH3SPrime A u v w) ↔ ∃ x : Fin (n+1) → F, x ≠ 0 ∧ ∀ i, hlH3Bilinear (A i) x x = 0))

theorem prove_claim_61 : claim_61 := by
  intro F _ n m A hS
  exact ⟨fun u v w h => hlH3Claim2Proportional hS h, hlH3NoSBranch hS⟩

noncomputable def claim_62 : Prop := hlPrintedOddCombDetZero

theorem refute_claim_62 : ¬ claim_62 := hlRefutePrintedOddCombDetZero

noncomputable def claim_63 : Prop := hlColorBothCoordinateGap

theorem refute_claim_63 : ¬ claim_63 := hlRefuteColorBothCoordinateGap

noncomputable def claim_64 : Prop := ∀ (F : Type) [Field F] (n m l : ℕ) (A : Fin n → Fin m → Fin l → F), hlPrintedSingularValue 1 A 0 ↔ hlPrintedSingularValue 2 A 0

theorem prove_claim_64 : claim_64 := by intro F _ n m l A; exact hlPrintedSingularZeroSame A

noncomputable def claim_66 : Prop := hlPrintedLargestReturnsClique

theorem refute_claim_66 : ¬ claim_66 := hlRefutePrintedLargestReturnsClique

noncomputable def claim_67 : Prop := hlPrintedRankOneClosed

theorem prove_claim_67 : claim_67 := hlProvePrintedRankOneClosed

noncomputable def claim_68 : Prop := hlPrintedQuarticIsSymmetric

theorem refute_claim_68 : ¬ claim_68 := hlRefutePrintedQuarticIsSymmetric

noncomputable def claim_69 : Prop := hlPrintedQuarticGramEquivalence

theorem refute_claim_69 : ¬ claim_69 := hlRefutePrintedQuarticGramEquivalence

noncomputable def claim_70 : Prop := hlPrintedInverseFeasible

theorem refute_claim_70 : ¬ claim_70 := hlRefutePrintedInverseFeasible

noncomputable def claim_71 : Prop := hlPrintedCliqueValueFormula

theorem prove_claim_71 : claim_71 := hlProvePrintedCliqueValueFormula

noncomputable def claim_72 : Prop := hlPrintedOddRealGram

theorem prove_claim_72 : claim_72 := hlProvePrintedOddRealGram

noncomputable def claim_73 : Prop := hlPrintedMatrixPositivityDual

theorem prove_claim_73 : claim_73 := hlProvePrintedMatrixPositivityDual

noncomputable def claim_74 : Prop := ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V] (A : V ≃L[ℂ] V), IsLeast (hlMatrixSingularDistances A) (‖A.symm.toContinuousLinearMap‖⁻¹)

theorem prove_claim_74 : claim_74 := by intro V _ _ _ _ A; exact hlProvePrintedMatrixDistanceFormula A

noncomputable def claim_75 : Prop := hlPrintedMatrixMonomialNumber

theorem prove_claim_75 : claim_75 := hlProvePrintedMatrixMonomialNumber

noncomputable def claim_76 : Prop := hlPrintedBLSMinimumAlwaysExists

theorem refute_claim_76 : ¬ claim_76 := hlRefutePrintedBLSMinimumAlwaysExists

noncomputable def claim_77 : Prop := hlPrintedGraphTensorOutOfGKZ

theorem prove_claim_77 : claim_77 := hlProvePrintedGraphTensorOutOfGKZ

noncomputable def claim_78 : Prop := hlPrintedQuarterEpsSuffices

theorem prove_claim_78 : claim_78 := hlProvePrintedQuarterEpsSuffices

noncomputable def claim_79 : Prop := hlPrintedBestRectRankOneCoeff

theorem prove_claim_79 : claim_79 := hlProvePrintedBestRectRankOneCoeff

noncomputable def claim_80 : Prop := hlPrintedSymEigenQueriesIncreasing

theorem prove_claim_80 : claim_80 := hlProvePrintedSymEigenQueriesIncreasing

noncomputable def claim_81 : Prop := ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), Commute A B → ∀ blocks : List (ℕ×ℕ), hlPrintedAlternatingMonomial A B blocks = A^(blocks.map Prod.fst).sum*B^(blocks.map Prod.snd).sum

theorem prove_claim_81 : claim_81 := by intro n A B h blocks; exact hlPrintedCommutingMonomial A B h blocks

noncomputable def claim_82 : Prop := ∀ (n : ℕ) (A B X : Matrix (Fin n) (Fin n) ℂ), ((∃ blocks, hlPrintedAlternatingMonomial A B blocks=X) ↔ ∃ word, hlNoncommutingWord A B word=X)

theorem prove_claim_82 : claim_82 := by intro n A B X; exact hlPrintedAlternatingWordsEquivalent A B X

noncomputable def claim_83 : Prop := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), (∃ k : ℕ, A^k=0) ↔ IsNilpotent A

theorem prove_claim_83 : claim_83 := by intro n A; exact hlPrintedUnivariateNilpotence A

noncomputable def claim_84 : Prop := hlPrintedSymmetricTrialRecoversAlpha

theorem refute_claim_84 : ¬ claim_84 := hlRefutePrintedSymmetricTrialRecoversAlpha

noncomputable def claim_85 : Prop := hlPrintedCommutingPairsNull

theorem refute_claim_85 : ¬ claim_85 := hlRefutePrintedCommutingPairsNull

noncomputable def claim_86 : Prop := hlPrintedBinomialPolynomial

theorem prove_claim_86 : claim_86 := hlProvePrintedBinomialPolynomial

noncomputable def claim_87 : Prop := hlPrintedPositiveIntegerEncoding

theorem prove_claim_87 : claim_87 := hlProvePrintedPositiveIntegerEncoding

noncomputable def claim_88 : Prop := hlPrintedCliqueApproxThreshold

theorem prove_claim_88 : claim_88 := hlProvePrintedCliqueApproxThreshold

noncomputable def claim_89 : Prop := hlPrintedFrobInnerIdentities

theorem prove_claim_89 : claim_89 := hlProvePrintedFrobInnerIdentities

noncomputable def claim_90 : Prop := hlPrintedQuarticCopositiveEquivalence

theorem prove_claim_90 : claim_90 := hlProvePrintedQuarticCopositiveEquivalence

noncomputable def claim_91 : Prop := hlPrintedGraphCubicMaximum

theorem prove_claim_91 : claim_91 := hlProvePrintedGraphCubicMaximum

noncomputable def claim_92 : Prop := hlPrintedMatrixFirstVariation

theorem prove_claim_92 : claim_92 := hlProvePrintedMatrixFirstVariation

noncomputable def claim_93 : Prop := hlPrintedAllRealCubicIndefinite

theorem refute_claim_93 : ¬ claim_93 := hlRefutePrintedAllRealCubicIndefinite

noncomputable def claim_94 : Prop := hlPrintedGramConeDualPoints

theorem prove_claim_94 : claim_94 := hlProvePrintedGramConeDualPoints

noncomputable def claim_95 : Prop := hlPrintedEvenTensorConeStrict

theorem prove_claim_95 : claim_95 := hlProvePrintedEvenTensorConeStrict

noncomputable def claim_96 : Prop := hlPrintedQuarticGramRepresentationsEquiv

theorem prove_claim_96 : claim_96 := hlProvePrintedQuarticGramRepresentationsEquiv

noncomputable def claim_97 : Prop := hlPrintedMatrixGramEquiv

theorem prove_claim_97 : claim_97 := hlProvePrintedMatrixGramEquiv

noncomputable def claim_98 : Prop := hlPrintedRayleighFirstVariation

theorem prove_claim_98 : claim_98 := hlProvePrintedRayleighFirstVariation

noncomputable def claim_99 : Prop := hlPrintedMatrixBilateralKernel

theorem prove_claim_99 : claim_99 := hlProvePrintedMatrixBilateralKernel

noncomputable def claim_100 : Prop := hlPrintedSpectralIsSingular

theorem prove_claim_100 : claim_100 := hlProvePrintedSpectralIsSingular

noncomputable def claim_101 : Prop := hlPrintedOptimalCoefficientsAreSpectralExtrema

theorem refute_claim_101 : ¬ claim_101 := hlRefutePrintedOptimalCoefficientsAreSpectralExtrema

noncomputable def claim_102 : Prop := hlPrintedCliqueReductionMaximumSingular

theorem refute_claim_102 : ¬ claim_102 := hlRefutePrintedCliqueReductionMaximumSingular

noncomputable def claim_103 : Prop := hlPrintedExactSingularCliqueRecovery

theorem refute_claim_103 : ¬ claim_103 := hlRefutePrintedExactSingularCliqueRecovery

noncomputable def claim_104 : Prop := hlPrintedEigenConstraintsGeometry

theorem prove_claim_104 : claim_104 := hlProvePrintedEigenConstraintsGeometry

noncomputable def claim_105 : Prop := hlPrintedCubicScaleRule

theorem prove_claim_105 : claim_105 := hlProvePrintedCubicScaleRule

noncomputable def claim_106 : Prop := hlPrintedOrderTwoDetIsDeterminant

theorem prove_claim_106 : claim_106 := hlProvePrintedOrderTwoDetIsDeterminant

noncomputable def claim_107 : Prop := hlPrintedMatrixRelativeDistanceCondition

theorem prove_claim_107 : claim_107 := hlProvePrintedMatrixRelativeDistanceCondition

end Audit.A3816
