import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Finset.Max

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636

open Matrix
open scoped Matrix Kronecker BigOperators
abbrev SgM (V : Type) := Matrix V V ℝ
def sgSign (x : ℝ) := x = 1 ∨ x = -1
def sgEntry (x : ℝ) := x = 0 ∨ sgSign x
def sgGraph {V : Type} (A : SgM V) :=
  (∀ i, A i i = 0) ∧ (∀ i j, A i j = A j i) ∧ ∀ i j, sgEntry (A i j)
noncomputable def sgU {V : Type} (A : SgM V) : SgM V := Matrix.of (fun i j => |A i j|)
noncomputable def sgDeg {V : Type} [Fintype V] (A : SgM V) (i : V) : ℝ :=
  ∑ j, |A i j|
noncomputable def sgD {V : Type} [Fintype V] [DecidableEq V] (A : SgM V) :=
  diagonal (sgDeg A)
noncomputable def sgL {V : Type} [Fintype V] [DecidableEq V] (A : SgM V) :=
  sgD A - A
noncomputable def sgAvg {V : Type} [Fintype V] (A : SgM V) :=
  (∑ i, sgDeg A i) / (Fintype.card V:ℝ)
noncomputable def sgSpec {V : Type} [Fintype V] [DecidableEq V] (A : SgM V) :=
  A.charpoly.roots
noncomputable def sgEnergy {V : Type} [Fintype V] [DecidableEq V] (A : SgM V) :=
  ((sgSpec A).map fun t => |t|).sum
noncomputable def sgLE {V : Type} [Fintype V] [DecidableEq V] (A : SgM V) :=
  ((sgSpec (sgL A)).map fun t => |t-sgAvg A|).sum

def sgInc {V E : Type} [Fintype V] [Fintype E] (A : SgM V) (H : Matrix V E ℝ) :=
  sgGraph A ∧ (∀ i e, sgEntry (H i e)) ∧ (∀ e, ∑ i, |H i e| = 2) ∧
    ∀ i j, i ≠ j →
      (∑ e, |H i e| * |H j e|) = |A i j| ∧
      (∀ e, H i e ≠ 0 → H j e ≠ 0 → H i e * H j e = -A i j)
noncomputable def sgLine {V E : Type} [Fintype V] [DecidableEq E] (H : Matrix V E ℝ) :
    SgM E := Matrix.of fun e f => if e=f then 0 else -(∑ i, H i e * H i f)

theorem sgAbs {x : ℝ} (a : sgEntry x) : x*x = |x| ∧ |x| * |x| = |x| := by
  rcases a with rfl|rfl|rfl <;> norm_num
theorem sgDrop {x : ℝ} (a : sgEntry x) : x*|x| = x := by
  rcases a with rfl|rfl|rfl <;> norm_num
theorem sgUD {V : Type} [Fintype V] [DecidableEq V] (A : SgM V) :
    sgD (sgU A) = sgD A ∧ sgD (-A) = sgD A := by
  simp [sgD, sgDeg, sgU]

def claim_40 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (A : SgM V), sgGraph A →
  sgU A = sgU (sgU A) ∧ sgL (sgU A) = sgD A - sgU A ∧ sgL (-sgU A) = sgD A + sgU A
theorem prove_claim_40 : claim_40 := by
  intro V _ _ A _
  refine ⟨?_,?_,?_⟩
  · ext i j; simp [sgU]
  · rw [sgL,(sgUD A).1]
  · rw [sgL,(sgUD (sgU A)).2,(sgUD A).1,sub_neg_eq_add]

def claim_41 : Prop := ∀ (V : Type) (A B : SgM V), sgGraph A → sgGraph B →
  (∀ i j, (A i j = 0 ↔ B i j = 0) ∧ (A i j ≠ 0 → B i j = -A i j)) → B = -A
theorem prove_claim_41 : claim_41 := by
  intro V A B ha hb h
  ext i j
  by_cases t : A i j=0
  · simp [t,(h i j).1.mp t]
  exact (h i j).2 t

def claim_43 : Prop := ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
  (A : SgM V) (H : Matrix V E ℝ), sgInc A H → H * Hᵀ = sgL A
theorem prove_claim_43 : claim_43 := by
  intro V E _ _ _ A H a
  obtain ⟨hg,hn,ht,h⟩ := a
  have cnt (i j : V) : (∑ e, |H i e| * |H j e|) =
      |A i j| + (if i=j then ∑ e, |H i e| else 0) := by
    by_cases t : i=j
    · subst j
      simp only [hg.1 i, abs_zero, ite_true, zero_add]
      exact Finset.sum_congr rfl fun e _ => (sgAbs (hn i e)).2
    · simp [t,(h i j t).1]
  ext i j
  rw [Matrix.mul_apply, sgL, Matrix.sub_apply, sgD,diagonal_apply]
  simp only [transpose_apply]
  by_cases t : i=j
  · subst j
    have q := congrArg (fun f : V → ℝ => ∑ j, f j) (funext (cnt i))
    rw [Finset.sum_comm,Finset.sum_add_distrib] at q
    simp_rw [← Finset.mul_sum,ht] at q
    simp only [Finset.sum_ite_eq, Finset.mem_univ,ite_true,← Finset.sum_mul] at q
    rw [if_pos rfl,hg.1,sub_zero]
    simp only [sgDeg]
    simp_rw [fun e => (sgAbs (hn i e)).1]
    linarith
  · rw [if_neg t,zero_sub]
    have pair (e : E) : H i e * H j e = -A i j * (|H i e| * |H j e|) := by
      by_cases f : H i e = 0
      · simp [f]
      by_cases g : H j e = 0
      · simp [g]
      rw [← (h i j t).2 e f g, mul_mul_mul_comm,sgDrop (hn i e),sgDrop (hn j e)]
    simp_rw [pair]
    rw [← Finset.mul_sum,(h i j t).1,neg_mul,sgDrop (hg.2.2 i j)]

def claim_44 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (A : SgM V),
    sgGraph A → (sgL A).PosSemidef
theorem prove_claim_44 : claim_44 := by
  intro V _ _ A a
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · change (sgL A)ᴴ = _
    ext i j
    simp [sgL,sgD,diagonal_apply,a.2.1 j i]
    by_cases h : i=j <;> simp_all [eq_comm]
  · intro x
    have h (i j : V) : 0 ≤ |A i j| * x i ^ 2 + |A j i| * x j ^ 2 -
        (A i j * x i * x j + A j i * x j * x i) := by
      rw [a.2.1 j i]
      rcases a.2.2 i j with r|r|r <;> rw [r] <;> norm_num
      · nlinarith [sq_nonneg (x i-x j)]
      · nlinarith [sq_nonneg (x i+x j)]
    let t (i j : V) := |A i j| * x i ^ 2 - A i j * x i * x j
    have b : 0 ≤ ∑ i, ∑ j, (t i j + t j i) := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      dsimp [t]
      linarith [h i j]
    simp_rw [Finset.sum_add_distrib] at b
    rw [Finset.sum_comm (f:=fun i j => t j i)] at b
    have ht : star x ⬝ᵥ (sgL A *ᵥ x) = ∑ i, ∑ j, t i j := by
      rw [sgL,sub_mulVec,sgD,dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply,Pi.star_apply,star_trivial, mulVec_diagonal]
      simp only [mulVec,dotProduct,
        sgDeg,Finset.sum_mul,Finset.mul_sum,mul_sub,t,Finset.sum_sub_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring
    rw [ht]
    linarith

def claim_73 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (A : SgM V),
  sgGraph A → sgL (sgU A) + sgL (-sgU A) = (2:ℝ) • sgD A
theorem prove_claim_73 : claim_73 := by
  intro V _ _ A h
  obtain ⟨_,u,v⟩ := prove_claim_40 V A h
  rw [u,v,two_smul,sub_add_add_cancel]


def sgCycle {V : Type} (A : SgM V) (n : ℕ) (v : ℕ → V) :=
  3 ≤ n ∧ v n = v 0 ∧ Set.InjOn v (Set.Iio n) ∧
    ∀ i < n, A (v i) (v (i+1)) ≠ 0
noncomputable def sgProd {V : Type} (A : SgM V) (n : ℕ) (v : ℕ → V) :=
  ∏ i ∈ Finset.range n, A (v i) (v (i+1))
def sgBalanced {V : Type} (A : SgM V) :=
  ∀ n v, sgCycle A n v → sgProd A n v = 1
def sgBip {V : Type} (A : SgM V) :=
  ∀ n v, sgCycle A n v → Even n
def sgAcyclic {V : Type} (A : SgM V) :=
  ∀ n v, ¬ sgCycle A n v
theorem sgNegCyc {V : Type} {A : SgM V} {n : ℕ} {v : ℕ → V} :
    sgCycle (-A) n v ↔ sgCycle A n v := by simp [sgCycle]
theorem sgNegProd {V : Type} (A : SgM V) (n : ℕ) (v : ℕ → V) :
    sgProd (-A) n v = (-1)^n * sgProd A n v := by
  simp [sgProd, Finset.prod_neg]
theorem sgEven (n : ℕ) : (-1:ℝ)^n = 1 ↔ Even n :=
  neg_one_pow_eq_one_iff_even (by norm_num)
def claim_39 : Prop := ∀ (V : Type) (A : SgM V), sgGraph A →
  ∀ n v, sgCycle A n v →
    (sgProd A n v = 1 ↔ Even ((Finset.range n).filter
      fun i => A (v i) (v (i+1)) = -1).card)
theorem prove_claim_39 : claim_39 := by
  intro V A h n v c
  rw [← sgEven,sgProd,← Finset.prod_const,Finset.prod_filter]
  apply Iff.of_eq
  apply congrArg (· = (1 : ℝ))
  refine Finset.prod_congr rfl fun i hi => ?_
  rcases h.2.2 (v i) (v (i+1)) with r|r|r
  · exact (c.2.2.2 i (Finset.mem_range.mp hi) r).elim
  · norm_num [r]
  · simp [r]

def sgFlipCycle : Prop := ∀ (V : Type) (A : SgM V), sgGraph A →
    ∀ n v, sgCycle A n v → sgProd (-A) n v = (-1)^n * sgProd A n v ∧
    (sgProd (-A) n v = sgProd A n v ↔ Even n)
theorem sgFlipProof : sgFlipCycle := by
  intro V A _ n v c
  have q : sgProd A n v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
    c.2.2.2 i (Finset.mem_range.mp hi)
  rw [sgNegProd,← sgEven]
  exact ⟨rfl,⟨fun e => mul_right_cancel₀ q (e.trans (one_mul _).symm),fun e => by rw [e,one_mul]⟩⟩

def claim_5 : Prop := ∀ (V : Type) (A : SgM V), sgGraph A →
    (sgBalanced A ∧ sgBalanced (-A) ↔ sgBip A ∧ (sgBalanced A ∨ sgBalanced (-A)))
theorem prove_claim_5 : claim_5 := by
  intro V A h
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun n v c => ?_,Or.inl a⟩
    apply (sgFlipProof V A h n v c).2.mp
    exact (b n v (sgNegCyc.mpr c)).trans (a n v c).symm
  · rintro ⟨hB,ha|hb⟩
    · refine ⟨ha,fun n v c => ?_⟩
      have t := sgNegCyc.mp c
      rw [(sgFlipProof V A h n v t).2.mpr (hB n v t),ha n v t]
    · exact ⟨fun n v c => ((sgFlipProof V A h n v c).2.mpr
        (hB n v c)).symm.trans (hb n v (sgNegCyc.mpr c)),hb⟩
def sgOther66Def : Prop := ∀ (V : Type) (A : SgM V), sgGraph A →
    sgAcyclic (sgU A) → sgBalanced A
theorem sgOther66Proof : sgOther66Def := by
  intro V A _ h n v c
  apply (h n v ?_).elim
  simpa only [sgCycle,sgU,of_apply,ne_eq,abs_eq_zero] using c

def claim_48 : Prop := ∀ (l m n p q r : Type) [Fintype m] [Fintype q]
   (A : Matrix l m ℂ) (B : Matrix p q ℂ) (D : Matrix m n ℂ) (F : Matrix q r ℂ),
   (A ⊗ₖ B) * (D ⊗ₖ F) = (A * D) ⊗ₖ (B * F)
theorem prove_claim_48 : claim_48 := by
  intro l m n p q r _ _ A B D F
  rw [Matrix.mul_kronecker_mul]


theorem sgHerm {V : Type} {A : SgM V} (a : sgGraph A) : A.IsHermitian := by
  ext i j; simpa using a.2.1 j i
theorem sgCard {V : Type} [Fintype V] [DecidableEq V] {A : SgM V}
    (a : A.IsHermitian) : (sgSpec A).card = Fintype.card V := by
  simp [sgSpec,a.roots_charpoly_eq_eigenvalues]
theorem sgTrace {V : Type} [Fintype V] [DecidableEq V] {A : SgM V}
    (a : A.IsHermitian) : (sgSpec A).sum = A.trace := by
  rw [sgSpec,a.roots_charpoly_eq_eigenvalues,a.trace_eq_sum_eigenvalues]
  rfl
theorem sgRef {V : Type} [Fintype V] [DecidableEq V] (A : SgM V)
    (a : A.IsHermitian) (t : ℝ) :
    sgSpec (t • (1 : SgM V) - A) = (sgSpec A).map (fun x => t-x) := by
  let U := a.eigenvectorUnitary
  let f := Unitary.conjStarAlgAut ℝ (SgM V) U
  let e : V → ℝ := RCLike.ofReal ∘ a.eigenvalues
  have h : t • (1 : SgM V) - A = f (diagonal (fun i => t - e i)) := by
    have d : diagonal (fun i => t - e i) = t • (1 : SgM V) - diagonal e := by
      ext i j
      by_cases r : i=j <;> simp [diagonal_apply,one_apply,r]
    rw [d,map_sub,map_smul,map_one,← show A = f (diagonal e) from a.spectral_theorem]
  rw [h,sgSpec,sgSpec,a.roots_charpoly_eq_eigenvalues,Multiset.map_map]
  unfold f
  rw [Unitary.conjStarAlgAut_apply,charpoly_mul_comm,← mul_assoc]
  simp [charpoly_diagonal,-map_sub, e,Function.comp_def]
  rw [Polynomial.roots_prod]
  · simp [-map_sub]
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
theorem sgLineId {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (A : SgM V) (H : Matrix V E ℝ) (a : sgInc A H) :
    sgLine H = (2:ℝ) • (1:SgM E) - Hᵀ * H := by
  ext i j
  rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply]
  by_cases e : i=j
  · subst j
    simp only [sgLine,of_apply,ite_true,one_apply_eq,smul_eq_mul,
      mul_one,transpose_apply]
    simp_rw [fun v => (sgAbs (a.2.1 v i)).1]
    rw [a.2.2.1,sub_self]
  · simp [sgLine,e,one_apply]
theorem sgGram {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (A : SgM V) (H : Matrix V E ℝ) (a : sgInc A H) :
    Multiset.replicate (Fintype.card E) 0 + sgSpec (sgL A) =
      Multiset.replicate (Fintype.card V) 0 + sgSpec (Hᵀ * H) := by
  have h := congrArg Polynomial.roots (Matrix.charpoly_mul_comm' H Hᵀ)
  rw [prove_claim_43 V E A H a,
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (charpoly_monic _).ne_zero),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (charpoly_monic _).ne_zero)] at h
  simpa only [Polynomial.roots_X_pow, Multiset.nsmul_singleton,sgSpec] using h
theorem sgHt {V E : Type} [Fintype V] (H : Matrix V E ℝ) : (Hᵀ * H).IsHermitian := by
  change _ᴴ = _
  simp


def sgComp {V : Type} (A : SgM V) (s : Set V) := ∃ i : V,
  s = {j | Relation.ReflTransGen (fun v w => A v w ≠ 0) i j}
noncomputable def sgB {V : Type} (A : SgM V) :=
  Nat.card {s : Set V // sgComp A s ∧ sgBalanced (A.submatrix (Subtype.val : s → V) Subtype.val)}
noncomputable def sgC {V : Type} (A : SgM V) := Nat.card {s : Set V // sgComp A s}
noncomputable def sgCB {V : Type} (A : SgM V) :=
  Nat.card {s : Set V // sgComp A s ∧ sgBip (A.submatrix (Subtype.val : s → V) Subtype.val)}
def sgLData {V : Type} [Fintype V] [DecidableEq V] (A : SgM V) (b : ℕ)
    (p : Multiset ℝ) := sgSpec (sgL A) = p + Multiset.replicate b 0 ∧ (∀ x ∈ p, 0 < x)
def sgLineRes {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (H : Matrix V E ℝ) (b : ℕ) (p : Multiset ℝ) :=
  let m := Fintype.card E
  let n := Fintype.card V
  let d := m+b-n
  n ≤ m+b ∧ sgSpec (sgLine H) = p.map (fun x => 2-x) + Multiset.replicate d 2 ∧
  (∀ x ∈ p, 2-x < 2) ∧ sgEnergy (sgLine H) = (p.map fun x => |x-2|).sum + 2*d
def claim_63 : Prop := ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (A : SgM V) (H : Matrix V E ℝ), sgInc A H →
    ∀ (p : Multiset ℝ), sgLData A (sgB A) p →
    Fintype.card V ≤ Fintype.card E + sgB A ∧ sgSpec (Hᵀ * H) =
      p + Multiset.replicate (Fintype.card E + sgB A - Fintype.card V) 0
theorem sgGramRes {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {A : SgM V} {H : Matrix V E ℝ} (a : sgInc A H)
    {p : Multiset ℝ} {b : ℕ} (r : sgLData A b p) :
    Fintype.card V ≤ Fintype.card E + b ∧ sgSpec (Hᵀ * H) =
      p + Multiset.replicate (Fintype.card E + b - Fintype.card V) 0 := by
  have h := sgGram A H a
  rw [r.1,add_comm p,← add_assoc,← Multiset.replicate_add] at h
  have q := congrArg (Multiset.count (0:ℝ)) h
  have hp : (0:ℝ) ∉ p := fun z => lt_irrefl _ (r.2 _ z)
  simp only [Multiset.count_add,Multiset.count_replicate_self,
    Multiset.count_eq_zero.mpr hp,add_zero] at q
  have bnd : Fintype.card V ≤ Fintype.card E + b := by omega
  refine ⟨bnd,add_left_cancel (a:=Multiset.replicate (Fintype.card V) (0:ℝ)) ?_⟩
  rw [← h,add_comm p,← add_assoc,← Multiset.replicate_add,Nat.add_sub_of_le bnd]
theorem prove_claim_63 : claim_63 := by
  intro V E _ _ _ _ A H a p r
  exact sgGramRes a r
def claim_18 : Prop := ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (A : SgM V) (H : Matrix V E ℝ), sgInc A H →
    ∀ (p : Multiset ℝ), sgLData A (sgB A) p → sgLineRes H (sgB A) p
theorem sgLineSpectrum {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {A : SgM V} {H : Matrix V E ℝ} (a : sgInc A H)
    {p : Multiset ℝ} {b : ℕ} (r : sgLData A b p) : sgLineRes H b p := by
  obtain ⟨le,hm⟩ := sgGramRes a r
  have ht := sgRef _ (sgHt H) 2
  rw [← sgLineId A H a,hm,Multiset.map_add,Multiset.map_replicate,sub_zero] at ht
  refine ⟨le,ht,fun x hx => sub_lt_self _ (r.2 x hx),?_⟩
  rw [sgEnergy,ht,Multiset.map_add,Multiset.map_map,Multiset.map_replicate,
    Multiset.sum_add,Multiset.sum_replicate]
  simp [Function.comp_def,abs_sub_comm (2:ℝ),mul_comm]
theorem prove_claim_18 : claim_18 := by
  intro V E _ _ _ _ A H a p r
  exact sgLineSpectrum a r
def sgPositive {V : Type} (A : SgM V) := sgGraph A ∧ ∀ i j, 0 ≤ A i j
def claim_33 : Prop := ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (A : SgM V) (H : Matrix V E ℝ), sgPositive A → sgInc A H →
    ∀ (p : Multiset ℝ), sgLData A (sgC A) p → sgLineRes H (sgC A) p
theorem prove_claim_33 : claim_33 := by
  intro V E _ _ _ _ A H _ a p r
  exact sgLineSpectrum a r


noncomputable def sgAbsH {V E : Type} (H : Matrix V E ℝ) := H.map (fun x => |x|)
noncomputable def sgUL {V E : Type} [Fintype V] [DecidableEq E] (H : Matrix V E ℝ) :
    SgM E := Matrix.of fun e f => if e=f then 0 else ∑ i, |H i e| * |H i f|
theorem sgHinc {V E : Type} [Fintype V] [Fintype E] {A : SgM V}
    {H : Matrix V E ℝ} (h : sgPositive A) (a : sgInc (-A) H) : sgInc (-A) (sgAbsH H) := by
  refine ⟨a.1,fun i e => ?_,fun e => ?_,fun i j t => ⟨?_,fun e f g => ?_⟩⟩
  · change sgEntry |H i e|
    rcases a.2.1 i e with b|b|b <;> simp [b,sgEntry,sgSign]
  · simpa [sgAbsH] using a.2.2.1 e
  · simpa [sgAbsH] using (a.2.2.2 i j t).1
  · simp only [sgAbsH, Matrix.map_apply, ne_eq, abs_eq_zero] at *
    rw [← abs_mul,(a.2.2.2 i j t).2 e f g,Matrix.neg_apply,neg_neg,abs_of_nonneg (h.2 i j)]
theorem sgULneg {V E : Type} [Fintype V] [DecidableEq E] (H : Matrix V E ℝ) :
    sgLine (sgAbsH H) = -sgUL H := by
  ext i j; by_cases hij : i=j <;> simp [sgLine,sgAbsH,sgUL,hij]
theorem sgLneg {E : Type} [Fintype E] [DecidableEq E] (A : SgM E) :
    sgL (-A) = sgD A + A := by rw [sgL,(sgUD A).2,sub_neg_eq_add]
def claim_61 : Prop := ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E]
    (A : SgM V) (H : Matrix V E ℝ), sgPositive A → sgInc (-A) H →
    sgInc (-A) (sgAbsH H) ∧ sgLine (sgAbsH H) = -sgUL H ∧
    sgL (sgLine (sgAbsH H)) = sgD (sgUL H) + sgUL H
theorem prove_claim_61 : claim_61 := by
  intro V E _ _ _ A H h a
  exact ⟨sgHinc h a,sgULneg H,by rw [sgULneg,sgLneg]⟩
theorem sgLinHerm {V E : Type} [Fintype V] [DecidableEq E] (H : Matrix V E ℝ) :
    (sgLine H).IsHermitian := by
  ext i j
  simp [sgLine,eq_comm,mul_comm]
theorem sgSpecNeg {V : Type} [Fintype V] [DecidableEq V] (A : SgM V) (a : A.IsHermitian) :
    sgSpec (-A) = (sgSpec A).map Neg.neg := by simpa using sgRef A a 0
theorem sgEnergyNeg {V : Type} [Fintype V] [DecidableEq V] (A : SgM V) (a : A.IsHermitian) :
    sgEnergy (-A) = sgEnergy A := by simp [sgEnergy,sgSpecNeg _ a,Function.comp_def]
def claim_34 : Prop := ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (A : SgM V) (H : Matrix V E ℝ), sgPositive A → sgInc (-A) H →
    ∀ (p : Multiset ℝ), sgLData (-A) (sgCB A) p →
    sgLineRes H (sgCB A) p ∧
    sgSpec (sgUL H) = p.map (fun x => x-2) +
      Multiset.replicate (Fintype.card E + sgCB A - Fintype.card V) (-2) ∧
    (∀ x ∈ p, -2 < x-2) ∧ sgEnergy (sgUL H) = sgEnergy (sgLine H)
theorem prove_claim_34 : claim_34 := by
  intro V E _ _ _ _ A H h a p r
  have b := sgLineSpectrum (sgHinc h a) r
  have c := sgLineSpectrum a r
  have e : sgUL H = -sgLine (sgAbsH H) := by rw [sgULneg,neg_neg]
  refine ⟨c,?_,fun x hx => by linarith [r.2 x hx],?_⟩
  · rw [e,sgSpecNeg _ (sgLinHerm _),b.2.1,Multiset.map_add,Multiset.map_map,
      Multiset.map_replicate]
    simp [Function.comp_def]
  · rw [e,sgEnergyNeg _ (sgLinHerm _),b.2.2.2,c.2.2.2]
def claim_42 : Prop := ∀ (V E : Type) [Fintype V] [Fintype E] (A : SgM V)
    (H K : Matrix V E ℝ), sgInc A H → sgInc A K →
    (∀ i e, H i e = 0 ↔ K i e = 0) →
    ∃ f : E → ℝ, (∀ e, sgSign (f e)) ∧ ∀ i e, K i e = f e * H i e
theorem prove_claim_42 : claim_42 := by
  intro V E _ _ A H K a b eq
  have ex (e : E) : ∃ i, H i e ≠ 0 := by
    by_contra! h
    have t := a.2.2.1 e
    norm_num [h] at t
  choose u hu using ex
  have hk (e : E) : K (u e) e ≠ 0 := mt (eq _ _).mpr (hu e)
  refine ⟨fun e => K (u e) e * H (u e) e,fun e => ?_,fun i e => ?_⟩
  · rcases b.2.1 (u e) e with k|k|k
    · exact (hk e k).elim
    all_goals rcases a.2.1 (u e) e with t|t|t
    all_goals first | exact (hu e t).elim | norm_num [k,t,sgSign]
  · have k : K (u e) e * K (u e) e = 1 := by
      rcases b.2.1 (u e) e with r|r|r
      · exact (hk e r).elim
      all_goals norm_num [r]
    by_cases hi : H i e = 0
    · simp [hi,(eq i e).mp hi]
    by_cases he : u e = i
    · subst i
      rw [mul_assoc]
      rcases a.2.1 (u e) e with t|t|t
      · exact (hu e t).elim
      all_goals norm_num [t]
    rw [mul_assoc,(a.2.2.2 _ _ he).2 e (hu e) hi,
      ← (b.2.2.2 _ _ he).2 e (hk e) (mt (eq _ _).mpr hi),← mul_assoc,k,one_mul]


noncomputable def sgK (n : ℕ) : SgM (Fin n) := Matrix.of fun i j => if i=j then 0 else 1
theorem sgKPos (n : ℕ) : sgPositive (sgK n) := by
  refine ⟨⟨fun i => ?_,fun i j => ?_,fun i j => ?_⟩,fun i j => ?_⟩
  · simp [sgK]
  · simp [sgK,eq_comm]
  · by_cases t : i=j <;> simp [sgK,t,sgEntry,sgSign]
  · by_cases t : i=j <;> simp [sgK,t]
noncomputable def sgTri : SgM (Fin 3) := !![1,0,-1; -1,1,0; 0,-1,1]
set_option maxHeartbeats 1000000 in
theorem sgTriInc : sgInc (sgK 3) sgTri := by
  refine ⟨(sgKPos 3).1,fun i e => ?_,fun e => ?_,fun i j t => ⟨?_,fun e => ?_⟩⟩
  · fin_cases i <;> fin_cases e <;> norm_num [sgTri,sgEntry,sgSign]
  · fin_cases e <;> norm_num [sgTri,Fin.sum_univ_succ]
  · fin_cases i <;> fin_cases j <;> norm_num [sgTri,sgK,Fin.sum_univ_succ] at *
  · fin_cases i <;> fin_cases j <;> fin_cases e <;> norm_num [sgTri,sgK] at *
theorem sgTriLine : sgLine sgTri = sgUL sgTri := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sgLine,sgUL,sgTri,Fin.sum_univ_succ]
theorem sgTriOdd : ¬sgBip (sgK 3) := by
  intro b
  let f : ℕ → Fin 3 := fun n => ⟨n%3,by omega⟩
  have h : sgCycle (sgK 3) 3 f := by
    refine ⟨le_rfl,rfl,fun i hi j hj e => ?_,fun i hi => ?_⟩
    · change i < 3 at hi
      change j < 3 at hj
      have e' : i%3 = j%3 := congrArg Fin.val e
      omega
    · have ne : f i ≠ f (i+1) := by
        intro e
        have e' : i%3 = (i+1)%3 := congrArg Fin.val e
        omega
      simp [sgK,ne]
  have := b 3 f h
  rw [even_iff_two_dvd] at this
  omega
def claim_62 : Prop := ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E]
    (A : SgM V) (H : Matrix V E ℝ), sgPositive A → sgInc A H →
    sgLine H = sgUL H → sgBip A ∧ ∀ i, sgDeg A i ≤ 2
theorem refute_claim_62 : ¬ claim_62 := by
  intro h
  exact sgTriOdd (h _ _ _ _ (sgKPos 3) sgTriInc sgTriLine).1
def claim_77 : Prop := ∀ n : ℕ, 0 < n →
   sgSpec (sgK n) = Multiset.replicate (n-1) 0 + {(n:ℝ)-1}
theorem refute_claim_77 : ¬ claim_77 := by
  intro h
  have t := sgTrace (sgHerm (sgKPos 3).1)
  rw [h 3 (by decide)] at t
  norm_num [Multiset.sum_replicate,trace,diag,sgK] at t
def claim_37 : Prop := ∀ (n : ℕ), 0 < n → ∀ (E : Type) [Fintype E] [DecidableEq E]
    (H : Matrix (Fin n) E ℝ), sgInc (sgK n) H →
    let d := Nat.choose (n-1) 2
    sgSpec (sgLine H) = Multiset.replicate (n-1) (3-(n:ℝ)) + Multiset.replicate d 2 ∧
    sgSpec (sgL (sgLine H)) = Multiset.replicate (n-1) (3*(n:ℝ)-7) +
      Multiset.replicate d (2*(n:ℝ)-6) ∧
    sgEnergy (sgLine H) = sgLE (sgLine H) ∧
    sgLE (sgLine H) = ((n:ℝ)-1)*(2*n-5)
theorem refute_claim_37 : ¬ claim_37 := by
  intro h
  have t := sgTrace (sgLinHerm sgTri)
  rw [(h 3 (by decide) _ _ sgTriInc).1] at t
  norm_num [Multiset.sum_replicate,trace,diag,sgLine,Nat.choose] at t


def sgKNRes {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (H : Matrix (Fin n) E ℝ) :=
  let G := sgUL H
  let d := Nat.choose (n-1) 2 - 1
  let k : ℝ := n
  sgLine (sgAbsH H) = -G ∧
  sgSpec (-G) = {-2*(k-2)} + Multiset.replicate (n-1) (-(k-3)) + Multiset.replicate d 2 ∧
  sgSpec (sgL (-G)) = {4*k-8} + Multiset.replicate (n-1) (3*k-7) +
    Multiset.replicate d (2*k-6) ∧
  sgL (-G) = sgD G + G ∧ sgEnergy (-G) = sgLE (-G) ∧
  sgLE (-G) = (k-1)*(2*k-5)+2*(k-3) ∧
  sgSpec G = (sgSpec (-G)).map Neg.neg ∧
  sgSpec G = {2*(k-2)} + Multiset.replicate (n-1) (k-3) + Multiset.replicate d (-2) ∧
  sgSpec (sgL G) = {2} + Multiset.replicate (n-1) (k+1) + Multiset.replicate d (2*k) ∧
  sgEnergy G = sgEnergy (-G) ∧ sgLE G = sgEnergy (-G) ∧ sgLE (-G) = sgEnergy (-G)

theorem sgTriNeg : sgInc (-sgK 3) (sgAbsH sgTri) := by
  refine ⟨⟨fun i => by simp [sgK],fun i j => by simp [sgK,eq_comm],fun i j => ?_⟩,
    fun i e => ?_,fun e => ?_,fun i j t => ⟨?_,fun e => ?_⟩⟩
  · by_cases t : i=j <;> simp [sgK,t,sgEntry,sgSign]
  · fin_cases i <;> fin_cases e <;> norm_num [sgAbsH,sgTri,sgEntry,sgSign]
  · fin_cases e <;> norm_num [sgAbsH,sgTri,Fin.sum_univ_succ]
  · fin_cases i <;> fin_cases j <;> norm_num [sgAbsH,sgTri,sgK,Fin.sum_univ_succ] at *
  · fin_cases i <;> fin_cases j <;> fin_cases e <;> norm_num [sgAbsH,sgTri,sgK] at *
theorem sgNegTriTail : ¬ sgKNRes (sgAbsH sgTri) := by
  intro h
  have e := h.2.2.2.2.2.2.2.2.1
  have u : sgUL (sgAbsH sgTri) = sgK 3 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sgUL,sgK,sgAbsH,sgTri,Fin.sum_univ_succ]
  rw [u] at e
  have t := sgTrace (prove_claim_44 _ _ (sgKPos 3).1).1
  rw [e] at t
  norm_num [Multiset.sum_replicate,trace,diag,sgL,sgD,sgDeg,sgK,Nat.choose,Fin.sum_univ_succ] at t
def sgStarH : Matrix (Fin 4) (Fin 3) ℝ := !![-1,1,1;1,0,0;0,-1,0;0,0,-1]
def sgStar : SgM (Fin 4) := !![0,1,1,1;1,0,0,0;1,0,0,0;1,0,0,0]
set_option maxHeartbeats 1800000 in
theorem sgStarInc : sgPositive sgStar ∧ sgInc sgStar sgStarH := by
  have a : sgGraph sgStar := by
    refine ⟨fun i => ?_,fun i j => ?_,fun i j => ?_⟩
    · fin_cases i <;> norm_num [sgStar]
    all_goals fin_cases i <;> fin_cases j <;> norm_num [sgStar,sgEntry,sgSign]
  refine ⟨⟨a,fun i j => ?_⟩,a,fun i e => ?_,fun e => ?_,fun i j t => ⟨?_,fun e => ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> norm_num [sgStar]
  · fin_cases i <;> fin_cases e <;> norm_num [sgStarH,sgEntry,sgSign]
  · fin_cases e <;> norm_num [sgStarH,Fin.sum_univ_succ]
  · fin_cases i <;> fin_cases j <;> norm_num [sgStarH,sgStar,Fin.sum_univ_succ] at *
  · fin_cases i <;> fin_cases j <;> fin_cases e <;> norm_num [sgStarH,sgStar] at *
def sgSwitchable {V : Type} (A B : SgM V) := ∃ f : V → ℝ, (∀ i, sgSign (f i)) ∧
  ∀ i j, f i * A i j * f j = B i j
theorem sgStarNe : ¬ sgSwitchable (sgLine sgStarH) (sgUL sgStarH) := by
  rintro ⟨f,p,h⟩
  have a := h 0 1
  have b := h 1 2
  have c := h 0 2
  norm_num [sgLine,sgUL,sgStarH,Fin.sum_univ_succ] at a b c
  rcases p 0 with i|i <;> rcases p 1 with j|j <;> rcases p 2 with k|k <;>
    norm_num [i,j] at a <;> norm_num [j,k] at b <;> norm_num [i,k] at c


def sgULAll {V E : Type} [Fintype V] [DecidableEq E] (H : Matrix V E ℝ) :=
  sgU (sgUL H) = sgUL H ∧ -sgLine (sgAbsH H) = sgUL H
theorem sgULAllProof {V E : Type} [Fintype V] [DecidableEq E] (H : Matrix V E ℝ) :
    sgULAll H := by
  refine ⟨?_,by rw [sgULneg,neg_neg]⟩
  ext i j
  rw [sgU,of_apply,abs_of_nonneg]
  simp only [sgUL,of_apply]
  split
  · exact le_rfl
  · exact Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
def claim_74 : Prop :=
  (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E] (A : SgM V) (H : Matrix V E ℝ),
   sgPositive A → sgInc (-A) H → sgULAll H ∧ sgSpec (sgU (sgUL H)) = sgSpec (sgUL H) ∧
    sgEnergy (sgU (sgUL H)) = sgEnergy (sgUL H) ∧ sgL (sgU (sgUL H)) = sgL (sgUL H) ∧
    sgLE (sgU (sgUL H)) = sgLE (sgUL H)) ∧
  ∃ (V E : Type) (v : Fintype V) (e : Fintype E) (d : DecidableEq E) (A : SgM V)
    (H : Matrix V E ℝ), sgPositive A ∧ sgInc A H ∧ sgLine H ≠ sgUL H
theorem prove_claim_74 : claim_74 := by
  constructor
  · intro V E _ _ _ A H _ _
    exact ⟨sgULAllProof H,by rw [(sgULAllProof H).1],by rw [(sgULAllProof H).1],
      by rw [(sgULAllProof H).1],by rw [(sgULAllProof H).1]⟩
  · refine ⟨Fin 4,Fin 3,inferInstance,inferInstance,inferInstance,sgStar,sgStarH,
      sgStarInc.1,sgStarInc.2,fun e => sgStarNe ?_⟩
    exact ⟨fun _ => 1,fun _ => Or.inl rfl,by simp [e]⟩


noncomputable def sgCartesian {V W : Type} [DecidableEq V] [DecidableEq W] (A : SgM V)
    (B : SgM W) : SgM (V × W) := Matrix.of fun x y =>
  if x.1 = y.1 then B x.2 y.2 else if x.2 = y.2 then A x.1 y.1 else 0
theorem sgCartMat {V W : Type} [DecidableEq V] [DecidableEq W] {A : SgM V}
    (B : SgM W) (a : sgGraph A) : sgCartesian A B = A ⊗ₖ (1:SgM W) + (1:SgM V) ⊗ₖ B := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases x : i=k <;> by_cases y : j=l <;>
    simp [sgCartesian,Matrix.kroneckerMap_apply,Matrix.one_apply,x,y,a.1]
theorem sgCartDeg {V W : Type} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
    {A : SgM V} (B : SgM W) (a : sgGraph A) (v : V × W) :
    sgDeg (sgCartesian A B) v = sgDeg A v.1 + sgDeg B v.2 := by
  have t (x y : V × W) : |sgCartesian A B x y| =
      (if x.2 = y.2 then |A x.1 y.1| else 0) + (if x.1 = y.1 then |B x.2 y.2| else 0) := by
    by_cases i : x.1=y.1 <;> by_cases j : x.2=y.2 <;> simp [sgCartesian,i,j,a.1]
  simp only [sgDeg,t,Finset.sum_add_distrib,Fintype.sum_prod_type]
  rw [Finset.sum_comm (f:=fun i j => if v.1=i then |B v.2 j| else 0)]
  simp
noncomputable def sgNegEdges {V : Type} [Fintype V] (A : SgM V) : ℝ :=
  (∑ i, ∑ j, if A i j = -1 then (1:ℝ) else 0) / 2
noncomputable def sgNext {n : ℕ} (i j : Fin n) : ℝ := if i.val + 1 = j.val then 1 else 0
noncomputable def sgEnds (n : ℕ) : SgM (Fin n) := diagonal fun i =>
  (if i.val = 0 then 1 else 0) + (if i.val+1 = n then 1 else 0)
def sgPath {n : ℕ} (A : SgM (Fin n)) (r : ℕ) :=
  0 < n ∧ r ≤ n-1 ∧ sgGraph A ∧ sgNegEdges A = r ∧
    ∀ i j, |A i j| = sgNext i j + sgNext j i
def sgRing {n : ℕ} (A : SgM (Fin n)) (r : ℕ) :=
  3 ≤ n ∧ r ≤ n ∧ sgGraph A ∧ sgNegEdges A = r ∧
    ∀ i j, |A i j| = sgNext i j + sgNext j i +
      (if i.val=0 ∧ j.val+1=n then 1 else 0) + (if j.val=0 ∧ i.val+1=n then 1 else 0)
theorem sgPosSum {n : ℕ} (k : ℕ) : (∑ j : Fin n, if k=j.val then (1:ℝ) else 0) =
    if k<n then 1 else 0 := by
  by_cases u : k<n
  · have f (j : Fin n) : k=j.val ↔ (⟨k,u⟩:Fin n) = j := by rw [Fin.ext_iff]
    simp_rw [f]
    simp [u]
  · have f (j : Fin n) : k ≠ j.val := fun h => u (h.symm ▸ j.isLt)
    simp [f,u]
theorem sgNxt {n : ℕ} (i : Fin n) : (∑ j, (sgNext i j + sgNext j i)) =
    2 - ((if i.val=0 then 1 else 0) + (if i.val+1=n then 1 else 0)) := by
  have f (j : Fin n) : sgNext i j + sgNext j i =
      (if i.val+1=j.val then 1 else 0) +
      (if i.val=0 then 0 else if i.val-1=j.val then 1 else 0) := by
    unfold sgNext
    split_ifs <;> first | rfl | omega
  simp only [f]
  rw [Finset.sum_add_distrib,sgPosSum,Finset.sum_ite_irrel]
  have u := i.isLt
  have v : i.val-1<n := by omega
  rw [Finset.sum_const_zero,sgPosSum,if_pos v]
  split_ifs <;> first | omega | norm_num
theorem sgPdeg {n r : ℕ} {A : SgM (Fin n)} (h : sgPath A r) (i : Fin n) :
    sgDeg A i = 2 - ((if i.val=0 then 1 else 0) + (if i.val+1=n then 1 else 0)) := by
  simp only [sgDeg,h.2.2.2.2,sgNxt]
theorem sgRdeg {n r : ℕ} {A : SgM (Fin n)} (h : sgRing A r) (i : Fin n) :
    sgDeg A i = 2 := by
  unfold sgDeg
  simp_rw [h.2.2.2.2]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sgNxt]
  have z : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) h.1
  have nz : n-1 < n := by omega
  have q (j : Fin n) :
      (if i.val=0 ∧ j.val+1=n then (1:ℝ) else 0) =
      if i.val=0 then (if n-1=j.val then 1 else 0) else 0 := by
    split_ifs <;> first | rfl | omega
  have t (j : Fin n) :
      (if j.val=0 ∧ i.val+1=n then (1:ℝ) else 0) =
      if i.val+1=n then (if 0=j.val then 1 else 0) else 0 := by
    split_ifs <;> first | rfl | omega
  simp_rw [q,t]
  rw [Finset.sum_ite_irrel,Finset.sum_ite_irrel,sgPosSum,sgPosSum,if_pos nz,if_pos z,Finset.sum_const_zero]
  ring


def claim_26 : Prop := ∀ (m n r s : ℕ) (A : SgM (Fin m)) (B : SgM (Fin n)),
    sgRing A r → sgPath B s →
    sgCartesian A B = A ⊗ₖ (1:SgM (Fin n)) + (1:SgM (Fin m)) ⊗ₖ B ∧
    sgL (sgCartesian A B) = (4:ℝ) • (1:SgM (Fin m × Fin n)) -
      (1:SgM (Fin m)) ⊗ₖ sgEnds n - A ⊗ₖ (1:SgM (Fin n)) - (1:SgM (Fin m)) ⊗ₖ B
theorem prove_claim_26 : claim_26 := by
  intro m n r s A B a b
  have z := sgCartMat B a.2.2.1
  refine ⟨z,?_⟩
  rw [sgL,sub_sub,← z]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [sgD,diagonal_apply,sgCartDeg B a.2.2.1,sgRdeg a,sgPdeg b,
    Matrix.sub_apply,Matrix.smul_apply,Matrix.kronecker_apply]
  by_cases u : i=k <;> by_cases v : j=l <;>
    simp [u,v,Matrix.one_apply,sgEnds,diagonal_apply] <;> ring
def claim_72 : Prop := ∀ (m n r s : ℕ) (A : SgM (Fin m)) (B : SgM (Fin n)),
    sgRing A r → sgRing B s → ∀ v, sgDeg (sgCartesian A B) v = 4
theorem prove_claim_72 : claim_72 := by
  intro m n r s A B a b v
  rw [sgCartDeg B a.2.2.1,sgRdeg a,sgRdeg b]
  norm_num
def claim_28 : Prop := ∀ (m n r s : ℕ) (A : SgM (Fin m)) (B : SgM (Fin n)),
    sgRing A r → sgRing B s →
    sgCartesian A B = A ⊗ₖ (1:SgM (Fin n)) + (1:SgM (Fin m)) ⊗ₖ B ∧
    sgL (sgCartesian A B) = (4:ℝ) • (1:SgM (Fin m × Fin n)) -
      A ⊗ₖ (1:SgM (Fin n)) - (1:SgM (Fin m)) ⊗ₖ B
theorem prove_claim_28 : claim_28 := by
  intro m n r s A B a b
  have z := sgCartMat B a.2.2.1
  refine ⟨z,?_⟩
  rw [sgL,sub_sub,← z]
  congr 1
  ext i j
  rw [sgD,diagonal_apply,prove_claim_72 _ _ _ _ A B a b,Matrix.smul_apply,Matrix.one_apply]
  split <;> simp


theorem sgNegCount {V W : Type} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
    {A : SgM V} (B : SgM W) (a : sgGraph A) (v : V × W) :
    (∑ y, if sgCartesian A B v y = -1 then (1:ℝ) else 0) =
    (∑ y, if A v.1 y = -1 then (1:ℝ) else 0) +
    ∑ y, if B v.2 y = -1 then (1:ℝ) else 0 := by
  have t (x y : V × W) : (if sgCartesian A B x y = -1 then (1:ℝ) else 0) =
      (if x.2 = y.2 then (if A x.1 y.1 = -1 then 1 else 0) else 0) +
      (if x.1 = y.1 then (if B x.2 y.2 = -1 then 1 else 0) else 0) := by
    by_cases i : x.1=y.1 <;> by_cases j : x.2=y.2 <;> norm_num [sgCartesian,i,j,a.1]
  simp only [t,Finset.sum_add_distrib,Fintype.sum_prod_type]
  rw [Finset.sum_comm (f:=fun i j => if v.1=i then (if B v.2 j = -1 then (1:ℝ) else 0) else 0)]
  simp
def claim_67 : Prop := ∀ (m n r s : ℕ) (A : SgM (Fin m)) (B : SgM (Fin n)),
    sgPath A r → sgPath B s → sgNegEdges (sgCartesian A B) = (n:ℝ)*r + m*s
theorem prove_claim_67 : claim_67 := by
  intro m n r s A B a b
  rw [← a.2.2.2.1,← b.2.2.2.1]
  unfold sgNegEdges
  simp_rw [sgNegCount B a.2.2.1]
  rw [Finset.sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type]
  have aux (p q : ℕ) (f : Fin p → ℝ) :
      (∑ i : Fin p, ∑ _j : Fin q, f i) = q * ∑ i, f i := by
    simp [← Finset.mul_sum]
  rw [aux m n (fun i => ∑ j, if A i j = -1 then (1:ℝ) else 0),
      Finset.sum_comm (f:=fun (_:Fin m) (i:Fin n) => ∑ j, if B i j = -1 then (1:ℝ) else 0),
      aux n m (fun i => ∑ j, if B i j = -1 then (1:ℝ) else 0)]
  ring
noncomputable def sgValues {V : Type} [Fintype V] (f : V → ℝ) :=
  Finset.univ.val.map f
noncomputable def sgI {n : ℕ} (i : Fin n) : ℝ := ↑i.val + 1
noncomputable def sgPathCos {n : ℕ} (i : Fin n) :=
  Real.cos (Real.pi * sgI i / ((n:ℝ)+1))
noncomputable def sgPC {n : ℕ} (i : Fin n) :=
  Real.cos (Real.pi * sgI i / (n:ℝ))
noncomputable def sgRC {n : ℕ} (r : ℕ) (i : Fin n) :=
  Real.cos ((2*sgI i - ↑(r%2))*Real.pi / (n:ℝ))
def claim_69 : Prop := sgValues (fun i : Fin 2 => 2 * sgPathCos i) = {1,-1}
theorem prove_claim_69 : claim_69 := by
  have f : (Finset.univ : Finset (Fin 2)) = {0,1} := by decide
  have e : Real.pi * 2 / 3 = Real.pi - Real.pi / 3 := by ring
  unfold claim_69 sgValues
  rw [f]
  norm_num [sgPathCos,sgI,Real.cos_pi_div_three,e,Real.cos_pi_sub]


def sgLast {n : ℕ} (i : Fin n) := i.val+1=n
def sgEndPair {m n : ℕ} (p : Fin m × Fin n) := sgLast p.1 ∧ sgLast p.2
def claim_23 : Prop := ∀ n r (A : SgM (Fin n)), sgPath A r →
    sgAvg A = 2-2/(n:ℝ) ∧ sgSpec A = sgValues (fun i : Fin n => 2*sgPathCos i) ∧
    sgL A = (2:ℝ) • (1:SgM (Fin n)) - sgEnds n - A ∧
    sgSpec (sgL A) = sgValues (fun i : Fin n => 2*(1+sgPC i)) ∧
    ∀ i : Fin n, (sgLast i → 2*(1+sgPC i) = 0) ∧ (¬sgLast i → 0 < 2*(1+sgPC i))
def claim_24 : Prop := ∀ n r (A : SgM (Fin n)), sgRing A r →
    sgSpec A = sgValues (fun i : Fin n => 2*sgRC r i) ∧
    sgL A = (2:ℝ) • (1:SgM (Fin n)) - A ∧
    sgSpec (sgL A) = sgValues (fun i : Fin n => 2*(1-sgRC r i)) ∧
    ∀ i : Fin n, (sgLast i ∧ Even r → 2*(1-sgRC r i) = 0) ∧
    (¬(sgLast i ∧ Even r) → 0 < 2*(1-sgRC r i))
noncomputable def sgPC2 {n : ℕ} (i : Fin n) :=
  Real.cos (2 * sgI i * Real.pi / (n:ℝ))
noncomputable def sgPA2 {n : ℕ} (i : Fin n) :=
  Real.cos (2 * sgI i * Real.pi / ((n:ℝ)+1))
def claim_27 : Prop := ∀ (m n r s : ℕ) (A : SgM (Fin m)) (B : SgM (Fin n)),
    sgRing A r → sgPath B s →
    let G := sgCartesian A B
    let x := fun p : Fin m × Fin n => sgRC r p.1 + sgPA2 p.2
    let y := fun p : Fin m × Fin n => 2*(2 - sgRC r p.1 + sgPC2 p.2)
    sgSpec G = sgValues (fun p => 2*x p) ∧
    sgEnergy G = 2*∑ i : Fin m, ∑ j : Fin n, |x (i,j)| ∧
    sgSpec (sgL G) = sgValues y ∧
    (∀ p, ¬(sgEndPair p ∧ Even r) → 0 < y p) ∧
    (∀ p, sgEndPair p ∧ Even r → y p = 0) ∧
    sgLE G = 2*∑ i : Fin m, ∑ j : Fin n, |1-1/(n:ℝ)-sgRC r i+sgPC2 j|
def claim_29 : Prop := ∀ (m n r s : ℕ) (A : SgM (Fin m)) (B : SgM (Fin n)),
    sgRing A r → sgRing B s →
    let G := sgCartesian A B
    let x := fun p : Fin m × Fin n => sgRC r p.1 + sgRC s p.2
    let y := fun p => 4 - 2*x p
    sgSpec G = sgValues (fun p => 2*x p) ∧
    sgSpec (sgL G) = sgValues y ∧
    (∀ p, (sgEndPair p ∧ Even r ∧ Even s → y p = 0) ∧
      (¬(sgEndPair p ∧ Even r ∧ Even s) → 0 < y p)) ∧
    sgEnergy G = sgLE G ∧ sgLE G = 2*∑ i : Fin m, ∑ j : Fin n, |x (i,j)|
theorem sgK3Ring : sgRing (sgK 3) 0 := by
  refine ⟨le_rfl,Nat.zero_le _,(sgKPos _).1,?_,fun i j => ?_⟩
  · norm_num [sgNegEdges,sgK,Fin.sum_univ_succ]
  · fin_cases i <;> fin_cases j <;> norm_num [sgK,sgNext]
theorem sgK2Path : sgPath (sgK 2) 0 := by
  refine ⟨by decide,Nat.zero_le _,(sgKPos _).1,?_,fun i j => ?_⟩
  · norm_num [sgNegEdges,sgK,Fin.sum_univ_succ]
  · fin_cases i <;> fin_cases j <;> norm_num [sgK,sgNext]
theorem sgRC3 : sgRC 0 (2:Fin 3) = 1 := by
  unfold sgRC sgI
  convert Real.cos_two_pi using 2
  norm_num
  ring
theorem sgPC21 : sgPC2 (0:Fin 2) = -1 := by
  unfold sgPC2 sgI
  convert Real.cos_pi using 2
  norm_num
theorem refute_claim_27 : ¬ claim_27 := by
  intro h
  have e := (h _ _ _ _ _ _ sgK3Ring sgK2Path).2.2.2.1 (2,0)
    (by simp [sgEndPair,sgLast])
  norm_num [sgRC3,sgPC21] at e


def claim_30 : Prop := ∀ (m n r s : ℕ) (A : SgM (Fin m)) (B : SgM (Fin n)),
    2 ≤ m → 2 ≤ n → sgPath A r → sgPath B s →
    let y := fun p : Fin m × Fin n => 2 - 2*(sgPC p.1 + sgPC p.2)
    (∀ p, (sgEndPair p → y p = 2) ∧ (¬ sgEndPair p → y p < 2)) ∧
    ∀ (E : Type) [Fintype E] [DecidableEq E] (H : Matrix (Fin m × Fin n) E ℝ),
    sgInc (sgCartesian A B) H →
    sgSpec (sgLine H) = sgValues y + Multiset.replicate ((m-1)*(n-1)-1) 2 ∧
    sgEnergy (sgLine H) =
      2*(∑ i : Fin m, ∑ j : Fin n, |-1+sgPC i+sgPC j|) + 2*((m:ℝ)-1)*((n:ℝ)-1)-2
theorem refute_claim_30 : ¬ claim_30 := by
  intro h
  have f := (h 2 2 0 0 _ _ le_rfl le_rfl sgK2Path sgK2Path).1 (1,1) |>.1 ⟨rfl,rfl⟩
  have c : sgPC (1:Fin 2) = -1 := by
    unfold sgPC sgI
    convert Real.cos_pi using 2
    norm_num
  norm_num [c] at f
def claim_31 : Prop := ∀ (m n r s : ℕ) (A : SgM (Fin m)) (B : SgM (Fin n)),
    2 ≤ n → sgRing A r → sgPath B s →
    let y := fun p : Fin m × Fin n => 2*(sgRC r p.1 - sgPC2 p.2 - 1)
    (∀ p, (sgEndPair p ∧ Even r → y p = 2) ∧ (¬ (sgEndPair p ∧ Even r) → y p < 2)) ∧
    ∀ (E : Type) [Fintype E] [DecidableEq E] (H : Matrix (Fin m × Fin n) E ℝ),
    sgInc (sgCartesian A B) H →
    sgSpec (sgLine H) = sgValues y + Multiset.replicate (m*(n-1)) 2 ∧
    sgEnergy (sgLine H) =
      2*(∑ i : Fin m, ∑ j : Fin n, |1-sgRC r i+sgPC2 j|) + 2*(m:ℝ)*((n:ℝ)-1)
theorem refute_claim_31 : ¬ claim_31 := by
  intro h
  have f := (h 3 2 0 0 _ _ le_rfl sgK3Ring sgK2Path).1 (2,1) |>.1
    ⟨⟨rfl,rfl⟩,show Even 0 from ⟨0,rfl⟩⟩
  have c : sgPC2 (1:Fin 2) = 1 := by
    unfold sgPC2 sgI
    convert Real.cos_two_pi using 2
    norm_num
    ring
  norm_num [c,sgRC3] at f
def claim_32 : Prop := ∀ (m n r s : ℕ) (A : SgM (Fin m)) (B : SgM (Fin n)),
    sgRing A r → sgRing B s →
    let x := fun p : Fin m × Fin n => sgRC r p.1 + sgRC s p.2
    let a := fun p => 2*(x p - 1)
    let y := fun p => 8 - 2*x p
    (∀ p, (sgEndPair p ∧ Even r ∧ Even s → a p = 2 ∧ y p = 4) ∧
       (¬(sgEndPair p ∧ Even r ∧ Even s) → a p < 2 ∧ 4 < y p)) ∧
    ∀ (E : Type) [Fintype E] [DecidableEq E] (H : Matrix (Fin m × Fin n) E ℝ),
    sgInc (sgCartesian A B) H →
    sgSpec (sgLine H) = sgValues a + Multiset.replicate (m*n) 2 ∧
    sgSpec (sgL (sgLine H)) = sgValues y + Multiset.replicate (m*n) 4 ∧
    sgEnergy (sgLine H) = sgLE (sgLine H) ∧ sgLE (sgLine H) =
      4*(m:ℝ)*n + 2*(∑ i : Fin m, ∑ j : Fin n, |x (i,j)-1|)
def claim_70 : Prop := ∀ (m n r s : ℕ) (A : SgM (Fin m)) (B : SgM (Fin n)),
    sgRing A r → sgPath B s → (sgBalanced (sgCartesian A B) ↔ Even r)
def claim_71 : Prop := ∀ (m n r s : ℕ) (A : SgM (Fin m)) (B : SgM (Fin n)),
    sgRing A r → sgRing B s → (sgBalanced (sgCartesian A B) ↔ Even r ∧ Even s)
def claim_68 : Prop :=
    (∀ (m n r s : ℕ) (A : SgM (Fin m)) (B : SgM (Fin n)),
      sgPath A r → sgPath B s → sgBalanced (sgCartesian A B)) ∧
    ∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
      ∃ G : SgM (Fin m × Fin n), sgGraph G ∧ ¬ sgBalanced G ∧
      ∀ i j, |G i j| = sgNext i.1 j.1 * (if i.2=j.2 then 1 else 0) +
        sgNext j.1 i.1 * (if i.2=j.2 then 1 else 0) +
        (if i.1=j.1 then 1 else 0) * (sgNext i.2 j.2 + sgNext j.2 i.2)
def sgOther22Def : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (A : SgM V), sgGraph A →
  Nonempty V → (∀ i j, Relation.ReflTransGen (fun v w => A v w ≠ 0) i j) →
  sgAcyclic A → sgSpec A = sgSpec (sgU A)
def claim_75 : Prop := ∀ (V E : Type) [Fintype V] [Fintype E] (A : SgM V)
    (H : Matrix V E ℝ), sgPositive A → sgInc A H →
    (Fintype.card E + sgC A = Fintype.card V ↔ sgAcyclic A)


def sgRegular {V : Type} [Fintype V] (A : SgM V) (k : ℝ) := ∀ i, sgDeg A i = k
def sgRData {V : Type} [Fintype V] [DecidableEq V] (A : SgM V) (k : ℝ) (a b : ℕ)
    (f : Fin (Fintype.card V) → ℝ) :=
  sgSpec A = sgValues f ∧ ∀ i, (i.val < a → f i = -k) ∧
    (a ≤ i.val → i.val < Fintype.card V - b → -k < f i ∧ f i < k) ∧
    (Fintype.card V - b ≤ i.val → f i = k)
noncomputable def sgFirst {n : ℕ} (b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val < n-b)
noncomputable def sgMiddle {n : ℕ} (a b : ℕ) : Finset (Fin n) :=
  (sgFirst b).filter (fun i => a ≤ i.val)
def sgRegRes {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (H : Matrix V E ℝ) (k : ℝ) (a b : ℕ) (f : Fin (Fintype.card V) → ℝ) :=
  let d := Fintype.card E+b-Fintype.card V
  let G := sgLine H
  let y := fun i => f i - k + 2
  let z := fun i => 3*k-4-f i
  Fintype.card V ≤ Fintype.card E+b ∧
  sgSpec G = (sgFirst b).val.map y + Multiset.replicate d 2 ∧
  sgSpec (sgL G) = (sgFirst b).val.map z + Multiset.replicate d (2*k-4) ∧
  (∀ i, i.val < a → y i = -(2*k-2) ∧ z i = 4*k-4) ∧
  (∀ i ∈ sgMiddle a b, -(2*k-2) < y i ∧ y i < 2 ∧ 2*k-4 < z i ∧ z i < 4*k-4) ∧
  sgEnergy G = sgLE G ∧ sgLE G = (∑ i ∈ sgFirst b, |f i-(k-2)|) + 2*d
def claim_19 : Prop := ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (A : SgM V) (H : Matrix V E ℝ) (k : ℕ),
    sgInc A H → sgRegular A k → ∀ f, sgRData A k (sgB (-A)) (sgB A) f →
    sgRegRes H k (sgB (-A)) (sgB A) f
def claim_35 : Prop := ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (A : SgM V) (H : Matrix V E ℝ) (k : ℕ), 0 < k →
    sgPositive A → sgInc A H → sgRegular A k → ∀ f, sgRData A k (sgCB A) (sgC A) f →
    sgRegRes H k (sgCB A) (sgC A) f ∧
    (¬sgAcyclic A → 2 ∈ sgSpec (sgLine H))



theorem sgTriComp {s : Set (Fin 3)} (h : sgComp (sgK 3) s) : s = Set.univ := by
  obtain ⟨i,rfl⟩ := h
  refine Set.eq_univ_of_forall fun j => ?_
  by_cases e : i=j
  · subst j; exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (by simp [sgK,e])
theorem sgTriC : sgC (sgK 3) = 1 := by
  unfold sgC
  apply Nat.card_eq_one_iff_unique.mpr
  exact ⟨⟨fun i j => Subtype.ext ((sgTriComp i.2).trans (sgTriComp j.2).symm)⟩,
    ⟨⟨_,0,rfl⟩⟩⟩
theorem sgTriCB : sgCB (sgK 3) = 0 := by
  unfold sgCB
  have h : IsEmpty {s : Set (Fin 3) // sgComp (sgK 3) s ∧
      sgBip ((sgK 3).submatrix (Subtype.val : s → Fin 3) Subtype.val)} := by
    refine ⟨fun ⟨s,t,b⟩ => sgTriOdd ?_⟩
    obtain rfl := sgTriComp t
    intro n v c
    exact b n (fun j => ⟨v j,Set.mem_univ _⟩)
      ⟨c.1,Subtype.ext c.2.1,fun i hi j hj e => c.2.2.1 hi hj (congrArg Subtype.val e),
        c.2.2.2⟩
  exact Nat.card_of_isEmpty
theorem sgTriSpec : sgSpec (sgK 3) = {-1,-1,2} := by
  let t : Multiset ℝ := {-1,-1,2}
  have h : (sgK 3).charpoly = (t.map fun x => Polynomial.X - Polynomial.C x).prod := by
    norm_num [t,Matrix.charpoly,Matrix.charmatrix,Matrix.det_fin_three,sgK,Matrix.scalar_apply]
    rw [map_ofNat]
    ring
  rw [sgSpec,h,Polynomial.roots_multiset_prod_X_sub_C]
theorem sgTriD : sgRData (sgK 3) 2 0 1 (fun i => if i.val=2 then 2 else -1) := by
  constructor
  · rw [sgTriSpec]
    change _ = sgValues (fun i : Fin 3 => if i.val=2 then 2 else -1)
    have e : (Finset.univ : Finset (Fin 3)).val = {0,1,2} := by decide
    unfold sgValues
    rw [e]
    norm_num
  · intro i
    change Fin 3 at i
    fin_cases i <;> norm_num



def claim_60 : Prop := ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E]
    (A : SgM V) (H : Matrix V E ℝ), sgInc A H →
    sgLine H = (2:ℝ) • (1:SgM E) - Hᵀ * H ∧ sgU (sgLine H) = sgUL H ∧
    (∀ n v, sgCycle A n v →
       ∀ e : ℕ → E, e n = e 0 → (∀ j < n, H (v j) (e j) ≠ 0 ∧ H (v (j+1)) (e j) ≠ 0) →
       sgCycle (sgLine H) n e ∧ sgProd (sgLine H) n e = sgProd A n v) ∧
    (∀ (i : V) (e f g : E), e ≠ f → f ≠ g → g ≠ e →
      H i e ≠ 0 → H i f ≠ 0 → H i g ≠ 0 →
      sgLine H e f * sgLine H f g * sgLine H g e = -1)
noncomputable def sgCP {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, DecidableEq (X i)] (P : ∀ i, SgM (X i)) : SgM (∀ i, X i) :=
  Matrix.of fun u v => ∑ i, if ∀ j, j ≠ i → u j = v j then P i (u i) (v i) else 0
noncomputable def sgSize {V : Type} [Fintype V] (A : SgM V) : ℝ :=
  (∑ i, sgDeg A i) / 2
def sgTreeComp {V : Type} (A : SgM V) :=
  ∃ s : Set V, sgComp A s ∧ sgAcyclic (A.submatrix (Subtype.val : s → V) Subtype.val)
def sgIsolated {V : Type} (A : SgM V) := ∃ i, ∀ j, A i j = 0
def claim_64 : Prop := ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (X : I → Type)
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
    (P : ∀ i, SgM (X i)), (∀ i, sgGraph (P i)) →
    let G := sgCP P
    sgSize G < Fintype.card (∀ i, X i) →
    sgTreeComp G ∧ ∃ i, sgTreeComp (P i) ∧ ∀ j, j ≠ i → sgIsolated (P j)
def claim_65 : Prop := ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (X : I → Type)
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
    (P : ∀ i, SgM (X i)) (d : I → ℕ), (∀ i, sgGraph (P i)) →
    (∀ i, sgRegular (P i) (d i)) →
    let k : ℝ := ∑ i, (d i : ℝ)
    let n : ℝ := Fintype.card (∀ i, X i)
    sgSize (sgCP P) = (1/2:ℝ)*2*(k-1)*n ∧ sgSize (sgCP P) - n = (k-2)*n
theorem sgTriReg : sgRegular (sgK 2) ((1:ℕ):ℝ) := by
  intro i
  fin_cases i <;> norm_num [sgDeg,sgK,Fin.sum_univ_succ]
theorem refute_claim_65 : ¬claim_65 := by
  intro h
  have a := (h Unit (fun _ => Fin 2) (fun _ => sgK 2) (fun _ => 1)
      (fun _ => (sgKPos 2).1) (fun _ => sgTriReg)).1
  let b : Unit → Fin 2 := fun _ => 0
  let c : Unit → Fin 2 := fun _ => 1
  have t : 0 < sgSize (sgCP (fun _ : Unit => sgK 2)) := by
    have u : sgCP (fun _ : Unit => sgK 2) b c = 1 := by simp [sgCP,b,c,sgK]
    unfold sgSize
    refine div_pos (Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
      ⟨b,Finset.mem_univ _,?_⟩) (by norm_num)
    refine Finset.sum_pos' (fun j _ => abs_nonneg _) ⟨c,Finset.mem_univ _,?_⟩
    rw [u]; norm_num
  rw [a] at t
  norm_num at t


def claim_20 : Prop := ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (X : I → Type)
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
    (P : ∀ i, SgM (X i)) (f : ∀ i, X i → ℝ), (∀ i, sgGraph (P i)) →
    (∀ i, sgSpec (sgL (P i)) = sgValues (f i)) →
    let G := sgCP P
    let n := Fintype.card (∀ i, X i)
    let y := fun v : ∀ i, X i => ∑ i, f i (v i)
    n = ∏ i, Fintype.card (X i) ∧ sgAvg G = ∑ i, sgAvg (P i) ∧
    sgSize G = n * sgAvg G / 2 ∧ sgB G = ∏ i, sgB (P i) ∧
    (sgValues (fun v => 2 - y v)).count 2 = sgB G ∧ (∀ v, 2 - y v ≠ 2 → 2 - y v < 2) ∧
    ∀ (E : Type) [Fintype E] [DecidableEq E] (H : Matrix (∀ i, X i) E ℝ),
    sgInc G H →
    let m := Fintype.card E
    (m:ℝ)-n = n*(sgAvg G/2-1) ∧
    sgSpec (sgLine H) + Multiset.replicate (n-m) 2 =
      sgValues (fun v => 2-y v) + Multiset.replicate (m-n) 2 ∧
    sgEnergy (sgLine H) = (∑ v, |y v - 2|) + 2*((m:ℝ)-n)
def claim_21 : Prop := ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (X : I → Type)
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
    (P : ∀ i, SgM (X i)) (d : I → ℕ), (∀ i, sgGraph (P i)) →
    (∀ i, sgRegular (P i) (d i)) →
    let G := sgCP P
    let n := Fintype.card (∀ i, X i)
    let k : ℝ := ∑ i, (d i : ℝ)
    let t : ℤ := n * ((∑ i, (d i : ℤ))-2)
    sgRegular G k ∧ sgB G = ∏ i, sgB (P i) ∧ sgB (-G) = ∏ i, sgB (-P i) ∧
    ∀ (f : ∀ i, X i → ℝ), (∀ i, sgSpec (P i) = sgValues (f i)) →
    let x := fun v : ∀ i, X i => ∑ i, f i (v i)
    let y := fun v => 2-k+x v
    let z := fun v => 3*k-4-x v
    (∀ v, z v ≠ 2*k-4 → 2*k-4 < z v ∧ z v ≤ 4*k-6) ∧
    (∀ v, y v ≠ 2 → -(2*(k-1)) ≤ y v ∧ y v < 2) ∧
    (sgValues y).count 2 = sgB G ∧ (sgValues y).count (-(2*(k-1))) = sgB (-G) ∧
    (sgValues z).count (2*k-4) = ∏ i, sgB (P i) ∧
    (sgValues z).count (4*k-6) = sgB (-G) ∧
    ∀ (E : Type) [Fintype E] [DecidableEq E] (H : Matrix (∀ i, X i) E ℝ),
    sgInc G H →
    sgRegular (sgLine H) (2*(k-1)) ∧
    sgSpec (sgLine H) + Multiset.replicate (-t).toNat 2 =
      sgValues y + Multiset.replicate t.toNat 2 ∧
    sgSpec (sgL (sgLine H)) + Multiset.replicate (-t).toNat (2*k-4) =
      sgValues z + Multiset.replicate t.toNat (2*k-4) ∧
    sgEnergy (sgLine H) = sgLE (sgLine H) ∧
    sgLE (sgLine H) = (∑ v, |x v + 2 - k|) + 2*(k-2)*n
theorem sgK2Spec : sgSpec (sgK 2) = sgValues (fun i : Fin 2 => if i=0 then -1 else 1) := by
  let t : Multiset ℝ := {-1,1}
  have h : (sgK 2).charpoly = (t.map fun x => Polynomial.X - Polynomial.C x).prod := by
    norm_num [t,Matrix.charpoly,Matrix.charmatrix,Matrix.det_fin_two,sgK,Matrix.scalar_apply]
    ring
  have e : (Finset.univ : Finset (Fin 2)).val = {0,1} := by decide
  rw [sgSpec,h,Polynomial.roots_multiset_prod_X_sub_C,sgValues,e]
  simp [t]
theorem refute_claim_21 : ¬ claim_21 := by
  intro h
  have a := (h Unit (fun _ => Fin 2) (fun _ => sgK 2) (fun _ => 1)
      (fun _ => (sgKPos 2).1) (fun _ => sgTriReg)).2.2.2
      (fun _ i => if i=0 then -1 else 1) (fun _ => sgK2Spec)
  have b := a.1 (fun _ => 0) (by norm_num)
  norm_num at b


def claim_25 : Prop := ∀ (m n r s : ℕ) (A : SgM (Fin m)) (B : SgM (Fin n)),
    sgPath A r → sgPath B s →
    let G := sgCartesian A B
    let y := fun p : Fin m × Fin n => 2*(2+sgPC p.1+sgPC p.2)
    sgBalanced G ∧ G = A ⊗ₖ (1:SgM (Fin n)) + (1:SgM (Fin m)) ⊗ₖ B ∧
    sgSpec G = sgValues (fun p : Fin m × Fin n => 2*(sgPathCos p.1+sgPathCos p.2)) ∧
    sgEnergy G = 2*(∑ i : Fin m, ∑ j : Fin n, |sgPathCos i+sgPathCos j|) ∧
    sgSpec (sgL G) = sgValues y ∧
    (∀ p, (sgEndPair p → y p = 0) ∧ (¬sgEndPair p → 0 < y p)) ∧
    sgLE G = 2*(∑ i : Fin m, ∑ j : Fin n, |sgPC i+sgPC j - 1/(m:ℝ) - 1/(n:ℝ)|)
theorem sgK2Minus : sgPath (-sgK 2) 1 := by
  refine ⟨by decide,by decide,⟨fun i => ?_,fun i j => ?_,fun i j => ?_⟩,?_,fun i j => ?_⟩
  · simp [sgK]
  · simp [sgK,eq_comm]
  · by_cases h : i=j <;> simp [sgK,h,sgEntry,sgSign]
  · norm_num [sgNegEdges,sgK,Fin.sum_univ_succ]
  · simpa using sgK2Path.2.2.2.2 i j
theorem refute_claim_25 : ¬claim_25 := by
  intro h
  let G := sgCartesian (sgK 2) (sgK 2)
  let y := fun p : Fin 2 × Fin 2 => 2*(2+sgPC p.1+sgPC p.2)
  have check := h 2 2 0 0 _ _ sgK2Path sgK2Path
  have hy : sgSpec (sgL G) = sgValues y := check.2.2.2.2.1
  have he := check.2.2.2.2.2.2
  change sgLE G = 2*(∑ i : Fin 2, ∑ j : Fin 2, |sgPC i+sgPC j - 1/(2:ℝ) - 1/(2:ℝ)|) at he
  have ha : sgAvg G = 2 := by
    have hd (p : Fin 2 × Fin 2) : sgDeg G p = 2 := by
      rcases p with ⟨i,j⟩
      fin_cases i <;> fin_cases j <;>
        norm_num [G, sgDeg, Fintype.sum_prod_type, Fin.sum_univ_succ, sgK, sgCartesian]
    simp [sgAvg,hd]
  have c0 : sgPC (0:Fin 2) = 0 := by
    simpa [sgPC, sgI] using Real.cos_pi_div_two
  have c1 : sgPC (1:Fin 2) = -1 := by
    have hp : Real.pi * (1+1) / 2 = Real.pi := by ring
    simpa [sgPC, sgI, hp] using Real.cos_pi
  rw [sgLE,hy,ha,sgValues,Multiset.map_map] at he
  change (∑ p : Fin 2 × Fin 2, |y p - 2|) = _ at he
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, y, c0, c1] at he


/- Entries of the signed adjacency matrix are zero off the edges.
A closed walk can be split at repeated vertices into cycles and
immediate reversals, the latter having sign +1. Thus the closed-walk
criterion for balance also covers all isolated and tree components. -/
def rdPM (a : ℝ) : Prop := a = 1 ∨ a = -1
theorem rdPM.sq {a : ℝ} (h : rdPM a) : a*a = 1 := by rcases h with h|h <;> rw [h] <;> norm_num
theorem rdPM.nz {a : ℝ} (h : rdPM a) : a ≠ 0 := by rcases h with h|h <;> rw [h] <;> norm_num
theorem rdPM.mul {a b : ℝ} (h : rdPM a) (k : rdPM b) : rdPM (a*b) := by
  rcases h with h|h <;> rcases k with k|k <;> norm_num [h,k,rdPM]
theorem rdPM.neg {a : ℝ} (h : rdPM a) : rdPM (-a) := by rcases h with h|h <;> norm_num [h,rdPM]
theorem rdPM.abs {a : ℝ} (h : rdPM a) : |a| = 1 := by rcases h with h|h <;> norm_num [h]
theorem rdPM.eqone {a : ℝ} (h : rdPM a) (k : 0 ≤ a) : a = 1 := by
  rcases h with h|h
  · exact h
  · linarith

variable {V : Type}
structure rdGraph (A : Matrix V V ℝ) : Prop where
  diag : ∀ x, A x x = 0
  sym : ∀ x y, A x y = A y x
  sign : ∀ x y, A x y ≠ 0 → rdPM (A x y)
noncomputable def rdAbs (A : Matrix V V ℝ) : Matrix V V ℝ := Matrix.of fun x y => |A x y|
variable {A : Matrix V V ℝ}
theorem rdGraph.neg (g : rdGraph A) : rdGraph (-A) := by
  constructor
  · intro x; simp [g.diag]
  · intro x y; simp [g.sym x y]
  · intro x y h; exact (g.sign x y (by simpa using h)).neg
theorem rdGraph.pos (g : rdGraph A) : rdGraph (rdAbs A) := by
  constructor
  · intro x; simp [rdAbs,g.diag]
  · intro x y; simp [rdAbs,g.sym x y]
  · intro x y h
    exact Or.inl (g.sign x y (by simpa [rdAbs] using h)).abs

inductive rdWalk (A : Matrix V V ℝ) : V → V → ℕ → ℕ → ℝ → Prop
  | stop (x : V) : rdWalk A x x 0 0 1
  | step {x y z : V} {m k : ℕ} {t : ℝ} (e : A x y ≠ 0) (r : rdWalk A y z m k t) :
      rdWalk A x z (m+1) (k + if A x y = -1 then 1 else 0) (A x y * t)
variable {x y z : V} {n k m l : ℕ} {t u : ℝ}
theorem rdWalk.pm (w : rdWalk A x y n k t) (g : rdGraph A) : rdPM t := by
  induction w with
  | stop => exact Or.inl rfl
  | step e _ ih => exact (g.sign _ _ e).mul ih
theorem rdWalk.append (w : rdWalk A x y n k t) (v : rdWalk A y z m l u) :
    rdWalk A x z (m+n) (l+k) (t*u) := by
  induction w with
  | stop => simpa using v
  | step e _ ih =>
    simpa only [Nat.add_assoc, mul_assoc] using rdWalk.step e (ih v)
theorem rdOne (e : A x y ≠ 0) : rdWalk A x y 1 (if A x y = -1 then 1 else 0) (A x y) := by
  simpa using rdWalk.step e (rdWalk.stop y)
theorem rdWalk.rev (w : rdWalk A x y n k t) (g : rdGraph A) : rdWalk A y x n k t := by
  induction w with
  | stop => exact rdWalk.stop _
  | @step x y z m k t e v ih =>
    have he : A y x ≠ 0 := by rw [g.sym]; exact e
    simpa only [g.sym y x, mul_comm t, Nat.add_comm 1, Nat.add_comm (if A x y = -1 then 1 else 0)]
      using ih.append (rdOne he)
def rdComp (A : Matrix V V ℝ) (x : V) : Set V := {y | ∃ n k t, rdWalk A x y n k t}
theorem rdRefl (A : Matrix V V ℝ) (x : V) : x ∈ rdComp A x := ⟨_,_,_,rdWalk.stop x⟩
theorem rdCompEq (g : rdGraph A) (h : y ∈ rdComp A x) : rdComp A y = rdComp A x := by
  obtain ⟨n,k,t,w⟩ := h
  ext z
  constructor
  · rintro ⟨m,l,u,v⟩; exact ⟨_,_,_,w.append v⟩
  · rintro ⟨m,l,u,v⟩; exact ⟨_,_,_,(w.rev g).append v⟩

def rdBal (A : Matrix V V ℝ) := ∀ x n k t, rdWalk A x x n k t → t = 1
def rdLabel (A : Matrix V V ℝ) (f : V → ℝ) : Prop := (∀ x, rdPM (f x)) ∧
  ∀ x y, A x y ≠ 0 → A x y = f x * f y
theorem rdWalk.label (w : rdWalk A x y n k t) {f : V → ℝ} (h : rdLabel A f) :
    t = f x * f y := by
  induction w with
  | stop x => exact (h.1 x).sq.symm
  | @step x y z _ _ _ e _ ih =>
    rw [h.2 x y e, ih, ← mul_assoc, mul_assoc (f x), (h.1 y).sq, mul_one]
theorem rdLabel.bal {f : V → ℝ} (h : rdLabel A f) : rdBal A := by
  intro x n k t w
  exact (w.label h).trans (h.1 x).sq
noncomputable def rdRoot (A : Matrix V V ℝ) (x : V) : V :=
  Classical.choose (show ∃ y, y ∈ rdComp A x from ⟨x,rdRefl A x⟩)
theorem rdBal.labels (b : rdBal A) (g : rdGraph A) : ∃ f, rdLabel A f := by
  have hh (x : V) : ∃ t n k, rdWalk A x (rdRoot A x) n k t := by
    obtain ⟨n,k,t,w⟩ := (show rdRoot A x ∈ rdComp A x from
       Classical.choose_spec (show ∃ y, y ∈ rdComp A x from ⟨x,rdRefl A x⟩))
    exact ⟨_,_,_,w⟩
  let f (x : V) := Classical.choose (hh x)
  have hf (x : V) : ∃ n k, rdWalk A x (rdRoot A x) n k (f x) := Classical.choose_spec (hh x)
  refine ⟨f, ?_,?_⟩
  · intro x; obtain ⟨_,_,w⟩ := hf x; exact w.pm g
  · intro x y h
    have hr : rdRoot A y = rdRoot A x := by
      unfold rdRoot
      congr 1
      exact funext fun a => propext (Set.ext_iff.mp (rdCompEq g ⟨_,_,_,rdOne h⟩) a)
    obtain ⟨_,_,w⟩ := hf x
    obtain ⟨_,_,v⟩ := hf y
    rw [hr] at v
    have he := b _ _ _ _ ((rdWalk.step h v).append (w.rev g))
    calc
      A x y = (A x y * f y * f x) * (f x * f y) := by
        rw [show A x y * f y * f x * (f x * f y) = A x y * (f x*f x) * (f y*f y) by ring,
          (w.pm g).sq,(v.pm g).sq,mul_one,mul_one]
      _ = f x * f y := by rw [he,one_mul]




theorem rdWalk.parity (w : rdWalk A x y n k t) (g : rdGraph A) : t = (-1)^k := by
  induction w with
  | stop => simp
  | @step x y z m k t e v ih =>
    rw [ih,pow_add]
    rcases g.sign x y e with h|h <;> norm_num [h,mul_comm]
theorem rdEven (k : ℕ) : (-1 : ℝ)^k = 1 ↔ Even k := neg_one_pow_eq_one_iff_even (by norm_num)

def rdBranch39 : Prop := ∀ (V : Type) [Fintype V] (A : Matrix V V ℝ), rdGraph A →
  ∀ x n k t, rdWalk A x x n k t → (t = 1 ↔ Even k)
theorem rdProofBranch39 : rdBranch39 := by
  intro V _ A g x n k t w
  rw [w.parity g,rdEven]

theorem rdWalk.flip (w : rdWalk A x y n k t) : ∃ l, rdWalk (-A) x y n l ((-1)^n * t) := by
  induction w with
  | stop => exact ⟨0,by simpa using rdWalk.stop (A := -A) _⟩
  | @step x y z m k t e v ih =>
    obtain ⟨l,h⟩ := ih
    have e' : (-A) x y ≠ 0 := by simpa using e
    rw [show (-1 : ℝ)^(m+1) * (A x y * t) = (-A) x y * ((-1)^m * t) by
      rw [Matrix.neg_apply,pow_succ]; ring]
    exact ⟨_,rdWalk.step e' h⟩

def rdBip (A : Matrix V V ℝ) : Prop := ∀ x n k t, rdWalk A x x n k t → Even n
theorem rdFlipSame (h : rdPM t) : (-1 : ℝ)^n * t = t ↔ Even n := by
  rw [← rdEven]
  exact ⟨fun he => mul_right_cancel₀ h.nz (he.trans (one_mul t).symm),fun he => by rw [he,one_mul]⟩

theorem rdBip.neg (b : rdBip A) : rdBip (-A) := by
  intro x n k t w
  obtain ⟨_,v⟩ := w.flip
  rw [neg_neg] at v
  exact b _ _ _ _ v

theorem rdBip.flip (b : rdBip A) (h : rdBal A) : rdBal (-A) := by
  intro x n k t w
  obtain ⟨_,v⟩ := w.flip
  rw [neg_neg] at v
  have ht := h _ _ _ _ v
  rwa [(rdEven _).mpr (b.neg _ _ _ _ w),one_mul] at ht

def rdBranch5 : Prop := ∀ (V : Type) [Fintype V] (A : Matrix V V ℝ), rdGraph A →
    (rdBal A ∧ rdBal (-A) ↔ rdBip A ∧ (rdBal A ∨ rdBal (-A)))
theorem rdProofBranch5 : rdBranch5 := by
  intro V _ A g
  constructor
  · rintro ⟨b,d⟩
    refine ⟨?_,Or.inl b⟩
    intro x n k t w
    obtain ⟨_,v⟩ := w.flip
    exact (rdFlipSame (w.pm g)).mp ((d _ _ _ _ v).trans (b _ _ _ _ w).symm)
  · rintro ⟨h,b|b⟩
    · exact ⟨b,h.flip b⟩
    · exact ⟨by simpa using h.neg.flip b,b⟩

def claim_47 : Prop := ∀ (V : Type) [Fintype V] (A : Matrix V V ℝ), rdGraph A →
  (∀ x n k t, rdWalk A x x n k t → (∃ l, rdWalk (-A) x x n l ((-1)^n * t)) ∧
    ((-1)^n * t = t ↔ Even n)) ∧
  ((∃ x n k t, rdWalk A x x n k t ∧ Odd n) → ¬(rdBal A ∧ rdBal (-A))) ∧
  (rdBip A → (rdBal A ↔ rdBal (-A)))
theorem prove_claim_47 : claim_47 := by
  intro V _ A g
  refine ⟨fun _ _ _ _ w => ⟨w.flip,rdFlipSame (w.pm g)⟩,?_,?_⟩
  · rintro ⟨x,n,k,t,w,o⟩ h
    exact (Nat.not_even_iff_odd.mpr o) (((rdProofBranch5 V A g).mp h).1 _ _ _ _ w)
  · intro b
    exact ⟨b.flip,fun h => by simpa using b.neg.flip h⟩

variable [Fintype V] [DecidableEq V]
noncomputable def rdSwitch (A : Matrix V V ℝ) (f : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal f * A * Matrix.diagonal f
theorem rdSwitch_apply (A : Matrix V V ℝ) (f : V → ℝ) (x y : V) :
    rdSwitch A f x y = f x * A x y * f y := by
  simp [rdSwitch,Matrix.diagonal_mul,Matrix.mul_diagonal]
theorem rdLabel.eq {f : V → ℝ} (h : rdLabel A f) (g : rdGraph A) :
    rdSwitch A f = rdAbs A := by
  ext x y
  rw [rdSwitch_apply]
  change _ = |A x y|
  by_cases e : A x y = 0
  · simp [e]
  · rw [(g.sign x y e).abs,h.2 x y e,←mul_assoc,(h.1 x).sq,one_mul,(h.1 y).sq]

theorem rdSwitched (g : rdGraph A) (f : V → ℝ) (hf : ∀ x, rdPM (f x))
    (h : ∀ x y, 0 ≤ rdSwitch A f x y) : rdLabel A f := by
  refine ⟨hf,?_⟩
  intro x y e
  have hi := h x y
  rw [rdSwitch_apply] at hi
  have he := (((hf x).mul (g.sign x y e)).mul (hf y)).eqone hi
  calc
    A x y = (f x * A x y * f y) * (f x * f y) := by
      rw [show f x * A x y * f y * (f x * f y) = A x y * (f x * f x) * (f y * f y) by ring,
          (hf x).sq,(hf y).sq,mul_one,mul_one]
    _ = f x * f y := by rw [he,one_mul]

def claim_1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Matrix V V ℝ), rdGraph A →
  (rdBal A ↔ ∃ f, (∀ x, rdPM (f x)) ∧ ∀ x y, 0 ≤ rdSwitch A f x y) ∧
  ∀ f, (∀ x, rdPM (f x)) → (∀ x y, 0 ≤ rdSwitch A f x y) → rdSwitch A f = rdAbs A
theorem prove_claim_1 : claim_1 := by
  intro V _ _ A g
  refine ⟨⟨?_,?_⟩,fun f hf h => (rdSwitched g f hf h).eq g⟩
  · intro b
    obtain ⟨f,h⟩ := b.labels g
    exact ⟨f,h.1,fun x y => by rw [h.eq g]; exact abs_nonneg _⟩
  · rintro ⟨f,h,e⟩
    exact (rdSwitched g f h e).bal



def rdSimilar (A B : Matrix V V ℝ) : Prop :=
  ∃ U W : Matrix V V ℝ, U*W = 1 ∧ W*U = 1 ∧ U*A*W = B
theorem rdSimilar.pow {B : Matrix V V ℝ} (h : rdSimilar A B) (n : ℕ) :
    rdSimilar (A^n) (B^n) := by
  obtain ⟨U,W,u,w,rfl⟩ := h
  refine ⟨U,W,u,w,?_⟩
  induction n with
  | zero => simp [u]
  | succ n ih =>
    rw [pow_succ, pow_succ,← ih, Matrix.mul_assoc (U * A^n) W,
        ←Matrix.mul_assoc W,←Matrix.mul_assoc W,w,one_mul]
    simp only [Matrix.mul_assoc]
theorem rdSimilar.trace {B : Matrix V V ℝ} (h : rdSimilar A B) : A.trace = B.trace := by
  obtain ⟨U,W,u,w,rfl⟩ := h
  rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,w,one_mul]
theorem rdBal.sim (g : rdGraph A) (b : rdBal A) : rdSimilar A (rdAbs A) := by
  obtain ⟨f,h⟩ := b.labels g
  have e : Matrix.diagonal f * Matrix.diagonal f = 1 := by
    ext i j
    by_cases he : i = j
    · subst j; simp [Matrix.diagonal_mul,(h.1 i).sq]
    · simp [Matrix.diagonal_mul,Matrix.diagonal_apply_ne _ he,Matrix.one_apply_ne he]
  exact ⟨_,_,e,e,h.eq g⟩

theorem rdEqSum (f h : V → ℝ) (he : ∑ i, f i = ∑ i, h i) (hl : ∀ i, f i ≤ h i)
    (j : V) : f j = h j := by
  by_contra ne
  exact he.not_lt (Finset.sum_lt_sum (fun i _ => hl i)
      ⟨j, Finset.mem_univ j,lt_of_le_of_ne (hl j) ne⟩)

theorem rdBounds (g : rdGraph A) (n : ℕ) (x y : V) (s : ℝ) (hs : rdPM s) :
    s * (A^n) x y ≤ (rdAbs A ^ n) x y ∧
    (s * (A^n) x y = (rdAbs A ^ n) x y → ∀ k t, rdWalk A x y n k t → t = s) := by
  induction n generalizing x s with
  | zero =>
    constructor
    · by_cases he : x = y
      · subst y; rcases hs with h | h <;> norm_num [h]
      · simp [Matrix.one_apply_ne he]
    · rintro e k t w
      cases w
      simpa using e.symm
  | succ n ih =>
    have hl (i : V) : s * (A x i * (A^n) i y) ≤ rdAbs A x i * (rdAbs A ^ n) i y := by
      by_cases he : A x i = 0
      · simp [rdAbs,he]
      · change _ ≤ |A x i| * _
        rw [←mul_assoc,(g.sign x i he).abs,one_mul]
        exact (ih i _ (hs.mul (g.sign x i he))).1
    rw [pow_succ',pow_succ',Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    constructor
    · exact Finset.sum_le_sum fun i _ => hl i
    · intro h k t w
      cases w with
      | @step x i z _ _ t he v =>
        have eq := rdEqSum _ _ h hl i
        change s * (A x i * (A^n) i y) = |A x i| * _ at eq
        rw [←mul_assoc,(g.sign x i he).abs,one_mul] at eq
        rw [(ih i _ (hs.mul (g.sign x i he))).2 eq _ _ v,
            mul_left_comm,(g.sign x i he).sq,mul_one]

/- Acharya's criterion in the printed language of eigenvalues with multiplicity. -/
theorem srTracePower {V : Type} [Fintype V] [DecidableEq V] (M : SgM V)
    (h : M.IsHermitian) (n : ℕ) :
    ((sgSpec M).map (fun x => x ^ n)).sum = (M^n).trace := by
  let U := h.eigenvectorUnitary
  let f : V → ℝ := RCLike.ofReal ∘ h.eigenvalues
  have e : M = (U : SgM V) * diagonal f * star (U : SgM V) := by
    simpa only [Unitary.conjStarAlgAut_apply] using h.spectral_theorem
  have sim : rdSimilar (diagonal f) M := ⟨U,star (U : SgM V),U.property.2,U.property.1,e.symm⟩
  rw [← (sim.pow n).trace, Matrix.diagonal_pow,sgSpec,h.roots_charpoly_eq_eigenvalues,
      Multiset.map_map, Matrix.trace_diagonal]
  change (∑ i : V, h.eigenvalues i ^ n) = ∑ i : V, f i ^ n
  simp [f]

def claim_3 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Matrix V V ℝ), rdGraph A →
  (rdBal A ↔ sgSpec A = sgSpec (rdAbs A))
theorem prove_claim_3 : claim_3 := by
  intro V _ _ A g
  constructor
  · intro b
    obtain ⟨U,W,_,w,e⟩ := b.sim g
    unfold sgSpec
    rw [←e, Matrix.charpoly_mul_comm, ←Matrix.mul_assoc, w, one_mul]
  intro h x n k t w
  have a : A.IsHermitian := by ext i j; simpa using g.sym j i
  have b : (rdAbs A).IsHermitian := by ext i j; simp [rdAbs,g.sym j i]
  have htrace : ∑ i, (A^n) i i = ∑ i, (rdAbs A ^ n) i i := by
    change (A^n).trace = (rdAbs A ^ n).trace
    rw [←srTracePower A a n, ←srTracePower (rdAbs A) b n,h]
  have hle (i : V) : (A^n) i i ≤ (rdAbs A ^ n) i i := by
    simpa using (rdBounds g n i i 1 (Or.inl rfl)).1
  exact (rdBounds g n x x 1 (Or.inl rfl)).2 (by rw [one_mul];exact rdEqSum _ _ htrace hle x) k t w



variable {I : Type} {X : I → Type}
def rdBasis (B : Finset (I → Bool)) : Prop :=
  (∀ i, ∃ b ∈ B, b i = true) ∧ (∀ b ∈ B, ∃ i, b i = true)
def rdEdge (P : ∀ i, Matrix (X i) (X i) ℝ) (b : I → Bool) (u v : ∀ i, X i) : Prop :=
  ∀ i, if b i then P i (u i) (v i) ≠ 0 else u i = v i
variable [DecidableEq I] [Fintype I] [∀ i, DecidableEq (X i)]
def rdDiff (u v : ∀ i, X i) (i : I) : Bool := decide (u i ≠ v i)
def rdUnit (i j : I) : Bool := decide (j = i)
def rdCart (I : Type) [DecidableEq I] [Fintype I] : Finset (I → Bool) :=
  Finset.univ.image rdUnit
def rdWeight (b : I → Bool) : ℕ := (Finset.univ.filter fun i => b i).card
noncomputable def rdNE (P : ∀ i, Matrix (X i) (X i) ℝ) (B : Finset (I → Bool)) :
    Matrix (∀ i, X i) (∀ i, X i) ℝ := Matrix.of fun u v =>
  if rdDiff u v ∈ B then ∏ i, if rdDiff u v i then P i (u i) (v i) else 1 else 0
variable {P : ∀ i, Matrix (X i) (X i) ℝ} {B : Finset (I → Bool)}
  {b : I → Bool} {a c : ∀ i, X i}
theorem rdEdge.diff (e : rdEdge P b a c) (g : ∀ i, rdGraph (P i)) : rdDiff a c = b := by
  funext i
  have h := e i
  cases he : b i with
  | false => simp [he] at h; simp [rdDiff,h]
  | true =>
    simp [he] at h
    have hn : a i ≠ c i := fun t => h (by rw [t,(g i).diag])
    simp [rdDiff,hn]

def claim_9 : Prop := ∀ (I : Type) [Fintype I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (P : ∀ i, Matrix (X i) (X i) ℝ),
  (∀ i, rdGraph (P i)) → ∀ b d, b ≠ d → ∀ u v, ¬ (rdEdge P b u v ∧ rdEdge P d u v)
theorem prove_claim_9 : claim_9 := by
  classical
  intro I _ _ X _ _ P g b d h u v e
  exact h ((e.1.diff g).symm.trans (e.2.diff g))

-- The disjointness argument considers edges of the union of the summands.
def srEdgeReading : Prop := ∀ (I : Type) [Fintype I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
  (P : ∀ i, Matrix (X i) (X i) ℝ), (∀ i, rdGraph (P i)) →
  ∀ u v, (∃ d, rdEdge P d u v) →
    (∀ b, rdEdge P b u v ↔ rdDiff u v = b) ∧ ∃! b, rdEdge P b u v
theorem srEdgeReadingProof : srEdgeReading := by
  classical
  rintro I _ _ X _ _ _ P g u v ⟨d,hd⟩
  have e := hd.diff g
  refine ⟨fun b => ⟨fun hb => hb.diff g,?_⟩, d, hd, fun b hb => (hb.diff g).symm.trans e⟩
  intro h
  rw [← h, e]
  exact hd

-- The unqualified biconditional for arbitrary vertex pairs fails, even for one factor.
def srAllPairs : Prop := ∀ (I : Type) [Fintype I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
  (P : ∀ i, Matrix (X i) (X i) ℝ), (∀ i, rdGraph (P i)) →
  ∀ u v b, rdEdge P b u v ↔ rdDiff u v = b
theorem srNonedge : ¬srAllPairs := by
  intro h
  let P : ∀ _i : Fin 1, Matrix (Fin 2) (Fin 2) ℝ := fun _ => 0
  have g : ∀ i, rdGraph (P i) := by
    intro i
    constructor <;> simp [P]
  have e := (h (Fin 1) (fun _ => Fin 2) P g (fun _ => 0) (fun _ => 1) _).mpr rfl 0
  norm_num [rdDiff,P] at e

theorem rdCart_mem (i : I) : rdUnit i ∈ rdCart I := Finset.mem_image_of_mem _ (Finset.mem_univ _)
theorem rdCart_basis (I : Type) [Fintype I] [DecidableEq I] : rdBasis (rdCart I) := by
  constructor
  · exact fun i => ⟨_,rdCart_mem i,by simp [rdUnit]⟩
  · intro b h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨i,by simp [rdUnit]⟩

theorem rdNE_edge (he : rdNE P B a c ≠ 0) : rdDiff a c ∈ B ∧ rdEdge P (rdDiff a c) a c := by
  simp only [rdNE,Matrix.of_apply] at he
  have h : rdDiff a c ∈ B := by by_contra t; simp [t] at he
  rw [if_pos h] at he
  refine ⟨h,?_⟩
  intro i
  split
  next t =>
    intro e
    exact he (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_pos t,e]))
  next t => simpa [rdDiff] using t

theorem rdPM.prod (f : I → ℝ) (h : ∀ i, rdPM (f i)) : rdPM (∏ i, f i) := by
  have h' (s : Finset I) : rdPM (∏ i ∈ s, f i) := by
    induction s using Finset.induction with
    | empty => left; simp
    | @insert i s e ih => rw [Finset.prod_insert e];exact (h i).mul ih
  exact h' _
theorem rdNE_graph (g : ∀ i, rdGraph (P i)) (hb : rdBasis B) : rdGraph (rdNE P B) := by
  constructor
  · intro a
    by_contra h
    obtain ⟨i,hi⟩ := hb.2 _ (rdNE_edge h).1
    simp [rdDiff] at hi
  · intro a c
    have e : rdDiff a c = rdDiff c a := by funext i; simp [rdDiff,ne_comm]
    simp only [rdNE,Matrix.of_apply,e]
    split
    · apply Finset.prod_congr rfl
      intro i _
      rw [(g i).sym (a i) (c i)]
    · rfl
  · intro a c h
    obtain ⟨hm,he⟩ := rdNE_edge h
    simp only [rdNE,Matrix.of_apply,if_pos hm]
    apply rdPM.prod
    intro i
    have hi := he i
    split
    next t => exact (g i).sign _ _ (by simpa [t] using hi)
    next => exact Or.inl rfl

theorem rdNE_abs (P : ∀ i, Matrix (X i) (X i) ℝ) (B : Finset (I → Bool)) :
    rdAbs (rdNE P B) = rdNE (fun i => rdAbs (P i)) B := by
  ext a c
  simp only [rdAbs,rdNE,Matrix.of_apply]
  split
  · rw [Finset.abs_prod]
    apply Finset.prod_congr rfl
    intro i _
    split <;> simp
  · exact abs_zero

def claim_52 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
  (P : ∀ i, Matrix (X i) (X i) ℝ) (B : Finset (I → Bool)),
  (∀ i, rdGraph (P i)) → rdBasis B → rdAbs (rdNE P B) = rdNE (fun i => rdAbs (P i)) B
theorem prove_claim_52 : claim_52 := by
  intro I _ _ _ X _ _ _ P B _ _
  exact rdNE_abs P B

noncomputable def prUnsigned55 (P : ∀ i, Matrix (X i) (X i) ℝ) (B : Finset (I → Bool)) :
    Matrix (∀ i, X i) (∀ i, X i) ℝ := by
  classical
  exact Matrix.of fun u v => if ∃ b ∈ B, rdEdge P b u v then 1 else 0

theorem prUnderlying55 (g : ∀ i, rdGraph (P i)) (hb : rdBasis B) :
    rdAbs (rdNE P B) = prUnsigned55 P B := by
  classical
  ext u v
  simp only [rdAbs,prUnsigned55,Matrix.of_apply]
  split
  next e =>
    obtain ⟨b,hbnd,he⟩ := e
    apply rdPM.abs
    apply (rdNE_graph g hb).sign
    simp only [rdNE,Matrix.of_apply,he.diff g,if_pos hbnd]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    split
    next h => simpa [h] using he i
    next => exact one_ne_zero
  next e =>
    rw [abs_eq_zero]
    by_contra hn
    exact e ⟨_,rdNE_edge hn⟩

def claim_55 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
  (P : ∀ i, Matrix (X i) (X i) ℝ) (B : Finset (I → Bool)),
  (∀ i, rdGraph (P i)) → rdBasis B →
  rdNE (fun i => rdAbs (P i)) B = rdAbs (rdNE P B) ∧
  rdNE (fun i => rdAbs (P i)) B = prUnsigned55 P B
theorem prove_claim_55 : claim_55 := by
  intro I _ _ _ X _ _ _ P B g hb
  exact ⟨(rdNE_abs P B).symm,(rdNE_abs P B).symm.trans (prUnderlying55 g hb)⟩


theorem rdNE_bal (g : ∀ i, rdGraph (P i)) (h : ∀ i, rdBal (P i)) : rdBal (rdNE P B) := by
  choose f hf using fun i => (h i).labels (g i)
  apply rdLabel.bal (f := fun a => ∏ i, f i (a i))
  constructor
  · intro a; exact rdPM.prod _ fun i => (hf i).1 _
  · intro a c e
    obtain ⟨hm,he⟩ := rdNE_edge e
    simp only [rdNE,Matrix.of_apply,if_pos hm]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hi := he i
    split
    next t => exact (hf i).2 _ _ (by simpa [t] using hi)
    next t =>
      have eq : a i = c i := by simpa [t] using hi
      rw [eq,((hf i).1 _).sq]

theorem rdNE_slice (a : ∀ i, X i) (i : I) (hi : rdUnit i ∈ B) {x y : X i} (h : x ≠ y) :
    rdNE P B (Function.update a i x) (Function.update a i y) = P i x y := by
  have eq : rdDiff (Function.update a i x) (Function.update a i y) = rdUnit i := by
    funext j
    by_cases e : j = i
    · subst j; simp [rdDiff,rdUnit,h]
    · simp [rdDiff,rdUnit,e]
  simp only [rdNE,Matrix.of_apply,eq,if_pos hi]
  rw [Finset.prod_eq_single i]
  · simp [rdUnit]
  · intro j _ e; simp [rdUnit,e]
  · simp

theorem rdNE_factor [∀ i, Nonempty (X i)] (g : ∀ i, rdGraph (P i)) (hb : rdBasis B)
    (h : rdBal (rdNE P B)) (i : I) (hi : rdUnit i ∈ B) : rdBal (P i) := by
  obtain ⟨f,hf⟩ := h.labels (rdNE_graph g hb)
  let a (j : I) : X j := Classical.choice (inferInstance : Nonempty (X j))
  apply rdLabel.bal (f := fun x => f (Function.update a i x))
  constructor
  · intro x; exact hf.1 _
  · intro x y e
    have hn : x ≠ y := fun t => e (by rw [t,(g i).diag])
    rw [← rdNE_slice (P := P) a i hi hn]
    apply hf.2
    rwa [rdNE_slice a i hi hn]

def claim_12 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
  (P : ∀ i, Matrix (X i) (X i) ℝ) (B : Finset (I → Bool)),
  (∀ i, rdGraph (P i)) → rdBasis B →
  ((∀ i, rdBal (P i)) → rdBal (rdNE P B)) ∧
  ∀ i, rdUnit i ∈ B → ¬ rdBal (P i) → ¬ rdBal (rdNE P B)
theorem prove_claim_12 : claim_12 := by
  intro I _ _ _ X _ _ _ P B g hb
  exact ⟨rdNE_bal g,fun i hi h e => h (rdNE_factor g hb e i hi)⟩

def rdSpec (A : Matrix V V ℝ) (f : V → ℝ) : Prop := rdSimilar A (Matrix.diagonal f)
noncomputable def rdNorm (f : V → ℝ) : ℝ := ∑ x, |f x|
def rdEnergy (A : Matrix V V ℝ) (s : ℝ) : Prop := ∃ f, rdSpec A f ∧ rdNorm f = s
theorem rdSimilar.sym {B : Matrix V V ℝ} (h : rdSimilar A B) : rdSimilar B A := by
  obtain ⟨U,W,u,w,rfl⟩ := h
  exact ⟨W,U,w,u,by rw [←Matrix.mul_assoc,←Matrix.mul_assoc,w,one_mul,Matrix.mul_assoc,w,mul_one]⟩
theorem rdSimilar.trans {B C : Matrix V V ℝ} (h : rdSimilar A B) (h' : rdSimilar B C) :
    rdSimilar A C := by
  obtain ⟨U,W,u,w,rfl⟩ := h
  obtain ⟨D,E,d,e,rfl⟩ := h'
  refine ⟨D*U,W*E,?_,?_,?_⟩
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc U,u,one_mul,d]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc E,e,one_mul,w]
  · simp only [Matrix.mul_assoc]
theorem rdSimilar.energy {B : Matrix V V ℝ} (h : rdSimilar A B) :
    rdEnergy A = rdEnergy B := by
  funext s
  apply propext
  constructor
  · rintro ⟨f,hf,rfl⟩;exact ⟨f,h.sym.trans hf,rfl⟩
  · rintro ⟨f,hf,rfl⟩;exact ⟨f,h.trans hf,rfl⟩

def claim_13 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
  (P : ∀ i, Matrix (X i) (X i) ℝ), (∀ i, rdGraph (P i)) →
  let M := rdNE P (rdCart I)
  (rdBal M ↔ ∀ i, rdBal (P i)) ∧ (rdBal M ↔ sgSpec M = sgSpec (rdAbs M)) ∧
  (rdBal M → rdEnergy M = rdEnergy (rdAbs M))
theorem prove_claim_13 : claim_13 := by
  intro I _ _ _ X _ _ _ P g M
  have hM : rdGraph M := rdNE_graph g (rdCart_basis I)
  exact ⟨⟨fun h i => rdNE_factor g (rdCart_basis I) h i (rdCart_mem i),rdNE_bal g⟩,
    prove_claim_3 _ M hM,fun h => (h.sim hM).energy⟩

theorem rdNE_flip (P : ∀ i, Matrix (X i) (X i) ℝ) (p : ℕ) (h : ∀ b ∈ B, rdWeight b = p) :
    rdNE (fun i => -P i) B = ((-1 : ℝ)^p) • rdNE P B := by
  ext a c
  simp only [rdNE,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.neg_apply]
  split
  next t =>
    rw [← h _ t,rdWeight,← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    split <;> simp
  next => simp

theorem rdUnit_weight (i : I) : rdWeight (rdUnit i) = 1 := by
  have h : (Finset.univ.filter fun j => rdUnit i j) = {i} := by ext j;simp [rdUnit]
  rw [rdWeight,h,Finset.card_singleton]

def claim_54 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
  (P : ∀ i, Matrix (X i) (X i) ℝ) (B : Finset (I → Bool)),
  (∀ i, rdGraph (P i)) → rdBasis B →
  (∀ p : ℕ, 1 ≤ p → (∀ b ∈ B, rdWeight b = p) →
    rdNE (fun i => -P i) B = ((-1 : ℝ)^p) • rdNE P B) ∧
  rdNE (fun i => -P i) (rdCart I) = -rdNE P (rdCart I)
theorem prove_claim_54 : claim_54 := by
  intro I _ _ _ X _ _ _ P B g hb
  refine ⟨fun p _ => rdNE_flip P p,?_⟩
  have hw : ∀ b ∈ rdCart I, rdWeight b = 1 := by
    intro b h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact rdUnit_weight i
  simpa using rdNE_flip P 1 hw

def claim_59 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
  (B : Finset (I → Bool)), rdBasis B → ((∀ b ∈ B, rdWeight b ≤ 1) ↔ B = rdCart I)
theorem prove_claim_59 : claim_59 := by
  intro I _ _ _ B h
  constructor
  · intro hw
    have same (b : I → Bool) (hb : b ∈ B) (i : I) (hi : b i = true) : b = rdUnit i := by
      funext j
      by_cases e : j = i
      · subst j; simp [rdUnit,hi]
      · have hj : b j ≠ true := fun t => e
          (Finset.card_le_one.mp (hw b hb) j (by simp [t]) i (by simp [hi]))
        simp [rdUnit,e,hj]
    ext b
    constructor
    · intro t
      obtain ⟨i,hi⟩ := h.2 _ t
      rw [same b t i hi]; exact rdCart_mem _
    · intro t
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp t
      obtain ⟨b,hb,hi⟩ := h.1 i
      rwa [← same b hb i hi]
  · rintro rfl b hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
    exact (rdUnit_weight i).le



variable [∀ i, Fintype (X i)]

noncomputable def rdTensor (P : ∀ i, Matrix (X i) (X i) ℝ) : Matrix (∀ i, X i) (∀ i, X i) ℝ :=
  Matrix.of fun u v => ∏ i, P i (u i) (v i)
noncomputable def rdTM (P : ∀ i, Matrix (X i) (X i) ℝ) (b : I → Bool) :
    Matrix (∀ i, X i) (∀ i, X i) ℝ := rdTensor fun i => if b i then P i else 1
noncomputable def rdTV (f : ∀ i, X i → ℝ) (b : I → Bool) (u : ∀ i, X i) :=
  ∏ i, if b i then f i (u i) else 1

theorem rdTM_zero (g : ∀ i, rdGraph (P i)) (h : b ≠ rdDiff a c) : rdTM P b a c = 0 := by
  have hn : ¬∀ i, b i = rdDiff a c i := fun t => h (funext t)
  obtain ⟨i,hi⟩ := not_forall.mp hn
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  by_cases e : a i = c i
  · have he : b i = true := by simpa [rdDiff,e] using hi
    simp [he,e,(g i).diag]
  · have he : b i = false := by simpa [rdDiff,e] using hi
    simp [he,Matrix.one_apply_ne e]

theorem rdNE_sum (g : ∀ i, rdGraph (P i)) :
    rdNE P B = ∑ b ∈ B, rdTM P b := by
  ext a c
  rw [Matrix.sum_apply]
  by_cases h : rdDiff a c ∈ B
  · rw [Finset.sum_eq_single_of_mem _ h]
    · simp only [rdNE,Matrix.of_apply,if_pos h,rdTM,rdTensor]
      apply Finset.prod_congr rfl
      intro i _
      by_cases t : a i = c i <;> simp [rdDiff,t,Matrix.one_apply]
    · intro b _ e; exact rdTM_zero g e
  · have he : rdNE P B a c = 0 := by simp [rdNE,h]
    rw [he,eq_comm]
    exact Finset.sum_eq_zero fun b hb => rdTM_zero g (fun e => h (e ▸ hb))

theorem rdTensor_mul (P Q : ∀ i, Matrix (X i) (X i) ℝ) :
    rdTensor P * rdTensor Q = rdTensor fun i => P i * Q i := by
  ext a c
  simp only [rdTensor,Matrix.of_apply,Matrix.mul_apply,←Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => P i (a i) y * Q i y (c i))).symm

theorem rdTensor_diag (f : ∀ i, X i → ℝ) :
    rdTensor (fun i => Matrix.diagonal (f i)) = Matrix.diagonal (fun u => ∏ i, f i (u i)) := by
  ext a c
  by_cases e : a = c
  · subst c;simp [rdTensor]
  · rw [Matrix.diagonal_apply_ne _ e]
    obtain ⟨i,hi⟩ := not_forall.mp (fun h => e (funext h))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

theorem rdTensor_one (X : I → Type) [∀ i, DecidableEq (X i)] [∀ i, Fintype (X i)] :
    rdTensor (fun i => (1 : Matrix (X i) (X i) ℝ)) = 1 := by
  simpa using rdTensor_diag (fun i (_ : X i) => (1 : ℝ))

theorem rdTM_diag (f : ∀ i, X i → ℝ) (b : I → Bool) :
    rdTM (fun i => Matrix.diagonal (f i)) b = Matrix.diagonal (rdTV f b) := by
  have h (i : I) : (if b i then Matrix.diagonal (f i) else 1) =
      Matrix.diagonal (fun x => if b i then f i x else 1) := by
    cases b i <;> simp
  unfold rdTM
  simp_rw [h]
  exact rdTensor_diag _
theorem rdSpec_sum {f : ∀ i, X i → ℝ} (hs : ∀ i, rdSpec (P i) (f i)) (B : Finset (I → Bool)) :
    rdSpec (∑ b ∈ B, rdTM P b) (fun u => ∑ b ∈ B, rdTV f b u) := by
  choose U W hu hw hm using hs
  have uw : rdTensor U * rdTensor W = 1 := by rw [rdTensor_mul];simp_rw [hu];exact rdTensor_one X
  have wu : rdTensor W * rdTensor U = 1 := by rw [rdTensor_mul];simp_rw [hw];exact rdTensor_one X
  refine ⟨rdTensor U,rdTensor W,uw,wu,?_⟩
  have conj (b : I → Bool) :
      rdTensor U * rdTM P b * rdTensor W = Matrix.diagonal (rdTV f b) := by
    rw [← rdTM_diag,rdTM,rdTM,rdTensor_mul,rdTensor_mul]
    congr 1
    funext i
    cases b i <;> simp [hm,hu]
  rw [Finset.mul_sum,Finset.sum_mul]
  simp_rw [conj]
  ext a c
  rw [Matrix.sum_apply]
  by_cases h : a = c
  · subst c; simp
  · simp [Matrix.diagonal_apply_ne _ h]

theorem rdCart_sum (m : (I → Bool) → ℝ) :
    ∑ b ∈ rdCart I, m b = ∑ i, m (rdUnit i) := by
  apply Finset.sum_image
  intro i _ j _ e
  have h := congrFun e i
  simpa [rdUnit] using h.symm

theorem rdCart_mat (P : ∀ i, Matrix (X i) (X i) ℝ) :
    ∑ b ∈ rdCart I, rdTM P b = ∑ i, rdTM P (rdUnit i) := by
  ext a c
  rw [Matrix.sum_apply,Matrix.sum_apply]
  exact rdCart_sum _
theorem rdUnit_tv (f : ∀ i, X i → ℝ) (i : I) (u : ∀ i, X i) :
    rdTV f (rdUnit i) u = f i (u i) := by
  rw [rdTV,Finset.prod_eq_single i]
  · simp [rdUnit]
  · intro j _ e;simp [rdUnit,e]
  · simp
theorem rdCart_spec {f : ∀ i, X i → ℝ} (hs : ∀ i, rdSpec (P i) (f i)) :
    rdSpec (∑ i, rdTM P (rdUnit i)) (fun u => ∑ i, f i (u i)) := by
  have h := rdSpec_sum hs (rdCart I)
  simp_rw [rdCart_mat,rdCart_sum,rdUnit_tv] at h
  exact h



noncomputable def rdDeg (A : Matrix V V ℝ) (x : V) : ℝ := ∑ y, |A x y|
noncomputable def rdD (A : Matrix V V ℝ) := Matrix.diagonal (rdDeg A)
noncomputable def rdL (A : Matrix V V ℝ) := rdD A - A
noncomputable def rdAvg (A : Matrix V V ℝ) := (∑ x, rdDeg A x) / Fintype.card V
theorem rdD_abs (A : Matrix V V ℝ) : rdD (rdAbs A) = rdD A := by simp [rdD,rdDeg,rdAbs]
theorem rdD_neg (A : Matrix V V ℝ) : rdD (-A) = rdD A := by simp [rdD,rdDeg]
def rdBranch40 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Matrix V V ℝ), rdGraph A →
  (Matrix.of fun x y => if A x y ≠ 0 then (1 : ℝ) else 0) = rdAbs A ∧
  rdL (rdAbs A) = rdD A - rdAbs A ∧ rdL (-rdAbs A) = rdD A + rdAbs A
theorem rdProofBranch40 : rdBranch40 := by
  intro V _ _ A g
  refine ⟨?_, by rw [rdL,rdD_abs], by rw [rdL,rdD_neg,rdD_abs,sub_neg_eq_add]⟩
  ext x y
  by_cases h : A x y = 0
  · simp [h,rdAbs]
  · simp [h,rdAbs,(g.sign x y h).abs]
def rdBranch41 : Prop := ∀ (V : Type) [Fintype V] (A : Matrix V V ℝ), rdGraph A →
  (Matrix.of fun x y => if A x y ≠ 0 then -A x y else 0) = -A ∧ rdAbs (-A) = rdAbs A
theorem rdProofBranch41 : rdBranch41 := by
  intro V _ A g
  constructor
  · ext x y; by_cases h : A x y = 0 <;> simp [h]
  · simp [rdAbs]
def rdBranch73 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Matrix V V ℝ), rdGraph A →
  rdL (rdAbs A) + rdL (-rdAbs A) = 2 • rdD A
theorem rdProofBranch73 : rdBranch73 := by
  intro V _ _ A g
  rw [rdL,rdL,rdD_abs,rdD_neg,rdD_abs,two_smul,sub_neg_eq_add]
  rw [sub_eq_add_neg,add_add_add_comm,neg_add_cancel,add_zero]

theorem rdNE_deg (g : ∀ i, rdGraph (P i)) (u : ∀ i, X i) :
    rdDeg (rdNE P B) u = ∑ b ∈ B, rdTV (fun i => rdDeg (P i)) b u := by
  change ∑ v, rdAbs (rdNE P B) u v = _
  rw [rdNE_abs,rdNE_sum (fun i => (g i).pos)]
  simp only [Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have hi (i : I) : ∑ x, (if b i then rdAbs (P i) else 1) (u i) x =
      if b i then rdDeg (P i) (u i) else 1 := by
    cases b i
    · simp [Matrix.one_apply]
    · rfl
  rw [rdTV]
  simp_rw [←hi]
  exact (Fintype.prod_sum _).symm
theorem rdNE_D (g : ∀ i, rdGraph (P i)) :
    rdD (rdNE P B) = ∑ b ∈ B, rdTM (fun i => rdD (P i)) b := by
  ext u v
  simp only [rdD,rdTM_diag,Matrix.sum_apply]
  by_cases h : u = v
  · subst v; simp [rdNE_deg g]
  · simp [Matrix.diagonal_apply_ne _ h]

theorem rdTV_avg (f : ∀ i, X i → ℝ) (b : I → Bool) [∀ i, Nonempty (X i)] :
    (∑ u, rdTV f b u) / Fintype.card (∀ i, X i) =
      ∏ i, if b i then (∑ x, f i x) / Fintype.card (X i) else 1 := by
  have e : (∑ u, rdTV f b u) = ∏ i, ∑ x, if b i then f i x else 1 :=
    (Fintype.prod_sum (fun i x => if b i then f i x else 1)).symm
  rw [e,Fintype.card_pi,Nat.cast_prod,←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases b i
  · have hn : (Fintype.card (X i) : ℝ) ≠ 0 := by positivity
    simp [hn]
  · simp

theorem rdSumDiv {J : Type} (s : Finset J) (f : J → ℝ) (d : ℝ) :
    (∑ j ∈ s, f j) / d = ∑ j ∈ s, f j / d := by
  simp only [div_eq_mul_inv,Finset.sum_mul]
theorem rdNE_avg [∀ i, Nonempty (X i)] (g : ∀ i, rdGraph (P i)) :
    rdAvg (rdNE P B) = ∑ b ∈ B, ∏ i, if b i then rdAvg (P i) else 1 := by
  simp only [rdAvg,rdNE_deg g]
  rw [Finset.sum_comm,rdSumDiv]
  exact Finset.sum_congr rfl fun b _ => rdTV_avg _ b

theorem rdCart_avg [∀ i, Nonempty (X i)] (g : ∀ i, rdGraph (P i)) :
    rdAvg (rdNE P (rdCart I)) = ∑ i, rdAvg (P i) := by
  rw [rdNE_avg g,rdCart_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.prod_eq_single i]
  · simp [rdUnit]
  · intro j _ h; simp [rdUnit,h]
  · simp

def claim_15 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
  (P : ∀ i, Matrix (X i) (X i) ℝ) (B : Finset (I → Bool)),
  (∀ i, rdGraph (P i)) → rdBasis B →
  rdD (rdNE P B) = ∑ b ∈ B, rdTM (fun i => rdD (P i)) b ∧
  rdAvg (rdNE P B) = (∑ b ∈ B, ∏ i, if b i then rdAvg (P i) else 1) ∧
  rdD (rdNE P (rdCart I)) = ∑ i, rdTM (fun j => rdD (P j)) (rdUnit i) ∧
  rdAvg (rdNE P (rdCart I)) = ∑ i, rdAvg (P i)
theorem prove_claim_15 : claim_15 := by
  intro I _ _ _ X _ _ _ P B g h
  exact ⟨rdNE_D g,rdNE_avg g,by rw [rdNE_D g,rdCart_mat],rdCart_avg g⟩

def rdDisplay : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
  (P : ∀ i, Matrix (X i) (X i) ℝ) (b : I → Bool),
  (∀ i, rdGraph (P i)) → 1 < rdWeight b →
  rdD (rdNE P {b}) - rdNE P {b} = rdTM (fun i => rdD (P i)) b - rdTM P b
theorem rdDisplayProof : rdDisplay := by
  intro I _ _ _ X _ _ _ P b g _
  rw [rdNE_D g,rdNE_sum g,Finset.sum_singleton,Finset.sum_singleton]

theorem rdTM_sub (P Q : ∀ i, Matrix (X i) (X i) ℝ) (i : I) :
    rdTM P (rdUnit i) - rdTM Q (rdUnit i) = rdTM (fun j => P j - Q j) (rdUnit i) := by
  ext u v
  have eq (P : ∀ i, Matrix (X i) (X i) ℝ) :
      rdTM P (rdUnit i) u v =
      P i (u i) (v i) * ∏ j ∈ Finset.univ.erase i, (1 : Matrix (X j) (X j) ℝ) (u j) (v j) := by
    rw [rdTM,rdTensor,Matrix.of_apply,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [rdUnit]
    · apply Finset.prod_congr rfl
      intro j h
      simp [rdUnit,(Finset.mem_erase.mp h).1]
  rw [Matrix.sub_apply,eq,eq,eq,Matrix.sub_apply,sub_mul]

theorem rdCart_L (g : ∀ i, rdGraph (P i)) :
    rdL (rdNE P (rdCart I)) = ∑ i, rdTM (fun j => rdL (P j)) (rdUnit i) := by
  rw [rdL,rdNE_D g,rdNE_sum g,rdCart_mat,rdCart_mat,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => rdTM_sub _ _ i

def prMulti16 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
  (P : ∀ i, Matrix (X i) (X i) ℝ), (∀ i, rdGraph (P i)) →
  rdL (rdNE P (rdCart I)) = (∑ i, rdTM (fun j => rdL (P j)) (rdUnit i)) ∧
  ∀ f : ∀ i, X i → ℝ, (∀ i, rdSpec (rdL (P i)) (f i)) →
  rdSpec (rdL (rdNE P (rdCart I))) (fun u => ∑ i, f i (u i))
theorem prMulti16Proof : prMulti16 := by
  intro I _ _ _ X _ _ _ P g
  refine ⟨rdCart_L g,?_⟩
  intro f hf
  rw [rdCart_L g]; exact rdCart_spec hf



def claim_16 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
  (P : ∀ i, Matrix (X i) (X i) ℝ), (∀ i, rdGraph (P i)) →
  rdL (rdNE P (rdCart I)) = (∑ i, rdTM (fun j => rdL (P j)) (rdUnit i)) ∧
  ∀ f : ∀ i, X i → ℝ, (∀ i, rdSpec (rdL (P i)) (f i)) →
  rdSpec (rdL (rdNE P (rdCart I))) (fun u => ∑ i, f i (u i)) ∧
  ∀ (first : I) (index : ∀ i, X i → ℕ),
    (∀ i, Function.Injective (index i)) →
    (∀ i x, index i x < Fintype.card (X i)) →
    ∃ lambda_jk : (∀ i, X i) → ℝ, rdSpec (rdL (rdNE P (rdCart I))) lambda_jk ∧
      ∀ (jk : ∀ i, X i) (j : ℕ), index first (jk first) = j →
        ∀ v : ∀ i, X i, (∀ i, index i (v i) = j) → lambda_jk jk = ∑ i, f i (v i)

theorem prSpecRange16 {a c : V → ℝ} (r : rdSpec A a) (s : rdSpec A c) (j : V) :
    ∃ i, c i = a j := by
  obtain ⟨U,W,_,inv,conj⟩ := rdSimilar.trans (rdSimilar.sym r) s
  have t : U * Matrix.diagonal a = Matrix.diagonal c * U := by
    rw [←conj,Matrix.mul_assoc (U * Matrix.diagonal a),inv,mul_one]
  by_contra h
  have hz (i : V) : U i j = 0 := by
    have e := congrArg (fun M : Matrix V V ℝ => M i j) t
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul] at e
    exact (mul_eq_zero.mp (show (c i - a j) * U i j = 0 by
      rw [sub_mul,← e,mul_comm,sub_self])).resolve_left (sub_ne_zero.mpr fun he => h ⟨i,he⟩)
  have k := congrArg (fun M : Matrix V V ℝ => M j j) inv
  simp [Matrix.mul_apply,hz] at k

theorem prK2Spec16 : rdSpec (rdL (sgK 2)) (fun j => if j.val = 0 then 0 else 2) := by
  refine ⟨!![1,1;1,-1],!![1/2,1/2;1/2,-1/2],?_,?_,?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_two] <;>
    norm_num [Matrix.one_apply,Matrix.diagonal_apply,
      Fin.sum_univ_two,rdL,rdD,rdDeg,sgK]

theorem refute_claim_16 : ¬ claim_16 := by
  intro h
  have g : rdGraph (sgK 2) := by
    constructor
    · intro i; simp [sgK]
    · intro i j; simp [sgK,eq_comm]
    · intro i j e
      left
      simpa [sgK] using e
  let f : Fin 2 → ℝ := fun j => if j.val = 0 then 0 else 2
  have d := (h Bool (fun _ => Fin 2) (fun _ => sgK 2) (fun _ => g)).2
    (fun _ => f) (fun _ => prK2Spec16)
  obtain ⟨lambda_jk,hs,he⟩ := d.2 false (fun _ i => i.val)
    (fun _ => Fin.val_injective) (fun _ i => by simpa using i.isLt)
  let point : Bool → Fin 2 := fun i => if i then 1 else 0
  obtain ⟨u,hu⟩ := prSpecRange16 d.1 hs point
  rw [he u (u false).val rfl (fun _ => u false) (fun _ => rfl)] at hu
  by_cases t : u false = 0 <;> norm_num [Fintype.sum_bool,point,f,t] at hu

def rdActive (A : Matrix V V ℝ) : Prop := ∃ x y, A x y ≠ 0
def rdMixed (f : V → ℝ) : Prop := (∃ x, 0 < f x) ∧ (∃ y, f y < 0)
theorem rdMixed_of_sum {f : V → ℝ} (hz : ∑ i, f i = 0) (h : ¬ ∀ i, f i = 0) :
    rdMixed f := by
  have h0 : ∑ _i : V, (0 : ℝ) = 0 := by simp
  constructor
  · by_contra hp
    exact h fun i => rdEqSum f (fun _ => 0) (hz.trans h0.symm)
      (fun j => le_of_not_gt fun t => hp ⟨j,t⟩) i
  · by_contra hn
    exact h fun i => (rdEqSum (fun _ => 0) f (h0.trans hz.symm)
      (fun j => le_of_not_gt fun t => hn ⟨j,t⟩) i).symm

theorem rdSpec_offdiag {f : V → ℝ} (h : rdSpec A f) (d : ℝ)
    (e : ∀ i, f i = d) (hne : x ≠ y) : A x y = 0 := by
  obtain ⟨U,W,hw,_,eq⟩ := rdSimilar.sym h
  rw [←eq,Matrix.mul_apply]
  have hi : (U*W) x y = 0 := by rw [hw,Matrix.one_apply_ne hne]
  rw [Matrix.mul_apply] at hi
  calc
    _ = d * ∑ i, U x i * W i y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mul_diagonal,e]
      ring
    _ = 0 := by rw [hi,mul_zero]

theorem rdSpec_trace {f : V → ℝ} (h : rdSpec A f) : ∑ i, f i = ∑ i, A i i := by
  simpa [Matrix.trace] using (rdSimilar.trace h).symm

theorem rdAdj_mixed {f : V → ℝ} (g : rdGraph A) (h : rdSpec A f) (a : rdActive A) :
    rdMixed f := by
  apply rdMixed_of_sum
  · rw [rdSpec_trace h];simp [g.diag]
  · intro e
    obtain ⟨x,y,hxy⟩ := a
    exact hxy (rdSpec_offdiag h 0 e (fun t => hxy (by rw [t,g.diag])))

def claim_56 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
  (P : ∀ i, Matrix (X i) (X i) ℝ) (B : Finset (I → Bool)) (f : ∀ i, X i → ℝ),
  (∀ i, rdGraph (P i)) → rdBasis B → 1 < B.card → (∀ i, rdActive (P i)) →
  (∀ i, rdSpec (P i) (f i)) →
  ∀ i, (∃ x, f i x ≠ 0) ∧ ∑ x, f i x = 0 ∧ rdMixed (f i)
theorem prove_claim_56 : claim_56 := by
  intro I _ _ _ X _ _ _ P B f g hb hn a hf i
  have h := rdAdj_mixed (g i) (hf i) (a i)
  obtain ⟨x,hx⟩ := h.1
  exact ⟨⟨x,hx.ne'⟩,by rw [rdSpec_trace (hf i)];simp [(g i).diag],h⟩

theorem rdL_mixed [Nonempty V] {f : V → ℝ} (g : rdGraph A)
    (h : rdSpec (rdL A) f) (a : rdActive A) :
    rdMixed (fun x => f x - rdAvg A) := by
  apply rdMixed_of_sum
  · rw [Finset.sum_sub_distrib,rdSpec_trace h]
    have hd (i : V) : rdL A i i = rdDeg A i := by simp [rdL,rdD,g.diag]
    simp only [hd,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,rdAvg]
    have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hn,sub_self]
  · intro e
    obtain ⟨x,y,hxy⟩ := a
    have hn : x ≠ y := fun t => hxy (by rw [t,g.diag])
    have he := rdSpec_offdiag h (rdAvg A) (fun i => sub_eq_zero.mp (e i)) hn
    simp [rdL,rdD,Matrix.diagonal_apply_ne _ hn,hxy] at he

theorem rdTriangleLt {J : Type} (s : Finset J) (f : J → ℝ)
    (a : ∃ j ∈ s, 0 < f j) (b : ∃ j ∈ s, f j < 0) :
    |∑ j ∈ s, f j| < ∑ j ∈ s, |f j| := by
  obtain ⟨u,hu,hpu⟩ := a
  obtain ⟨v,hv,hnv⟩ := b
  rcases le_total (0 : ℝ) (∑ j ∈ s, f j) with h|h
  · rw [abs_of_nonneg h]
    exact Finset.sum_lt_sum (fun i _ => le_abs_self _) ⟨v,hv,by rw [abs_of_neg hnv];linarith⟩
  · rw [abs_of_nonpos h,←Finset.sum_neg_distrib]
    exact Finset.sum_lt_sum (fun i _ => neg_le_abs _) ⟨u,hu,by rw [abs_of_pos hpu];linarith⟩

noncomputable def rdMean (f : V → ℝ) := rdNorm f / Fintype.card V
noncomputable def rdMix (f : ∀ i, X i → ℝ) (B : Finset (I → Bool)) (u : ∀ i, X i) : ℝ :=
  ∑ b ∈ B, rdTV f b u
noncomputable def rdTop (f : ∀ i, X i → ℝ) (B : Finset (I → Bool)) : ℝ :=
  ∑ b ∈ B, ∏ i, if b i then rdMean (f i) else 1
variable [∀ i, Nonempty (X i)]
theorem rdTop_eq (f : ∀ i, X i → ℝ) (B : Finset (I → Bool)) :
    rdTop f B = (∑ u, ∑ b ∈ B, |rdTV f b u|) / Fintype.card (∀ i, X i) := by
  rw [rdTop,Finset.sum_comm,rdSumDiv]
  apply Finset.sum_congr rfl
  intro b _
  have e (u : ∀ i, X i) : |rdTV f b u| = rdTV (fun i x => |f i x|) b u := by
    rw [rdTV,Finset.abs_prod,rdTV]
    apply Finset.prod_congr rfl
    intro i _
    cases b i <;> simp
  simp_rw [e]
  exact (rdTV_avg _ b).symm
theorem rdUpper (f : ∀ i, X i → ℝ) (B : Finset (I → Bool)) :
    rdMean (rdMix f B) ≤ rdTop f B := by
  rw [rdTop_eq,rdMean,rdNorm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
theorem rdStrict {f : ∀ i, X i → ℝ} (u : ∀ i, X i)
    (a : ∃ b ∈ B, 0 < rdTV f b u) (c : ∃ b ∈ B, rdTV f b u < 0) :
    rdMean (rdMix f B) < rdTop f B := by
  rw [rdTop_eq,rdMean,rdNorm]
  apply div_lt_div_of_pos_right _ (by positivity)
  exact Finset.sum_lt_sum (fun v _ => Finset.abs_sum_le_sum_abs _ _)
    ⟨u,Finset.mem_univ _,rdTriangleLt B (fun b => rdTV f b u) a c⟩

theorem rdCart_upper (f : ∀ i, X i → ℝ) :
    rdMean (fun u : ∀ i, X i => ∑ i, f i (u i)) ≤ ∑ i, rdMean (f i) ∧
    ((∃ i j, i ≠ j ∧ rdMixed (f i) ∧ rdMixed (f j)) →
      rdMean (fun u : ∀ i, X i => ∑ i, f i (u i)) < ∑ i, rdMean (f i)) := by
  have mix : rdMix f (rdCart I) = fun u => ∑ i, f i (u i) := by
    funext u;rw [rdMix,rdCart_sum];simp_rw [rdUnit_tv]
  have top : rdTop f (rdCart I) = ∑ i, rdMean (f i) := by
    rw [rdTop,rdCart_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.prod_eq_single i]
    · simp [rdUnit]
    · intro j _ h; simp [rdUnit,h]
    · simp
  rw [←mix,←top]
  refine ⟨rdUpper f _,?_⟩
  rintro ⟨i,j,hn,hi,hj⟩
  obtain ⟨x,hx⟩ := hi.1
  obtain ⟨y,hy⟩ := hj.2
  let z : ∀ i, X i := fun i => Classical.choice (inferInstance : Nonempty (X i))
  let u := Function.update (Function.update z i x) j y
  apply rdStrict u
  · exact ⟨_,rdCart_mem i,by rw [rdUnit_tv];simpa [u,hn] using hx⟩
  · exact ⟨_,rdCart_mem j,by rw [rdUnit_tv];simpa [u] using hy⟩



theorem rdStrong [Nonempty I] {f : ∀ i, X i → ℝ}
    (hb : rdBasis B) (hn : B ≠ {fun _ => true}) (h : ∀ i, rdMixed (f i)) :
    rdMean (rdMix f B) < rdTop f B := by
  have hz : ∃ i, ∃ b ∈ B, b i = false := by
    by_contra t
    have e (b : I → Bool) (h : b ∈ B) : b = fun _ => true := by
      funext i
      exact Bool.eq_true_of_not_eq_false fun h' => t ⟨i,b,h,h'⟩
    apply hn
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    obtain ⟨b,hb,_⟩ := hb.1 i
    ext d
    rw [Finset.mem_singleton]
    exact ⟨e d,fun h' => by rwa [h',← e b hb]⟩
  obtain ⟨i,b,hb',hi⟩ := hz
  obtain ⟨d,hd,hi'⟩ := hb.1 i
  choose z hpos using fun j => (h j).1
  obtain ⟨x,hx⟩ := (h i).2
  let u := Function.update z i x
  have he (j : I) (e : j ≠ i) (b : I → Bool) :
      0 < if b j then f j (u j) else 1 := by
    simp only [u,Function.update_of_ne e]
    split
    · exact hpos j
    · exact one_pos
  apply rdStrict u
  · refine ⟨b,hb',Finset.prod_pos ?_⟩
    intro j _
    by_cases e : j = i
    · subst j;simp [hi]
    · exact he j e b
  · refine ⟨d,hd,?_⟩
    rw [rdTV,←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    apply mul_neg_of_neg_of_pos
    · simpa [hi',u] using hx
    · exact Finset.prod_pos fun j hj => he j (Finset.mem_erase.mp hj).1 d

def claim_10 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
  (P : ∀ i, Matrix (X i) (X i) ℝ) (B : Finset (I → Bool)) (f : ∀ i, X i → ℝ),
  (∀ i, rdGraph (P i)) → rdBasis B → (∀ i, rdSpec (P i) (f i)) →
  rdNE P B = (∑ b ∈ B, rdTM P b) ∧ rdSpec (rdNE P B) (rdMix f B) ∧
  rdEnergy (rdNE P B) (∑ u, |∑ b ∈ B, rdTV f b u|) ∧
  rdMean (rdMix f B) ≤ rdTop f B ∧
  (B = {fun _ => true} → rdMean (rdMix f B) = rdTop f B) ∧
  ((∀ i, rdActive (P i)) → B ≠ {fun _ => true} → rdMean (rdMix f B) < rdTop f B)
theorem prove_claim_10 : claim_10 := by
  intro I _ _ _ X _ _ _ P B f g hb hf
  have hs : rdSpec (rdNE P B) (rdMix f B) := by rw [rdNE_sum g];exact rdSpec_sum hf B
  refine ⟨rdNE_sum g,hs,⟨_,hs,rfl⟩,rdUpper _ _,?_,?_⟩
  · rintro rfl
    rw [rdTop_eq]
    simp [rdMean,rdNorm,rdMix]
  · intro a hn
    exact rdStrong hb hn fun i => rdAdj_mixed (g i) (hf i) (a i)

def claim_11 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
  (P : ∀ i, Matrix (X i) (X i) ℝ) (f : ∀ i, X i → ℝ),
  (∀ i, rdGraph (P i)) → (∀ i, rdSpec (P i) (f i)) →
  let M := rdNE P (rdCart I)
  let w := fun u : ∀ i, X i => ∑ i, f i (u i)
  M = (∑ i, rdTM P (rdUnit i)) ∧ rdSpec M w ∧ rdEnergy M (∑ u, |w u|) ∧
  rdMean w ≤ (∑ i, rdMean (f i)) ∧
  (2 ≤ Fintype.card I → (∃ i j, i ≠ j ∧ rdActive (P i) ∧ rdActive (P j)) →
    rdMean w < ∑ i, rdMean (f i))
theorem prove_claim_11 : claim_11 := by
  intro I _ _ _ X _ _ _ P f g hf M w
  have he : M = ∑ i, rdTM P (rdUnit i) := by rw [show M = rdNE P (rdCart I) from rfl,rdNE_sum g,rdCart_mat]
  have hs : rdSpec M w := by rw [he];exact rdCart_spec hf
  refine ⟨he,hs,⟨_,hs,rfl⟩,(rdCart_upper f).1,?_⟩
  rintro _ ⟨i,j,hij,ai,aj⟩
  exact (rdCart_upper f).2 ⟨i,j,hij,rdAdj_mixed (g i) (hf i) ai,rdAdj_mixed (g j) (hf j) aj⟩
noncomputable def rdCentered (A : Matrix V V ℝ) (f : V → ℝ) (x : V) : ℝ :=
  f x - rdAvg A
def rdLEnergy (A : Matrix V V ℝ) (e : ℝ) : Prop :=
  ∃ f, rdSpec (rdL A) f ∧ rdNorm (rdCentered A f) = e
def claim_17 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
  (P : ∀ i, Matrix (X i) (X i) ℝ) (f : ∀ i, X i → ℝ),
  (∀ i, rdGraph (P i)) → (∀ i, rdSpec (rdL (P i)) (f i)) →
  let M := rdNE P (rdCart I)
  let w := fun u : ∀ i, X i => ∑ i, f i (u i)
  rdLEnergy M (∑ u, |w u - rdAvg M|) ∧
  rdMean (rdCentered M w) ≤ (∑ i, rdMean (rdCentered (P i) (f i))) ∧
  (Fintype.card I ≠ 1 → (∃ i j, i ≠ j ∧ rdActive (P i) ∧ rdActive (P j)) →
    rdMean (rdCentered M w) < ∑ i, rdMean (rdCentered (P i) (f i)))
theorem prove_claim_17 : claim_17 := by
  intro I _ _ _ X _ _ _ P f g hf M w
  have hs : rdSpec (rdL M) w := (prMulti16Proof I X P g).2 f hf
  let l (i : I) := rdCentered (P i) (f i)
  have hw : rdCentered M w = fun u : ∀ i, X i => ∑ i, l i (u i) := by
    funext u
    simp only [rdCentered,w,M,rdCart_avg g,l,Finset.sum_sub_distrib]
  refine ⟨⟨_,hs,rfl⟩,?_,?_⟩
  · rw [hw];exact (rdCart_upper l).1
  · rintro _ ⟨i,j,hij,ai,aj⟩
    rw [hw]
    exact (rdCart_upper l).2 ⟨i,j,hij,rdL_mixed (g i) (hf i) ai,rdL_mixed (g j) (hf j) aj⟩




def rdLocal (A : Matrix V V ℝ) (x : V) : Prop :=
  ∀ n k t, rdWalk A x x n k t → t = 1
def rdSets (A : Matrix V V ℝ) (h : V → Prop) : Set (Set V) :=
  {s | ∃ x, h x ∧ rdComp A x = s}
noncomputable def rdB (A : Matrix V V ℝ) := Nat.card (rdSets A (rdLocal A))

theorem rdWalk.embed {W : Type} (w : rdWalk A x y n k t) (r : V → W) (M : Matrix W W ℝ)
    (e : ∀ x y, A x y ≠ 0 → M (r x) (r y) = A x y) : rdWalk M (r x) (r y) n k t := by
  induction w with
  | stop => exact rdWalk.stop _
  | @step x y z m k t h v ih =>
    have hi : M (r x) (r y) ≠ 0 := by rwa [e _ _ h]
    simpa only [e _ _ h] using rdWalk.step hi ih

theorem rdLift (g : ∀ i, rdGraph (P i)) (u : ∀ i, X i) (i : I)
    {x y : X i} (w : rdWalk (P i) x y n k t) :
    rdWalk (rdNE P (rdCart I)) (Function.update u i x) (Function.update u i y) n k t := by
  apply w.embed _ _
  intro x y h
  exact rdNE_slice _ i (rdCart_mem i) (fun e => h (by rw [e,(g i).diag]))

theorem rdCproj (w : rdWalk (rdNE P B) a c n k t) :
    ∃ z : I → ℝ, t = (∏ i, z i) ∧ ∀ i, ∃ n k, rdWalk (P i) (a i) (c i) n k (z i) := by
  induction w with
  | stop a => exact ⟨fun _ => 1,by simp,fun i => ⟨_,_,rdWalk.stop _⟩⟩
  | @step a u c m k t e v ih =>
    obtain ⟨z,ht,hz⟩ := ih
    obtain ⟨hm,he⟩ := rdNE_edge e
    refine ⟨fun i => (if rdDiff a u i then P i (a i) (u i) else 1) * z i,?_,?_⟩
    · simp only [rdNE,Matrix.of_apply,if_pos hm,ht,Finset.prod_mul_distrib]
    · intro i
      obtain ⟨_,_,w⟩ := hz i
      have hi := he i
      dsimp only
      split
      next h => exact ⟨_,_,rdWalk.step (by simpa [h] using hi) w⟩
      next h =>
        have h' : a i = u i := by simpa [h] using hi
        rw [one_mul,h']
        exact ⟨_,_,w⟩

theorem rdCart_local (g : ∀ i, rdGraph (P i)) (u : ∀ i, X i) :
    rdLocal (rdNE P (rdCart I)) u ↔ ∀ i, rdLocal (P i) (u i) := by
  constructor
  · intro h i n k t w
    exact h _ _ _ (by simpa using rdLift g u i w)
  · intro h n k t w
    obtain ⟨z,rfl,hz⟩ := rdCproj w
    apply Finset.prod_eq_one
    intro i _
    obtain ⟨_,_,v⟩ := hz i
    exact h i _ _ _ v

theorem rdCart_comp (g : ∀ i, rdGraph (P i)) (u v : ∀ i, X i) :
    v ∈ rdComp (rdNE P (rdCart I)) u ↔ ∀ i, v i ∈ rdComp (P i) (u i) := by
  constructor
  · rintro ⟨_,_,_,w⟩ i
    obtain ⟨z,_,hz⟩ := rdCproj w
    obtain ⟨_,_,p⟩ := hz i
    exact ⟨_,_,_,p⟩
  · intro h
    have reach (s : Finset I) : ∃ z ∈ rdComp (rdNE P (rdCart I)) u,
        ∀ i, z i = if i ∈ s then v i else u i := by
      induction s using Finset.induction with
      | empty => exact ⟨u,rdRefl _ _,by simp⟩
      | @insert i s hi ih =>
        obtain ⟨z,⟨_,_,_,w⟩,ez⟩ := ih
        obtain ⟨n,k,t,vi⟩ := h i
        have e : z i = u i := by simp [ez,hi]
        have wi : rdWalk (rdNE P (rdCart I)) z (Function.update z i (v i)) n k t := by
          have w' := rdLift g z i vi
          rw [←e, Function.update_eq_self] at w'
          exact w'
        refine ⟨_,⟨_,_,_,w.append wi⟩,?_⟩
        intro j
        by_cases t : j = i
        · subst j;simp
        · simp [t,ez]
    obtain ⟨z,hz,ez⟩ := reach Finset.univ
    have e : z = v := by funext i;simpa using ez i
    rwa [←e]

def claim_57 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
  (P : ∀ i, Matrix (X i) (X i) ℝ), (∀ i, rdGraph (P i)) →
  ∀ u, (∀ v, v ∈ rdComp (rdNE P (rdCart I)) u ↔ ∀ i, v i ∈ rdComp (P i) (u i)) ∧
    (rdLocal (rdNE P (rdCart I)) u ↔ ∀ i, rdLocal (P i) (u i))
theorem prove_claim_57 : claim_57 := by
  intro I _ _ _ X _ _ _ P g u
  exact ⟨rdCart_comp g u,rdCart_local g u⟩

def claim_14 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
  (P : ∀ i, Matrix (X i) (X i) ℝ), (∀ i, rdGraph (P i)) →
  rdB (rdNE P (rdCart I)) = ∏ i, rdB (P i)
theorem prove_claim_14 : claim_14 := by
  intro I _ _ _ X _ _ _ P g
  let R := fun i => ↥(rdSets (P i) (rdLocal (P i)))
  let M := rdNE P (rdCart I)
  let box (s : ∀ i, R i) : Set (∀ i, X i) := {v | ∀ i, v i ∈ (s i).val}
  have hbox (s : ∀ i, R i) : box s ∈ rdSets M (rdLocal M) := by
    choose u hu eu using fun i => (s i).property
    refine ⟨u,(rdCart_local g _).mpr hu,?_⟩
    ext v
    change v ∈ rdComp (rdNE P (rdCart I)) u ↔ ∀ i, v i ∈ (s i).val
    rw [rdCart_comp g]
    simp_rw [eu]
  let d := fun s => (⟨box s,hbox s⟩ : ↥(rdSets M (rdLocal M)))
  have recover (s : ∀ i, R i) (i : I) (x : X i) :
      x ∈ (s i).val ↔ ∃ v ∈ box s, v i = x := by
    constructor
    · intro h
      choose u _ eu using fun j => (s j).property
      refine ⟨Function.update u i x,?_,by simp⟩
      intro j
      by_cases e : j = i
      · subst j;simpa using h
      · rw [Function.update_of_ne e,←eu j]
        exact rdRefl _ _
    · rintro ⟨v,hv,rfl⟩;exact hv i
  have inj : Function.Injective d := by
    intro s t e
    have he : box s = box t := congrArg Subtype.val e
    funext i
    apply Subtype.ext
    ext x
    rw [recover,recover,he]
  have sur : Function.Surjective d := by
    rintro ⟨S,u,h,rfl⟩
    have hu := (rdCart_local g u).mp h
    let s : ∀ i, R i := fun i => ⟨rdComp (P i) (u i),u i,hu i,rfl⟩
    refine ⟨s,Subtype.ext ?_⟩
    ext v
    exact (rdCart_comp g u v).symm
  exact (Nat.card_congr (Equiv.ofBijective d ⟨inj,sur⟩)).symm.trans Nat.card_pi



theorem rdWalk.transfer {C : Matrix V V ℝ} (w : rdWalk A x y n k t)
    (h : ∀ i j, A i j ≠ 0 → C i j ≠ 0) : ∃ l u, rdWalk C x y n l u := by
  induction w with
  | stop => exact ⟨_,_,rdWalk.stop _⟩
  | step e _ ih =>
    obtain ⟨l,u,v⟩ := ih
    exact ⟨_,_,rdWalk.step (h _ _ e) v⟩
theorem rdWalk.hom (w : rdWalk A x y n k t) {d : ℝ}
    (h : ∀ i j, A i j ≠ 0 → A i j = d) : t = d ^ n := by
  induction w with
  | stop => simp
  | step e _ ih => rw [h _ _ e,ih,pow_succ']
theorem rdSupport {C : Matrix V V ℝ} (h : ∀ i j, A i j ≠ 0 ↔ C i j ≠ 0) :
    rdComp A = rdComp C := by
  funext x
  ext y
  constructor
  · rintro ⟨_,_,_,w⟩;exact ⟨_, w.transfer (fun i j => (h i j).mp)⟩
  · rintro ⟨_,_,_,w⟩;exact ⟨_, w.transfer (fun i j => (h i j).mpr)⟩
def rdCC (A : Matrix V V ℝ) := rdSets A fun _ => True
noncomputable def rdC (A : Matrix V V ℝ) := Nat.card (rdCC A)
def rdBiLocal (A : Matrix V V ℝ) (x : V) : Prop :=
  ∀ n k t, rdWalk A x x n k t → Even n
noncomputable def rdCB (A : Matrix V V ℝ) := Nat.card (rdSets A (rdBiLocal A))

theorem rdAllPos (g : rdGraph A) : rdBal (rdAbs A) := by
  intro x n k t w
  have he (i j : V) (e : rdAbs A i j ≠ 0) : rdAbs A i j = 1 :=
    (g.sign i j (by simpa [rdAbs] using e)).abs
  rw [w.hom he,one_pow]
theorem rdAllNeg (g : rdGraph A) : rdLocal (-rdAbs A) = rdBiLocal A := by
  funext x
  have he (i j : V) (e : (-rdAbs A) i j ≠ 0) : (-rdAbs A) i j = -1 := by
    simp [rdAbs,(g.sign i j (by simpa [rdAbs] using e)).abs]
  apply propext
  constructor
  · intro h n k t w
    obtain ⟨l,u,v⟩ := w.transfer (C := -rdAbs A) (by simp [rdAbs])
    exact (rdEven n).mp ((v.hom he).symm.trans (h _ _ _ v))
  · intro h n k t w
    obtain ⟨l,u,v⟩ := w.transfer (C := A) (by simp [rdAbs])
    exact (w.hom he).trans ((rdEven n).mpr (h _ _ _ v))

theorem rdB_hom (g : rdGraph A) :
    rdB (rdAbs A) = rdC A ∧ rdB (-rdAbs A) = rdCB A := by
  have pos : rdLocal (rdAbs A) = fun _ => True := by
    funext x; exact propext ⟨fun _ => trivial,fun _ => rdAllPos g x⟩
  have hp : rdComp (rdAbs A) = rdComp A := rdSupport (by simp [rdAbs])
  have hn : rdComp (-rdAbs A) = rdComp A := rdSupport (by simp [rdAbs])
  simp only [rdB,rdC,rdCB,rdCC,pos,rdAllNeg g,rdSets,hp,hn,and_self]

theorem rdB_le (A : Matrix V V ℝ) : rdB A ≤ rdC A := by
  classical
  let f : ↥(rdSets A (rdLocal A)) → ↥(rdCC A) := fun s =>
    ⟨s.val,by obtain ⟨x,_,h⟩ := s.property;exact ⟨x,trivial,h⟩⟩
  exact Nat.card_le_card_of_injective f fun _ _ h => Subtype.ext (congrArg (fun z : ↥(rdCC A) => z.val) h)

theorem rdOrder_sum (g : rdGraph A) [Fintype ↥(rdCC A)] :
    ∑ s : ↥(rdCC A), Nat.card s.val = Fintype.card V := by
  let f : (Σ s : ↥(rdCC A), ↥s.val) → V := fun z => z.2.val
  have hi : Function.Injective f := by
    rintro ⟨⟨s,x,_,rfl⟩,⟨u,hu⟩⟩ ⟨⟨t,y,_,rfl⟩,⟨v,hv⟩⟩ e
    change u = v at e
    subst v
    have he : rdComp A x = rdComp A y := (rdCompEq g hu).symm.trans (rdCompEq g hv)
    have eq : (⟨rdComp A x,x,trivial,rfl⟩ : ↥(rdCC A)) = ⟨rdComp A y,y,trivial,rfl⟩ := Subtype.ext he
    apply Sigma.ext eq
    exact (Subtype.heq_iff_coe_eq (p := fun a => a ∈ rdComp A x) (q := fun a => a ∈ rdComp A y) (Set.ext_iff.mp he)).mpr rfl
  have hs : Function.Surjective f := fun x => ⟨⟨⟨rdComp A x,x,trivial,rfl⟩,⟨x,rdRefl _ _⟩⟩,rfl⟩
  have he := Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
  rwa [Nat.card_sigma,Nat.card_eq_fintype_card (α := V)] at he

noncomputable def rdCountOrder (A : Matrix V V ℝ) (p : ℕ → Prop) : ℕ := by
  classical
  exact ∑ s : ↥(rdCC A), if p (Nat.card s.val) then (1 : ℕ) else 0
def rdRegular (A : Matrix V V ℝ) (d : ℕ) := ∀ x, rdDeg A x = d

def claim_6 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Matrix V V ℝ), rdGraph A →
  (rdCountOrder A (fun n => n = 1) ≤ rdCountOrder A (fun n => 3 ≤ n) →
    rdB (-A) + rdB A ≤ Fintype.card V) ∧
  (∀ d, rdRegular A d → Fintype.card V < rdB (-A) + rdB A → d = 0)
theorem prove_claim_6 : claim_6 := by
  classical
  intro V _ _ A g
  have hn : rdComp (-A) = rdComp A := rdSupport (by simp)
  have hc : rdC (-A) = rdC A := by simp only [rdC,rdCC,rdSets,hn]
  have hle : rdB (-A) + rdB A ≤ 2 * rdC A := by
    rw [two_mul,←hc]; exact Nat.add_le_add (rdB_le _) (by rw [hc];exact rdB_le _)
  have step (s : ↥(rdCC A)) : 2 + (if 3 ≤ Nat.card s.val then 1 else 0) ≤
      Nat.card s.val + (if Nat.card s.val = 1 then 1 else 0) := by
    obtain ⟨s,x,_,rfl⟩ := s
    have ne : Nonempty (rdComp A x) := ⟨x,rdRefl _ _⟩
    have hpos := Nat.card_pos (α := ↥(rdComp A x))
    dsimp only
    split_ifs <;> omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun s _ => step s)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,rdOrder_sum g,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,mul_comm] at hsum
  have hcounts : 2 * rdC A + rdCountOrder A (fun n => 3 ≤ n) ≤
      Fintype.card V + rdCountOrder A (fun n => n = 1) := by
    unfold rdC rdCountOrder
    rw [Nat.card_eq_fintype_card]
    simpa using hsum
  constructor
  · intro h;omega
  · intro d hd he
    by_contra h
    have zero : rdCountOrder A (fun n => n = 1) = 0 := by
      unfold rdCountOrder
      apply Finset.sum_eq_zero
      rintro ⟨s,x,_,rfl⟩ _
      dsimp only
      split
      next hx =>
        have sub := (Nat.card_eq_one_iff_unique.mp hx).1
        have hz (y : V) : A x y = 0 := by
          by_contra hn
          have hy : y ∈ rdComp A x := ⟨_,_,_,rdOne hn⟩
          have hh : x = y := congrArg Subtype.val (sub.elim (⟨x,rdRefl _ _⟩ : ↥(rdComp A x)) ⟨y,hy⟩)
          exact hn (by rw [hh,g.diag])
        have he := hd x
        simp [rdDeg,hz] at he
        exact False.elim (h (by exact_mod_cast he.symm))
      next => rfl
    omega




variable {E : Type} [Fintype E] {lft rgt : E → V} {H K : Matrix V E ℝ}
def rdEnds (l r : E → V) (e : E) (x y : V) : Prop :=
  (l e = x ∧ r e = y) ∨ (l e = y ∧ r e = x)
structure rdInc (A : Matrix V V ℝ) (l r : E → V) (H : Matrix V E ℝ) : Prop where
  edge : ∀ e, A (l e) (r e) ≠ 0
  cov : ∀ x y, A x y ≠ 0 → ∃! e, rdEnds l r e x y
  lh : ∀ e, rdPM (H (l e) e)
  rh : ∀ e, rdPM (H (r e) e)
  prod : ∀ e, H (l e) e * H (r e) e = -A (l e) (r e)
  away : ∀ x e, x ≠ l e → x ≠ r e → H x e = 0
theorem rdInc.ne (g : rdGraph A) (h : rdInc A lft rgt H) (e : E) : lft e ≠ rgt e :=
  fun t => h.edge e (by rw [t,g.diag])
theorem rdInc.unique (h : rdInc A lft rgt H) (k : rdInc A lft rgt K) :
    ∃ f : E → ℝ, (∀ e, rdPM (f e)) ∧ ∀ x e, K x e = H x e * f e := by
  refine ⟨fun e => K (lft e) e * H (lft e) e,fun e => (k.lh e).mul (h.lh e),?_⟩
  intro x e
  by_cases a : x = lft e
  · rw [a,mul_left_comm,(h.lh e).sq,mul_one]
  by_cases b : x = rgt e
  · rw [b,mul_left_comm,mul_comm (H (rgt e) e),h.prod,← k.prod,←mul_assoc,(k.lh e).sq,one_mul]
  rw [h.away _ _ a b,k.away _ _ a b,zero_mul]
def rdBranch42 : Prop := ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E]
  (A : Matrix V V ℝ) (l r : E → V) (H K : Matrix V E ℝ),
  rdGraph A → rdInc A l r H → rdInc A l r K →
  ∃ f : E → ℝ, (∀ e, rdPM (f e)) ∧ K = H * Matrix.diagonal f
theorem rdProofBranch42 : rdBranch42 := by
  classical
  intro V E _ _ _ A l r H K _ h k
  obtain ⟨f,hf,e⟩ := h.unique k
  exact ⟨f,hf,by ext x i;rw [Matrix.mul_diagonal,e]⟩

theorem rdInc.off (h : rdInc A lft rgt H) (e : E) (hne : x ≠ y)
    (he : ¬rdEnds lft rgt e x y) : H x e * H y e = 0 := by
  by_cases a : x = lft e
  · rw [h.away y e (fun t => hne (a.trans t.symm)) (fun t => he (Or.inl ⟨a.symm,t.symm⟩)),mul_zero]
  by_cases b : x = rgt e
  · rw [h.away y e (fun t => he (Or.inr ⟨t.symm,b.symm⟩)) (fun t => hne (b.trans t.symm)),mul_zero]
  rw [h.away _ _ a b,zero_mul]
theorem rdInc.onEdge (g : rdGraph A) (h : rdInc A lft rgt H) (e : E)
    (he : rdEnds lft rgt e x y) : A x y ≠ 0 ∧ H x e * H y e = -A x y := by
  rcases he with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact ⟨h.edge e,h.prod e⟩
  · rw [g.sym,mul_comm];exact ⟨h.edge e,h.prod e⟩
theorem rdInc.offdiag (g : rdGraph A) (h : rdInc A lft rgt H) (hne : x ≠ y)
    (f : ℝ → ℝ) (h0 : f 0 = 0) : ∑ e, f (H x e * H y e) = f (-A x y) := by
  classical
  by_cases a : A x y = 0
  · rw [a,neg_zero,h0]
    apply Finset.sum_eq_zero
    intro e _
    rw [h.off e hne (fun t => (h.onEdge g e t).1 a),h0]
  obtain ⟨e,he,hu⟩ := h.cov x y a
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
  · rw [(h.onEdge g _ he).2]
  · intro d _ hd;rw [h.off d hne (fun t => hd (hu d t)),h0]

theorem rdInc.diag (g : rdGraph A) (h : rdInc A lft rgt H) (x : V) :
    ∑ e, H x e * H x e = rdDeg A x := by
  have hi (e : E) : H x e * H x e = ∑ y, if x = y then 0 else |H x e * H y e| := by
    by_cases a : x = lft e
    · rw [a,Finset.sum_eq_single_of_mem (rgt e) (Finset.mem_univ _),if_neg (h.ne g e),h.prod,
          abs_neg,(g.sign _ _ (h.edge e)).abs,(h.lh e).sq]
      intro y _ b
      split
      next => rfl
      next c => rw [h.away _ _ (Ne.symm c) b,mul_zero,abs_zero]
    by_cases b : x = rgt e
    · rw [b,Finset.sum_eq_single_of_mem (lft e) (Finset.mem_univ _),if_neg (h.ne g e).symm,
          mul_comm (H (rgt e) e) (H (lft e) e),h.prod,abs_neg,(g.sign _ _ (h.edge e)).abs,(h.rh e).sq]
      intro y _ c
      split
      next => rfl
      next d => rw [h.away _ _ c (Ne.symm d),mul_zero,abs_zero]
    simp [h.away _ _ a b]
  simp_rw [hi]
  rw [Finset.sum_comm,rdDeg]
  apply Finset.sum_congr rfl
  intro y _
  by_cases e : x = y
  · subst y;simp [g.diag]
  · simpa [e] using h.offdiag g e (fun z => |z|) abs_zero

def rdBranch43 : Prop := ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
  (A : Matrix V V ℝ) (l r : E → V) (H : Matrix V E ℝ),
  rdGraph A → rdInc A l r H → H * H.transpose = rdL A
theorem rdProofBranch43 : rdBranch43 := by
  intro V E _ _ _ A l r H g h
  ext x y
  rw [Matrix.mul_apply,rdL,Matrix.sub_apply,rdD]
  by_cases e : x = y
  · subst y
    rw [Matrix.diagonal_apply_eq,g.diag,sub_zero]
    exact h.diag g x
  · rw [Matrix.diagonal_apply_ne _ e,zero_sub]
    exact h.offdiag g e id rfl

def rdBranch44 : Prop := ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
  (A : Matrix V V ℝ) (l r : E → V) (H : Matrix V E ℝ),
  rdGraph A → rdInc A l r H → (rdL A).PosSemidef
theorem rdProofBranch44 : rdBranch44 := by
  intro V E _ _ _ A l r H g h
  rw [← rdProofBranch43 V E A l r H g h]
  simpa using Matrix.posSemidef_self_mul_conjTranspose H

def claim_45 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Matrix V V ℝ), rdGraph A →
  (∀ (E : Type) [Fintype E] (l r : E → V) (H : Matrix V E ℝ), rdInc A l r H → (rdL A).rank = H.rank) ∧
  rdBal (rdAbs A) ∧ rdB (rdAbs A) = rdC A ∧
  (∀ x, rdLocal (-rdAbs A) x ↔ rdBiLocal A x) ∧ rdB (-rdAbs A) = rdCB A
theorem prove_claim_45 : claim_45 := by
  intro V _ _ A g
  refine ⟨?_,rdAllPos g,(rdB_hom g).1,fun x => by rw [rdAllNeg g],(rdB_hom g).2⟩
  intro E _ l r H h
  rw [← rdProofBranch43 V E A l r H g h, Matrix.rank_self_mul_transpose]



def rdRoots {J : Type} [Fintype J] [DecidableEq J] (M : Matrix J J ℂ) (z : J → ℂ) : Prop :=
  M.charpoly = ∏ j, (Polynomial.X - Polynomial.C (z j))

def claim_7 : Prop := ∀ (U W : Type) [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
  (A : Matrix U U ℂ) (B : Matrix W W ℂ) (z : U → ℂ) (w : W → ℂ), rdRoots A z → rdRoots B w →
  rdRoots (Matrix.kronecker A B) (fun p => z p.1 * w p.2) ∧
  rdRoots (Matrix.kronecker A (1 : Matrix W W ℂ) + Matrix.kronecker (1 : Matrix U U ℂ) B)
    (fun p => z p.1 + w p.2)
noncomputable def rdMon (M : ∀ i, Matrix (X i) (X i) ℂ) (k : I → ℕ) :
    Matrix (∀ i, X i) (∀ i, X i) ℂ := Matrix.of fun u v => ∏ i, (M i ^ k i) (u i) (v i)
def claim_8 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (M : ∀ i, Matrix (X i) (X i) ℂ)
  (z : ∀ i, X i → ℂ), (∀ i, rdRoots (M i) (z i)) →
  (∀ k, rdRoots (rdMon M k) (fun u => ∏ i, z i (u i) ^ k i)) ∧
  ∀ (q : ℕ) (p : Fin q → I → ℕ),
    rdRoots (∑ a, rdMon M (p a)) (fun u => ∑ a, ∏ i, z i (u i) ^ p a i)

def rdBranch48 : Prop := ∀ (U V W D E F : Type) [Fintype V] [Fintype E]
  (A : Matrix U V ℂ) (B : Matrix D E ℂ) (C : Matrix V W ℂ) (G : Matrix E F ℂ),
  Matrix.kronecker A B * Matrix.kronecker C G = Matrix.kronecker (A*C) (B*G)
theorem rdProofBranch48 : rdBranch48 := by
  intro U V W D E F _ _ A B C G
  exact (Matrix.mul_kronecker_mul A C B G).symm


def rdDiagBy {J : Type} [Fintype J] [DecidableEq J] (U W M : Matrix J J ℂ) :=
  ∃ z, U*M*W = Matrix.diagonal z

theorem rdJordan {J : Type} [Fintype J] [DecidableEq J] {M : Matrix J J ℂ}
    (a b : J) (hn : a ≠ b) (he : ∀ x y, M x y = if x = a ∧ y = b then (1 : ℂ) else 0)
    {U W : Matrix J J ℂ} (hu : U*W = 1) (hw : W*U = 1) (hd : rdDiagBy U W M) : False := by
  have hsq : M * M = 0 := by
    ext x y
    rw [Matrix.mul_apply,Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases e : i = a
    · simp [he,e,hn]
    · simp [he,e]
  obtain ⟨z,hz⟩ := hd
  have hdiag : Matrix.diagonal z * Matrix.diagonal z = 0 := by
    rw [←hz,Matrix.mul_assoc (U*M) W,←Matrix.mul_assoc W,←Matrix.mul_assoc W,hw,one_mul,
        ←Matrix.mul_assoc,Matrix.mul_assoc U M M,hsq,mul_zero,zero_mul]
  have z0 : ∀ j, z j = 0 := by
    intro j
    have h := congrArg (fun D : Matrix J J ℂ => D j j) hdiag
    simpa [Matrix.diagonal_mul] using h
  have ez : Matrix.diagonal z = 0 := by rw [show z = 0 from funext z0];simp
  have em : M = 0 := by
    calc
      M = W * (U*M*W) * U := by rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hw,one_mul,Matrix.mul_assoc,hw,mul_one]
      _ = 0 := by rw [hz,ez,mul_zero,zero_mul]
  have hc := he a b
  simp [em] at hc

noncomputable def rdJ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun x y => if x = 0 ∧ y = 1 then 1 else 0

def claim_50 : Prop := ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (A : Matrix V V ℂ) (B : Matrix E E ℂ),
  ∃ U W : Matrix (V × E) (V × E) ℂ, U*W = 1 ∧ W*U = 1 ∧
    rdDiagBy U W (Matrix.kronecker A (1 : Matrix E E ℂ)) ∧
    rdDiagBy U W (Matrix.kronecker (1 : Matrix V V ℂ) B)
theorem refute_claim_50 : ¬claim_50 := by
  intro h
  obtain ⟨U,W,hu,hw,d,_⟩ := h (Fin 2) (Fin 1) rdJ 0
  apply rdJordan (0,0) (1,0) (by decide) _ hu hw d
  rintro ⟨x,i⟩ ⟨y,j⟩
  have ei : i = 0 := Subsingleton.elim _ _
  have ej : j = 0 := Subsingleton.elim _ _
  simp [ei,ej,rdJ,Matrix.kronecker_apply]

def claim_51 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (M : ∀ i, Matrix (X i) (X i) ℂ)
  (q : ℕ) (p : Fin q → I → ℕ),
  (∀ a b, rdMon M (p a) * rdMon M (p b) = rdMon M (p b) * rdMon M (p a)) ∧
  ∃ (U W : Matrix (∀ i, X i) (∀ i, X i) ℂ) (z : Fin q → (∀ i, X i) → ℂ),
    U*W = 1 ∧ W*U = 1 ∧ (∀ a, U * rdMon M (p a) * W = Matrix.diagonal (z a)) ∧
      U * (∑ a, rdMon M (p a)) * W = Matrix.diagonal (fun u => ∑ a, z a u)
theorem refute_claim_51 : ¬claim_51 := by
  intro h
  obtain ⟨U,W,z,hu,hw,d,_⟩ := (h (Fin 1) (fun _ => Fin 2) (fun _ => rdJ) 1 (fun _ _ => 1)).2
  have hn : (fun _ : Fin 1 => (0 : Fin 2)) ≠ fun _ => 1 :=
    fun e => (show (0 : Fin 2) ≠ 1 from by decide) (congrFun e 0)
  apply rdJordan _ _ hn _ hu hw ⟨z 0,d 0⟩
  intro x y
  have ex : x = (fun _ => x 0) := by funext i;rw [show i = 0 by exact Subsingleton.elim _ _]
  have ey : y = (fun _ => y 0) := by funext i;rw [show i = 0 by exact Subsingleton.elim _ _]
  conv => lhs;rw [ex,ey]

  simp [rdMon,rdJ,funext_iff]



theorem rdInc.kernel (g : rdGraph A) (h : rdInc A lft rgt H) (f : V → ℝ) :
    f ∈ LinearMap.ker H.transpose.mulVecLin ↔ ∀ i j, A i j ≠ 0 → f i = A i j * f j := by
  classical
  have he (e : E) : H.transpose.mulVecLin f e = 0 ↔ f (lft e) = A (lft e) (rgt e) * f (rgt e) := by
    change (∑ i, H i e * f i) = 0 ↔ _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (lft e)),
      Finset.sum_eq_single_of_mem (rgt e) (Finset.mem_erase.mpr ⟨(h.ne g e).symm,Finset.mem_univ _⟩)]
    · rw [←mul_right_inj' (h.lh e).nz,mul_add,← mul_assoc,← mul_assoc,(h.lh e).sq,h.prod]
      simp [←sub_eq_add_neg,sub_eq_zero]
    · intro i hi hn
      rw [h.away i e (Finset.mem_erase.mp hi).1 hn,zero_mul]
  rw [LinearMap.mem_ker,funext_iff]
  constructor
  · intro h0 i j a
    obtain ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,_⟩ := h.cov i j a
    · exact (he e).mp (h0 e)
    · rw [(he e).mp (h0 e),g.sym (rgt e) (lft e),←mul_assoc,(g.sign _ _ (h.edge e)).sq,one_mul]
  · intro h0 e;exact (he e).mpr (h0 _ _ (h.edge e))
theorem rdWalk.prop (w : rdWalk A x y n k t) {f : V → ℝ}
    (hf : ∀ i j, A i j ≠ 0 → f i = A i j * f j) : f x = t * f y := by
  induction w with
  | stop => simp
  | step e _ ih => rw [hf _ _ e,ih,mul_assoc]

theorem rdLocal.advance (g : rdGraph A) (h : rdLocal A x) (e : A x y ≠ 0) : rdLocal A y := by
  intro n k t w
  have hi := h _ _ _ ((rdWalk.step e w).append ((rdOne e).rev g))
  rwa [mul_comm (A x y * t),←mul_assoc,(g.sign _ _ e).sq,one_mul] at hi

noncomputable def rdChoose (s : ↥(rdSets A (rdLocal A))) : V := Classical.choose s.property
theorem rdChosen (s : ↥(rdSets A (rdLocal A))) :
    rdLocal A (rdChoose s) ∧ rdComp A (rdChoose s) = s.val := Classical.choose_spec s.property
def rdHere (h : rdLocal A x) : ↥(rdSets A (rdLocal A)) := ⟨rdComp A x,x,h,rfl⟩
theorem rdWalkTo (h : rdLocal A x) :
    ∃ t n k, rdWalk A x (rdChoose (rdHere h)) n k t := by
  have hmem := rdRefl A (rdChoose (rdHere h))
  rw [(rdChosen (rdHere h)).2] at hmem
  obtain ⟨_,_,_,w⟩ := hmem
  exact ⟨_,_,_,w⟩
noncomputable def rdPol (h : rdLocal A x) : ℝ := Classical.choose (rdWalkTo h)
theorem rdPolWalk (h : rdLocal A x) :
    ∃ n k, rdWalk A x (rdChoose (rdHere h)) n k (rdPol h) :=
  Classical.choose_spec (rdWalkTo h)
theorem rdExtend (g : rdGraph A) (c : ↥(rdSets A (rdLocal A)) → ℝ) :
    ∃ f : V → ℝ, (∀ i j, A i j ≠ 0 → f i = A i j * f j) ∧ ∀ s, f (rdChoose s) = c s := by
  classical
  let f (x : V) := if h : rdLocal A x then rdPol h * c (rdHere h) else 0
  refine ⟨f,?_,?_⟩
  · intro x y e
    by_cases h : rdLocal A x
    · have k := h.advance g e
      have eq : rdHere k = rdHere h := Subtype.ext (rdCompEq g ⟨_,_,_,rdOne e⟩)
      obtain ⟨_,_,u⟩ := rdPolWalk h
      obtain ⟨_,_,v⟩ := rdPolWalk k
      rw [eq] at v
      have he := h _ _ _ ((rdWalk.step e v).append (u.rev g))
      have hp : A x y * rdPol k = rdPol h := by
        apply mul_right_cancel₀ (u.pm g).nz
        rw [he,(u.pm g).sq]
      simp only [f,dif_pos h,dif_pos k,eq,←mul_assoc,hp]
    · have k : ¬rdLocal A y := fun hy => h (hy.advance g (by rw [g.sym];exact e))
      simp [f,h,k]
  · intro s
    have h := (rdChosen s).1
    have eq : rdHere h = s := Subtype.ext (rdChosen s).2
    obtain ⟨_,_,u⟩ := rdPolWalk h
    rw [eq] at u
    simp only [f,dif_pos h,eq,h _ _ _ u,one_mul]

theorem rdInc.rank (g : rdGraph A) (h : rdInc A lft rgt H) :
    H.rank + rdB A = Fintype.card V := by
  classical
  let R := ↥(rdSets A (rdLocal A))
  let T := LinearMap.ker H.transpose.mulVecLin
  let L : T →ₗ[ℝ] (R → ℝ) := {
    toFun := fun f s => f.val (rdChoose s)
    map_add' := by intros;rfl
    map_smul' := by intros;rfl
  }
  have inj : Function.Injective L := by
    intro f g' eq
    have h0 : L (f-g') = 0 := by rw [map_sub,eq,sub_self]
    apply sub_eq_zero.mp
    let y := f-g'
    have step := (h.kernel g y.val).mp y.property
    apply Subtype.ext
    funext x
    change y.val x = 0
    by_contra ne
    have hx : rdLocal A x := by
      intro n k t w
      apply mul_right_cancel₀ ne
      rw [← w.prop step,one_mul]
    obtain ⟨_,_,w⟩ := rdPolWalk hx
    have he : y.val (rdChoose (rdHere hx)) = 0 := congrFun h0 (rdHere hx)
    exact ne ((w.prop step).trans (by rw [he,mul_zero]))
  have sur : Function.Surjective L := by
    intro c
    obtain ⟨f,hf,hc⟩ := rdExtend g c
    exact ⟨⟨f,(h.kernel g f).mpr hf⟩,funext hc⟩
  have he : Module.finrank ℝ T = rdB A := by
    rw [(LinearEquiv.ofBijective L ⟨inj,sur⟩).finrank_eq,Module.finrank_pi]
    exact (Nat.card_eq_fintype_card (α := R)).symm
  rw [←Matrix.rank_transpose,Matrix.rank,←he]
  have hk := LinearMap.finrank_range_add_finrank_ker H.transpose.mulVecLin
  rwa [Module.finrank_pi] at hk

theorem rdInc.relabel {C : Matrix V V ℝ} (g : rdGraph C) (h : rdInc A lft rgt H)
    (supp : ∀ x y, A x y ≠ 0 ↔ C x y ≠ 0) : ∃ K, rdInc C lft rgt K := by
  let K : Matrix V E ℝ := Matrix.of fun i e =>
    if i = lft e then 1 else if i = rgt e then -C (lft e) (rgt e) else 0
  have edge (e : E) := (supp _ _).mp (h.edge e)
  have ne (e : E) : rgt e ≠ lft e := fun t => edge e (by rw [t,g.diag])
  refine ⟨K,edge,fun x y a => h.cov _ _ ((supp _ _).mpr a),?_,?_,?_,?_⟩
  · intro e;left;simp [K]
  · intro e;simpa [K,ne e] using (g.sign _ _ (edge e)).neg
  · intro e;simp [K,ne e]
  · intro i e a b;simp [K,a,b]

def claim_2 : Prop := ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
  (A : Matrix V V ℝ) (l r : E → V) (H : Matrix V E ℝ),
  rdGraph A → rdInc A l r H →
  H.rank = Fintype.card V - rdB A ∧ (rdL A).rank = Fintype.card V - rdB A ∧
  (rdL (rdAbs A)).rank = Fintype.card V - rdC A ∧
  (rdL (-rdAbs A)).rank = Fintype.card V - rdCB A
theorem prove_claim_2 : claim_2 := by
  intro V E _ _ _ A l r H g h
  have hr (C : Matrix V V ℝ) (K : Matrix V E ℝ) (gc : rdGraph C) (hk : rdInc C l r K) :
      (rdL C).rank = Fintype.card V - rdB C := by
    rw [(prove_claim_45 V C gc).1 E l r K hk]
    have ht := hk.rank gc
    omega
  obtain ⟨K,hK⟩ := h.relabel g.pos (by simp [rdAbs])
  obtain ⟨J,hJ⟩ := h.relabel g.pos.neg (by simp [rdAbs])
  rw [hr A H g h,hr _ _ g.pos hK,hr _ _ g.pos.neg hJ,(rdB_hom g).1,(rdB_hom g).2]
  have ht := h.rank g
  exact ⟨by omega,rfl,rfl,rfl⟩



theorem rdFiniteInc (g : rdGraph A) :
    ∃ (E : Type) (_ : Fintype E) (l r : E → V) (H : Matrix V E ℝ), rdInc A l r H := by
  classical
  let z := Fintype.equivFin V
  let E := {p : V × V // A p.1 p.2 ≠ 0 ∧ z p.1 < z p.2}
  let l (e : E) := e.val.1
  let r (e : E) := e.val.2
  let H : Matrix V E ℝ := Matrix.of fun x e =>
    if x = l e then 1 else if x = r e then -A (l e) (r e) else 0
  have ne (e : E) : r e ≠ l e := fun h => e.property.1 (by change A (l e) (r e) = 0;rw [h,g.diag])
  have pick (x y : V) (he : A x y ≠ 0) (hlt : z x < z y) : ∃! e, rdEnds l r e x y := by
    refine ⟨⟨(x,y),he,hlt⟩,Or.inl ⟨rfl,rfl⟩,?_⟩
    rintro e (⟨a,b⟩ | ⟨a,b⟩)
    · exact Subtype.ext (Prod.ext a b)
    · have hh : z (l e) < z (r e) := e.property.2
      rw [a,b] at hh
      exact False.elim (hlt.not_gt hh)
  refine ⟨E,inferInstance,l,r,H,fun e => e.property.1,?_,?_,?_,?_,?_⟩
  · intro x y he
    have hxy : z x ≠ z y := fun e => he (by rw [z.injective e,g.diag])
    rcases hxy.lt_or_gt with h|h
    · exact pick x y he h
    · obtain ⟨e,he',hu⟩ := pick y x (by rwa [g.sym y x]) h
      exact ⟨e,Or.symm he',fun i hi => hu _ (Or.symm hi)⟩
  · intro e;left;simp [H]
  · intro e
    have he : A (l e) (r e) ≠ 0 := e.property.1
    simpa [H,ne e] using (g.sign _ _ he).neg
  · intro e;simp [H,ne e]
  · intro i e a b;simp [H,a,b]

theorem rdSimilar.rle {C : Matrix V V ℝ} (h : rdSimilar A C) : C.rank ≤ A.rank := by
  obtain ⟨U,W,_,_,rfl⟩ := h
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
theorem rdSpec.minus {f : V → ℝ} (h : rdSpec A f) : rdSpec (-A) (fun i => -f i) := by
  obtain ⟨U,W,u,w,e⟩ := h
  refine ⟨U,W,u,w,?_⟩
  rw [Matrix.mul_neg,Matrix.neg_mul,e]
  ext i j
  by_cases a : i = j
  · subst j;simp
  · simp [Matrix.diagonal_apply_ne _ a]

theorem rdSpec.lap {f : V → ℝ} {d : ℕ} (h : rdSpec A f) (hd : rdRegular A d) :
    rdSpec (rdL A) (fun i => d - f i) := by
  obtain ⟨U,W,u,w,e⟩ := h
  refine ⟨U,W,u,w,?_⟩
  have hD : rdD A = (d : ℝ) • (1 : Matrix V V ℝ) := by
    ext i j
    by_cases a : i = j
    · subst j;simp [rdD,hd i]
    · simp [rdD,Matrix.diagonal_apply_ne _ a,Matrix.one_apply_ne a]
  rw [rdL,hD,mul_sub,sub_mul,e,Matrix.mul_smul,mul_one,Matrix.smul_mul,u]
  ext i j
  by_cases a : i = j
  · subst j;simp
  · simp [Matrix.diagonal_apply_ne _ a,Matrix.one_apply_ne a]

theorem rdSpec.bound {f : V → ℝ} {d : ℕ} (h : rdSpec A f) (hd : rdRegular A d) (j : V) :
    |f j| ≤ (d : ℝ) := by
  obtain ⟨U,W,u,w,e⟩ := h
  have he : A*W = W*Matrix.diagonal f := by rw [←e,←mul_assoc,←mul_assoc,w,one_mul]
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ (fun i => |W i j|) ⟨j,Finset.mem_univ _⟩
  have hp : 0 < |W x j| := by
    by_contra! ht
    have h0 (i : V) : W i j = 0 := abs_nonpos_iff.mp ((hx _ (Finset.mem_univ i)).trans ht)
    have hn := congrArg (fun M : Matrix V V ℝ => M j j) u
    simp [Matrix.mul_apply,h0] at hn
  apply le_of_mul_le_mul_left _ hp
  calc
    |W x j| * |f j| = |(A*W) x j| := by rw [he,Matrix.mul_diagonal,abs_mul]
    _ ≤ ∑ i, |A x i * W i j| := by rw [Matrix.mul_apply];exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |W x j| * |A x i| := by
      apply Finset.sum_le_sum;intro i hi
      rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_right (hx i hi) (abs_nonneg _)
    _ = |W x j| * d := by rw [← Finset.mul_sum,←hd x];rfl

noncomputable def rdCount (f : V → ℝ) (a : ℝ) := Nat.card {i // f i = a}
theorem rdSpec.top {f : V → ℝ} {d : ℕ} (g : rdGraph A) (h : rdSpec A f) (hd : rdRegular A d) :
    rdCount f d = rdB A := by
  classical
  obtain ⟨E,ie,l,r,H,hi⟩ := rdFiniteInc g
  letI := ie
  have h1 := hi.rank g
  have h2 := (prove_claim_45 V A g).1 E l r H hi
  have h3 := rdSpec.lap h hd
  have h4 := le_antisymm (rdSimilar.rle h3) (rdSimilar.rle (rdSimilar.sym h3))
  rw [Matrix.rank_diagonal] at h4
  have hm : (fun i => (d : ℝ) - f i ≠ 0) = (fun i => ¬f i = d) := by
    funext i;exact propext (not_congr (sub_eq_zero.trans eq_comm))
  simp only [hm] at h4
  have hc := Fintype.card_subtype_compl (fun i => f i = d)
  have hl := Fintype.card_subtype_le (fun i => f i = d)
  unfold rdCount
  rw [Nat.card_eq_fintype_card]
  omega

theorem rdRegular.neg {d : ℕ} (h : rdRegular A d) : rdRegular (-A) d := by
  intro x;simpa [rdDeg] using h x
theorem rdRegular.avg [Nonempty V] {d : ℕ} (h : rdRegular A d) : rdAvg A = d := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  simp only [rdAvg,show rdDeg A = fun _ => (d:ℝ) from funext h,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_comm (Fintype.card V : ℝ),mul_div_cancel_right₀ _ hn]

def claim_4 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℝ) (d : ℕ) (f : V → ℝ), rdGraph A → rdRegular A d → rdSpec A f →
  let l := fun i => (d : ℝ) - f i
  rdCount f (-d) = rdB (-A) ∧ rdCount f d = rdB A ∧
  (∀ i, f i ≠ -d → f i ≠ d → -(d:ℝ) < f i ∧ f i < d) ∧
  rdSpec (rdL A) l ∧ rdCount l (2*d) = rdB (-A) ∧ rdCount l 0 = rdB A ∧
  (∀ i, f i ≠ -d → f i ≠ d → 0 < l i ∧ l i < 2*d) ∧
  rdNorm (rdCentered A l) = rdNorm f
theorem prove_claim_4 : claim_4 := by
  intro V _ _ _ A d f g hd h l
  have neg : rdCount f (-d) = rdB (-A) := by
    rw [←rdSpec.top g.neg (rdSpec.minus h) hd.neg]
    unfold rdCount
    simp only [neg_eq_iff_eq_neg]
  have pos := rdSpec.top g h hd
  have mid (i : V) (h1 : f i ≠ -d) (h2 : f i ≠ d) : -(d:ℝ) < f i ∧ f i < d := by
    obtain ⟨a,b⟩ := abs_le.mp (rdSpec.bound h hd i)
    exact ⟨lt_of_le_of_ne a h1.symm,lt_of_le_of_ne b h2⟩
  refine ⟨neg,pos,mid,rdSpec.lap h hd,?_,?_,?_,?_⟩
  · have eq : (fun i => l i = 2*d) = (fun i => f i = -d) := by
      funext i;apply propext;dsimp [l];constructor <;> intro t <;> linarith
    rw [←neg,rdCount,rdCount,eq]
  · have eq : (fun i => l i = 0) = (fun i => f i = d) := by
      funext i;exact propext (sub_eq_zero.trans eq_comm)
    rw [←pos,rdCount,rdCount,eq]
  · intro i a b
    obtain ⟨x,y⟩ := mid i a b
    dsimp [l];constructor <;> linarith
  · apply Finset.sum_congr rfl
    intro i _
    rw [rdCentered,hd.avg]
    change |(d : ℝ) - f i - d| = _
    rw [show (d : ℝ)-f i-d = -f i by ring,abs_neg]

def claim_46 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℝ) (d : ℕ) (f : V → ℝ), rdGraph A → rdRegular A d → rdSpec (rdAbs A) f →
  rdCount f (-d) = rdCB A ∧ rdCount f d = rdC A ∧
  ∀ i, f i ≠ -d → f i ≠ d → -(d:ℝ) < f i ∧ f i < d
theorem prove_claim_46 : claim_46 := by
  intro V _ _ _ A d f g hd h
  have hp : rdRegular (rdAbs A) d := by intro x;simpa [rdDeg,rdAbs] using hd x
  obtain ⟨hn,hp,hm,_⟩ := prove_claim_4 V _ _ _ g.pos hp h
  rw [(rdB_hom g).1] at hp
  rw [(rdB_hom g).2] at hn
  exact ⟨hn,hp,hm⟩


noncomputable def rdNegEdges (A : Matrix V V ℝ) := ∑ x, ∑ y, if A x y = -1 then (1 : ℕ) else 0

def rdPath {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : Prop :=
  0 < n ∧ r ≤ n - 1 ∧ rdGraph A ∧ rdNegEdges A = 2*r ∧
  ∀ i j, A i j ≠ 0 ↔ i.val+1 = j.val ∨ j.val+1 = i.val
def rdForest (A : Matrix V V ℝ) :=
  ∀ s : Finset V, s.Nonempty →
    ∃ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, A x y ≠ 0 → A x z ≠ 0 → y = z
def rdTree (A : Matrix V V ℝ) := rdForest A ∧ (∀ x y, y ∈ rdComp A x) ∧ Nonempty V
theorem rdForest_bal (g : rdGraph A) (h : rdForest A) : rdBal A := by
  classical
  have induct (s : Finset V) :
      ∃ f : V → ℝ, (∀ x, rdPM (f x)) ∧ ∀ x ∈ s, ∀ y ∈ s, A x y ≠ 0 → A x y = f x * f y := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases hn : s.Nonempty
      · obtain ⟨x,hx,leaf⟩ := h s hn
        obtain ⟨f,hf,hw⟩ := ih (s.erase x) (Finset.erase_ssubset hx)
        have ext : ∃ d, rdPM d ∧ ∀ y ∈ s, A x y ≠ 0 → A x y = d * f y := by
          by_cases ha : ∃ y ∈ s, A x y ≠ 0
          · obtain ⟨y,hy,e⟩ := ha
            refine ⟨A x y*f y,(g.sign _ _ e).mul (hf y),?_⟩
            intro z hz ez
            rw [←leaf y hy z hz e ez,mul_assoc,(hf y).sq,mul_one]
          · exact ⟨1,Or.inl rfl,fun y hy e => False.elim (ha ⟨y,hy,e⟩)⟩
        obtain ⟨d,hd,he⟩ := ext
        refine ⟨Function.update f x d,?_,?_⟩
        · intro i
          by_cases hi : i = x
          · subst i;simpa using hd
          · simpa [hi] using hf i
        · intro i hi j hj e
          by_cases a : i = x
          · subst i
            have b : j ≠ x := fun t => e (by rw [t,g.diag])
            simpa [b] using he j hj e
          by_cases b : j = x
          · subst j
            rw [g.sym,mul_comm]
            simpa [a] using he i hi (by rwa [g.sym])
          simpa [a,b] using hw i (Finset.mem_erase.mpr ⟨a,hi⟩) j (Finset.mem_erase.mpr ⟨b,hj⟩) e
      · exact ⟨fun _ => 1,fun _ => Or.inl rfl,fun i hi => False.elim (hn ⟨i,hi⟩)⟩
  obtain ⟨f,hf,hw⟩ := induct Finset.univ
  exact rdLabel.bal (f := f) ⟨hf,fun i j => hw i (Finset.mem_univ i) j (Finset.mem_univ j)⟩

theorem rdPath_forest {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : rdPath A r) : rdForest A := by
  intro s hs
  obtain ⟨x,hx,hm⟩ := Finset.exists_max_image s Fin.val hs
  refine ⟨x,hx,?_⟩
  intro y hy z hz e d
  have hy' := hm _ hy
  have hz' := hm _ hz
  have ey := (h.2.2.2.2 _ _).mp e
  have ez := (h.2.2.2.2 _ _).mp d
  omega

theorem rdForest_noSimpleCycle [DecidableEq V] {A : SgM V}
    (g : rdGraph A) (f : rdForest A) : sgAcyclic A := by
  intro n v h
  rcases h with ⟨hn, hclose, hinj, hedge⟩
  let s : Finset V := (Finset.range n).image v
  have hne : s.Nonempty := ⟨v 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  obtain ⟨x, hx, leaf⟩ := f s hne
  obtain ⟨i, hi0, rfl⟩ := Finset.mem_image.mp hx
  have hi := Finset.mem_range.mp hi0
  let prev := if i=0 then n-1 else i-1
  let next := if i+1=n then 0 else i+1
  have hp : prev < n := by dsimp [prev]; split <;> omega
  have hq : next < n := by dsimp [next]; split <;> omega
  have hpne : prev ≠ next := by dsimp [prev,next]; split <;> split <;> omega
  have ep : v (prev+1) = v i := by
    by_cases t : i=0
    · have e : prev+1=n := by simp [prev,t]; omega
      rw [e,hclose,t]
    · have e : prev+1=i := by simp [prev,t]; omega
      rw [e]
  have eq : v (i+1) = v next := by
    by_cases t : i+1=n
    · simpa only [next,if_pos t,t] using hclose
    · simp [next,t]
  have ap := hedge prev hp
  rw [ep, g.sym] at ap
  have aq := hedge i hi
  rw [eq] at aq
  have ms (k : ℕ) (hk : k < n) : v k ∈ s :=
    Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
  exact hpne (hinj hp hq (leaf (v prev) (ms prev hp) (v next) (ms next hq) ap aq))

def sgPrintedTree (A : SgM V) : Prop :=
  Nonempty V ∧ (∀ i j, Relation.ReflTransGen (fun v w => A v w ≠ 0) i j) ∧ sgAcyclic A

def claim_66 : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (A : SgM V),
     rdGraph A → sgPrintedTree A → sgAcyclic A ∧ sgBalanced A) ∧
  ∀ (n r : ℕ) (A : SgM (Fin n)), rdPath A r → sgAcyclic A ∧ sgBalanced A
theorem prove_claim_66 : claim_66 := by
  have bal {V : Type} (A : SgM V) (h : sgAcyclic A) : sgBalanced A :=
    fun n v c => (h n v c).elim
  constructor
  · intro V _ _ A g h
    exact ⟨h.2.2,bal A h.2.2⟩
  · intro n r A h
    have ac := rdForest_noSimpleCycle h.2.2.1 (rdPath_forest h)
    exact ⟨ac,bal A ac⟩
def claim_22 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Matrix V V ℝ),
  rdGraph A → rdTree A → rdSimilar A (rdAbs A)
theorem prove_claim_22 : claim_22 := by
  intro V _ _ A g h;exact (rdForest_bal g h.1).sim g


def sgProbe : SgM (Fin 3) := !![0,1,0;1,0,0;0,0,0]
theorem sgProbeGraph : rdGraph sgProbe := by
  refine ⟨fun i => ?_,fun i j => ?_,fun i j => ?_⟩
  · fin_cases i <;> norm_num [sgProbe]
  all_goals fin_cases i <;> fin_cases j <;> norm_num [sgProbe,rdPM]
theorem sgProbe0 : rdDeg sgProbe 0 = 1 := by norm_num [rdDeg,sgProbe,Fin.sum_univ_succ]
theorem sgProbe2 : rdDeg sgProbe 2 = 0 := by norm_num [rdDeg,sgProbe,Fin.sum_univ_succ]
theorem sgPrVals : rdL sgProbe 0 0 = 1 ∧ rdL sgProbe 2 2 = 0 ∧ rdL sgProbe 0 1 = -1 := by
  norm_num [rdL,rdD,rdDeg,sgProbe,Fin.sum_univ_succ]
theorem sgPrProd {J : Type} [Fintype J] [DecidableEq J] (i : J) (f : J → ℝ)
    (h : ∀ j, j ≠ i → f j = 1) : ∏ j, f j = f i := by
  exact Finset.prod_eq_single i (fun j _ e => h j e) (by simp)
theorem sgPrRel {J : Type} [Fintype J] [DecidableEq J] (i : J) (b : J → Bool) :
    let T := rdTM (fun _ : J => rdL sgProbe) b
    let z := fun _ : J => (0:Fin 3)
    let u := fun j => if j=i then (1:Fin 3) else 0
    let w := fun j => if j=i then (2:Fin 3) else 0
    T z z - T w w + T z u = 0 := by
  dsimp only [rdTM,rdTensor,Matrix.of_apply]
  rw [sgPrProd i,sgPrProd i,sgPrProd i]
  · cases t : b i <;> norm_num [sgPrVals.1,sgPrVals.2.1,sgPrVals.2.2]
  all_goals intro j h; cases t : b j <;> simp [h,sgPrVals.1,Matrix.one_apply] <;> try rw [if_neg h, Matrix.one_apply_eq]
def sgObstacle : Prop := ∀ (J : Type) [Fintype J] [DecidableEq J] (B : Finset (J → Bool)),
    (∀ b ∈ B, ∃ i, b i = true) → (∃ b ∈ B, 1 < rdWeight b) →
    ∃ P : J → SgM (Fin 3), (∀ i, rdGraph (P i)) ∧
     ∀ c : (J → Bool) → ℝ, rdL (rdNE P B) ≠ ∑ b, c b • rdTM (fun i => rdL (P i)) b
theorem sgNoFormula : sgObstacle := by
  rintro J _ _ B support ⟨b,hb,h⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_trans (by decide : 0 < 1) h)
  have bi : b i = true := (Finset.mem_filter.mp hi).2
  let z := fun _ : J => (0:Fin 3)
  let u := fun j => if j=i then (1:Fin 3) else 0
  let w := fun j => if j=i then (2:Fin 3) else 0
  let P := fun _ : J => sgProbe
  have g : ∀ j, rdGraph (P j) := fun _ => sgProbeGraph
  let A := rdNE P B
  have e0 (x : J → Fin 3) : A x x = 0 := by
    have t : rdDiff x x ∉ B := fun a => by
      obtain ⟨j,f⟩ := support _ a
      simp [rdDiff] at f
    simp [A,rdNE,t]
  have e1 : A z u = if rdUnit i ∈ B then 1 else 0 := by
    have t : rdDiff z u = rdUnit i := by
      funext j
      by_cases y : j=i <;> simp [z,u,y,rdDiff,rdUnit]
    simp only [A,rdNE,Matrix.of_apply,t]
    rw [sgPrProd i]
    · norm_num [rdUnit,z,u,P,sgProbe]
    · intro j hj; simp [rdUnit,hj]
  have deg : rdDeg A z - rdDeg A w = ∑ a ∈ B, if a i then (1:ℝ) else 0 := by
    unfold A
    rw [rdNE_deg g,rdNE_deg g,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold rdTV
    rw [sgPrProd i,sgPrProd i]
    · cases a i <;> simp [w,P,z,sgProbe0,sgProbe2]
    all_goals intro j hj; simp [w,hj,P,z,sgProbe0]
  have hu : rdUnit i ≠ b := by
    intro x
    rw [← x] at h
    have te : (Finset.univ.filter fun j => rdUnit i j = true) = {i} := by
      ext j; simp [rdUnit]
    rw [rdWeight,te,Finset.card_singleton] at h
    exact lt_irrefl _ h
  have bd : A z u < rdDeg A z - rdDeg A w := by
    rw [deg,e1,← Finset.add_sum_erase B _ hb,if_pos bi]
    have nn (a : J → Bool) (_ : a ∈ B.erase b) : 0 ≤ if a i then (1:ℝ) else 0 := by
      split <;> norm_num
    split
    · rename_i h'
      have q := Finset.single_le_sum nn (Finset.mem_erase.mpr ⟨hu,h'⟩)
      rw [if_pos (by simp [rdUnit] : rdUnit i i = true)] at q
      linarith
    · linarith [Finset.sum_nonneg nn]
  refine ⟨P,g,fun c e => ?_⟩
  have t : rdL A z z - rdL A w w + rdL A z u = 0 := by
    unfold A
    rw [e,Matrix.sum_apply,Matrix.sum_apply,Matrix.sum_apply,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [Matrix.smul_apply,smul_eq_mul,← mul_sub,← mul_add]
    rw [sgPrRel i a,mul_zero]
  have zu : z ≠ u := by intro he; have := congrFun he i; simp [z,u] at this
  simp only [rdL,rdD,Matrix.sub_apply,Matrix.diagonal_apply,zu,ite_true,ite_false,e0] at t
  linarith

def qvRegMinus {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (H : Matrix V E ℝ) (k : ℝ) (a b : ℕ) (f : Fin (Fintype.card V) → ℝ) :=
  let d := Fintype.card E+a-Fintype.card V
  let G := sgUL H
  let y := fun i => 2-k-f i
  let z := fun i => 3*k-4+f i
  let w := fun i : Fin (Fintype.card V) =>
    if i.val + 1 + b = Fintype.card V then 2*k-2+f i else k-2+f i
  let u := fun i => k-f i
  Fintype.card V ≤ Fintype.card E+a ∧ sgLine (sgAbsH H) = -G ∧
  sgSpec (-G) = Multiset.replicate b (-(2*k-2)) + (sgMiddle a b).val.map y +
    Multiset.replicate d 2 ∧
  sgSpec (sgL (-G)) = Multiset.replicate b (4*k-4) + (sgMiddle b a).val.map z +
    Multiset.replicate d (2*k-4) ∧ sgL (-G) = sgD G + G ∧
  (∀ i ∈ sgMiddle a b, -(2*k-2) < y i ∧ y i < 2 ∧ -2 < w i ∧ w i < 2*k-2) ∧
  (∀ i ∈ sgMiddle b a, 2*k-4 < z i ∧ z i < 4*k-4 ∧ 0 < u i ∧ u i < 2*k) ∧
  sgEnergy (-G) = sgLE (-G) ∧ sgLE (-G) = (∑ i ∈ sgFirst a, |f i+k-2|) + 2*d ∧
  sgSpec G = (sgSpec (-G)).map Neg.neg ∧
  sgSpec G = Multiset.replicate b (2*k-2) + (sgMiddle a b).val.map w +
    Multiset.replicate d (-2) ∧
  sgSpec (sgL G) = Multiset.replicate b 0 + (sgMiddle b a).val.map u +
    Multiset.replicate d (2*k) ∧
  sgEnergy G = sgEnergy (-G) ∧ sgLE G = sgEnergy (-G) ∧ sgLE (-G) = sgEnergy (-G)
def claim_36 : Prop := ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (A : SgM V) (H : Matrix V E ℝ) (k : ℕ), 0 < k →
    sgPositive A → sgInc (-A) H → sgRegular A k → ∀ f, sgRData A k (sgCB A) (sgC A) f →
    qvRegMinus H k (sgCB A) (sgC A) f
theorem refute_claim_36 : ¬ claim_36 := by
  intro h
  have a : sgRegular (sgK 3) 2 := sgRdeg sgK3Ring
  have r := h _ _ _ _ 2 (by decide) (sgKPos 3) sgTriNeg (by simpa using a)
    (fun i => if i.val=2 then 2 else -1) (by simpa [sgTriCB,sgTriC] using sgTriD)
  rw [sgTriCB,sgTriC] at r
  have e := r.2.2.2.2.2.2.1 (⟨2,by simp⟩) (by simp [sgMiddle,sgFirst])
  norm_num at e

-- T38 p.28. Group the printed assertion about K_n with the line graph assertions.
def claim_38 : Prop := ∀ n : ℕ, 3 ≤ n →
  ∀ (k : ℕ), 0 < k → (∀ i, sgDeg (sgK n) i = (k:ℝ)) →
    sgSpec (sgK n) = Multiset.replicate (n-1) 0 + {(n:ℝ)-1} ∧
    ∀ (E : Type) [Fintype E] [DecidableEq E] (H : Matrix (Fin n) E ℝ),
      sgInc (-sgK n) H → sgKNRes H

theorem refute_claim_38 : ¬claim_38 := by
  intro h
  have a : sgRegular (sgK 3) 2 := sgRdeg sgK3Ring
  exact sgNegTriTail ((h 3 le_rfl 2 (by decide) (by simpa [sgRegular] using a)).2 _ _ sgTriNeg)

theorem qvBase38 : sgSpec (sgK 3) ≠ Multiset.replicate (3-1) 0 + {(3:ℝ)-1} := by
  rw [sgTriSpec]
  intro h
  have h' := congrArg Multiset.sum h
  norm_num [Multiset.sum_replicate] at h'


-- T49. Construct the rectangular tuple matrix by actual binary Kronecker products.
noncomputable def qvRect : (n : ℕ) → (R C : Fin n → Type) →
    (∀ i, Matrix (R i) (C i) ℂ) → Matrix (∀ i, R i) (∀ i, C i) ℂ
  | 0, _, _, _ => Matrix.of fun _ _ => 1
  | n+1, R, C, M =>
    ((M 0) ⊗ₖ
      (qvRect n (fun j => R j.succ) (fun j => C j.succ) (fun j => M j.succ))).submatrix
        (fun u => (u 0, fun j => u j.succ)) (fun v => (v 0, fun j => v j.succ))

def claim_49 : Prop :=
  (∀ (U V W D E F : Type) (A : Matrix U V ℂ) (B : Matrix W D ℂ) (C : Matrix E F ℂ),
  Matrix.reindex (Equiv.prodAssoc U W E) (Equiv.prodAssoc V D F)
    (Matrix.kronecker (Matrix.kronecker A B) C) = Matrix.kronecker A (Matrix.kronecker B C)) ∧
  ∀ (n : ℕ) (R C : Fin n → Type) (M : ∀ i, Matrix (R i) (C i) ℂ) (u : ∀ i, R i) (v : ∀ i, C i),
    qvRect n R C M u v = ∏ i, M i (u i) (v i)

theorem prove_claim_49 : claim_49 := by
  constructor
  · intro U V W D E F A B C
    exact Matrix.kronecker_assoc _ _ _
  · intro n
    induction n with
    | zero => intro R C M u v; simp [qvRect]
    | succ n ih =>
      intro R C M u v
      rw [qvRect, Matrix.submatrix_apply, Matrix.kronecker_apply, Fin.prod_univ_succ]
      simp only [ih]


-- Positive reading of T50 and T51 under a common factorwise
-- diagonalizability assumption. No preferred ordering of eigenvalues.
def qvSplits {V : Type} [DecidableEq V] [Fintype V] (A : Matrix V V ℂ) :=
  ∃ (U W : Matrix V V ℂ) (f : V → ℂ), U*W = 1 ∧ W*U = 1 ∧ U*A*W = diagonal f

theorem qvHerm {V : Type} [Fintype V] [DecidableEq V] {A : Matrix V V ℂ}
    (h : A.IsHermitian) : qvSplits A := by
  let W := h.eigenvectorUnitary
  let f : V → ℂ := RCLike.ofReal ∘ h.eigenvalues
  have e : A = (W : Matrix V V ℂ) * diagonal f * star (W : Matrix V V ℂ) := by
    simpa only [Unitary.conjStarAlgAut_apply] using h.spectral_theorem
  have u : star (W : Matrix V V ℂ) * (W : Matrix V V ℂ) = 1 := W.property.1
  have w : (W : Matrix V V ℂ) * star (W : Matrix V V ℂ) = 1 := W.property.2
  refine ⟨star (W : Matrix V V ℂ), W, f, u, w, ?_⟩
  conv_lhs => arg 1; arg 2; rw [e]
  rw [← mul_assoc, ← mul_assoc, u, one_mul, mul_assoc, u, mul_one]

theorem qvRealGraph {V : Type} [Fintype V] [DecidableEq V] {A : SgM V} (g : sgGraph A) :
    qvSplits (A.map (fun x => (x : ℂ))) := by
  apply qvHerm
  ext i j
  simp [Matrix.conjTranspose_apply, g.2.1 j i]

def qvGraphCase50 : Prop := ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (A : Matrix V V ℂ) (B : Matrix E E ℂ), qvSplits A → qvSplits B →
  ∃ U W : Matrix (V × E) (V × E) ℂ, U*W = 1 ∧ W*U = 1 ∧
    rdDiagBy U W (A ⊗ₖ (1 : Matrix E E ℂ)) ∧
    rdDiagBy U W ((1 : Matrix V V ℂ) ⊗ₖ B)
theorem prove_qvGraphCase50 : qvGraphCase50 := by
  rintro V E _ _ _ _ A B ⟨U,W,f,u,w,a⟩ ⟨P,Q,g,p,q,b⟩
  refine ⟨U ⊗ₖ P, W ⊗ₖ Q, ?_, ?_, ⟨fun t => f t.1,?_⟩, ⟨fun t => g t.2,?_⟩⟩
  · rw [← Matrix.mul_kronecker_mul, u, p]
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases hi : i = k <;> by_cases hj : j = l <;>
      simp [Matrix.one_apply,hi,hj]
  · rw [← Matrix.mul_kronecker_mul, w, q]
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases hi : i = k <;> by_cases hj : j = l <;>
      simp [Matrix.one_apply,hi,hj]
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, a, mul_one, p]
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases hi : i = k <;> by_cases hj : j = l <;>
      simp [hi,hj]
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, b, mul_one, u]
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases hi : i = k <;> by_cases hj : j = l <;>
      simp [hi,hj]


noncomputable def qvTP {I : Type} [Fintype I] {X : I → Type}
    (M : ∀ i, Matrix (X i) (X i) ℂ) : Matrix (∀ i, X i) (∀ i, X i) ℂ :=
  Matrix.of fun u v => ∏ i, (M i) (u i) (v i)
theorem qvTPmul {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] (P Q : ∀ i, Matrix (X i) (X i) ℂ) :
    qvTP P * qvTP Q = qvTP (fun i => P i * Q i) := by
  ext a c
  simp only [qvTP, Matrix.of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => P i (a i) y * Q i y (c i))).symm
theorem qvTPdiag {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, DecidableEq (X i)] (f : ∀ i, X i → ℂ) :
    qvTP (fun i => diagonal (f i)) = diagonal (fun u => ∏ i, f i (u i)) := by
  ext a c
  by_cases e : a = c
  · subst c; simp [qvTP]
  · rw [diagonal_apply_ne _ e]
    obtain ⟨i,hi⟩ := not_forall.mp (fun h => e (funext h))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (diagonal_apply_ne _ hi)
theorem qvTPone {I : Type} [Fintype I] [DecidableEq I] (X : I → Type)
    [∀ i, DecidableEq (X i)] : qvTP (fun i => (1 : Matrix (X i) (X i) ℂ)) = 1 := by
  simpa using qvTPdiag (fun i (_ : X i) => (1:ℂ))
theorem qvPow {J : Type} [Fintype J] [DecidableEq J] (U W A : Matrix J J ℂ) (f : J → ℂ)
    (u : U*W=1) (w : W*U=1) (a : U*A*W=diagonal f) (n : ℕ) :
    U*A^n*W = diagonal (fun j => f j ^ n) := by
  induction n with
  | zero => simp [u]
  | succ n ih =>
    have h : U*A^(n+1)*W = (U*A^n*W)*(U*A*W) := by
      rw [pow_succ, Matrix.mul_assoc (U*A^n) W, ← Matrix.mul_assoc W,
          ← Matrix.mul_assoc W, w, one_mul]
      simp only [Matrix.mul_assoc]
    rw [h,ih,a, Matrix.diagonal_mul_diagonal]
    simp [pow_succ]
theorem qvPairwise {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (M : ∀ i, Matrix (X i) (X i) ℂ)
    (a b : I → ℕ) : rdMon M a * rdMon M b = rdMon M b * rdMon M a := by
  change qvTP (fun i => M i ^ a i) * qvTP (fun i => M i ^ b i) =
    qvTP (fun i => M i ^ b i) * qvTP (fun i => M i ^ a i)
  rw [qvTPmul,qvTPmul]
  congr 1
  funext i
  rw [←pow_add, ←pow_add, Nat.add_comm]

def qvGraphCase51 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (M : ∀ i, Matrix (X i) (X i) ℂ)
  (q : ℕ) (p : Fin q → I → ℕ),
  (∀ a b, rdMon M (p a) * rdMon M (p b) = rdMon M (p b) * rdMon M (p a)) ∧
  ((∀ i, qvSplits (M i)) →
    ∃ (U W : Matrix (∀ i, X i) (∀ i, X i) ℂ) (z : Fin q → (∀ i, X i) → ℂ),
      U*W = 1 ∧ W*U = 1 ∧ (∀ a, U * rdMon M (p a) * W = diagonal (z a)) ∧
      U * (∑ a, rdMon M (p a)) * W = diagonal (fun x => ∑ a, z a x))
theorem prove_qvGraphCase51 : qvGraphCase51 := by
  intro I _ _ _ X _ _ M q p
  refine ⟨fun a b => qvPairwise M (p a) (p b),?_⟩
  intro h
  choose U W f u w a using h
  let z := fun (l : Fin q) (x : ∀ i, X i) => ∏ i, f i (x i) ^ p l i
  have hz (l : Fin q) : qvTP U * rdMon M (p l) * qvTP W = diagonal (z l) := by
    change qvTP U * qvTP (fun i => M i ^ p l i) * qvTP W = _
    rw [qvTPmul,qvTPmul]
    simp_rw [fun i => qvPow (U i) (W i) (M i) (f i) (u i) (w i) (a i)]
    exact qvTPdiag _
  refine ⟨qvTP U,qvTP W,z,?_,?_,hz,?_⟩
  · rw [qvTPmul]; simp_rw [u]; exact qvTPone X
  · rw [qvTPmul]; simp_rw [w]; exact qvTPone X
  · rw [Finset.mul_sum,Finset.sum_mul]
    simp_rw [hz]
    ext x y
    rw [Matrix.sum_apply]
    by_cases hh : x=y
    · subst y; simp
    · simp [diagonal_apply_ne _ hh]


-- T58 pp.14–15. The obstruction is a lack of a general formula.
-- A single beta can omit coordinates. The full basis must cover them.
def qvFails {J : Type} [Fintype J] [DecidableEq J] (B : Finset (J → Bool)) : Prop :=
  ∃ (X : J → Type) (_ft : ∀ i, Fintype (X i)) (_nn : ∀ i, Nonempty (X i))
    (_dec : ∀ i, DecidableEq (X i)) (P : ∀ i, Matrix (X i) (X i) ℝ),
    (∀ i, rdGraph (P i)) ∧
    ∀ c : (J → Bool) → ℝ, rdL (rdNE P B) ≠ ∑ b ∈ B, c b • rdTM (fun i => rdL (P i)) b
theorem qvFailsOfHeavy {J : Type} [Fintype J] [DecidableEq J] (B : Finset (J → Bool))
    (nz : ∀ b ∈ B, ∃ i, b i = true) (h : ∃ b ∈ B, 1 < rdWeight b) : qvFails B := by
  obtain ⟨P,g,ob⟩ := sgNoFormula J B nz h
  refine ⟨fun _ => Fin 3,fun _ => inferInstance,fun _ => inferInstance,fun _ => inferInstance,P,g,?_⟩
  intro c he
  apply ob (fun b => if b ∈ B then c b else 0)
  rw [he]
  simp only [ite_smul, zero_smul, ← Finset.sum_filter]
  have e : (Finset.univ.filter fun b => b ∈ B) = B := by ext; simp
  rw [e]
def claim_58 : Prop := rdDisplay ∧
  (∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (b : J → Bool),
    1 < rdWeight b → qvFails {b}) ∧
  (∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (B : Finset (J → Bool)),
    rdBasis B → (∃ b ∈ B, 1 < rdWeight b) → qvFails B)
theorem prove_claim_58 : claim_58 := by
  refine ⟨rdDisplayProof,?_,?_⟩
  · intro J _ _ _ b h
    apply qvFailsOfHeavy {b} _ ⟨b,by simp,h⟩
    intro c hc
    rw [Finset.mem_singleton.mp hc]
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_trans (by decide : 0 < 1) h)
    exact ⟨i,(Finset.mem_filter.mp hi).2⟩
  · intro J _ _ _ B h e
    exact qvFailsOfHeavy B h.2 e


-- T76 p.26. D13 distinguishes the canonical all-negative incidence
-- from an arbitrary choice of edge orientations.
def claim_76 : Prop :=
  (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E] (A : SgM V) (H : Matrix V E ℝ),
    sgPositive A → sgInc (-A) H →
    (∀ i e, 0 ≤ H i e) → sgLine H = -sgUL H ∧ sgUL H = -sgLine H ∧
      sgSpec (sgUL H) = (sgSpec (sgLine H)).map Neg.neg) ∧
  (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E] (A : SgM V) (H : Matrix V E ℝ),
    sgPositive A → sgInc (-A) H → sgU (sgUL H) = sgUL H ∧
      ∃ K : Matrix V E ℝ, sgInc (-A) K ∧ (∀ i e, 0 ≤ K i e) ∧
        sgUL K = sgUL H ∧ sgLine K = -sgUL H ∧
        sgSpec (sgUL H) = (sgSpec (sgLine K)).map Neg.neg) ∧
  ∃ (V E : Type) (_v : Fintype V) (_e : Fintype E) (_d : DecidableEq E)
    (A : SgM V) (H : Matrix V E ℝ), sgPositive A ∧ sgInc A H ∧
    (∃ i j, sgLine H i j = 1) ∧ (∃ i j, sgLine H i j = -1) ∧ sgLine H ≠ sgUL H

theorem prove_claim_76 : claim_76 := by
  refine ⟨?_,?_,?_⟩
  · intro V E _ _ _ A H _ _ h
    have e : sgAbsH H = H := by ext i j; exact abs_of_nonneg (h i j)
    have m := sgULneg H
    rw [e] at m
    have n : sgUL H = -sgLine H := by rw [m,neg_neg]
    exact ⟨m,n,by rw [n,sgSpecNeg _ (sgLinHerm _)]⟩
  · intro V E _ _ _ A H g h
    refine ⟨(sgULAllProof H).1,sgAbsH H,sgHinc g h,fun i e => abs_nonneg _,?_,sgULneg H,?_⟩
    · ext i j; simp [sgUL,sgAbsH]
    · have n : sgUL H = -sgLine (sgAbsH H) := by rw [sgULneg,neg_neg]
      rw [n,sgSpecNeg _ (sgLinHerm _)]
  · refine ⟨Fin 4,Fin 3,inferInstance,inferInstance,inferInstance,sgStar,sgStarH,
      sgStarInc.1,sgStarInc.2,⟨0,1,?_⟩,⟨1,2,?_⟩,?_⟩
    · norm_num [sgLine,sgStarH,Fin.sum_univ_succ]
    · norm_num [sgLine,sgStarH,Fin.sum_univ_succ]
    · intro h
      have := congrArg (fun M : SgM (Fin 3) => M 1 2) h
      norm_num [sgLine,sgUL,sgStarH,Fin.sum_univ_succ] at this

-- D13's separate universal criterion appears as T62. Its counterexample
-- is the cyclic orientation of the positive triangle.
theorem qvD13Check : ¬ (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E]
    (A : SgM V) (H : Matrix V E ℝ), sgPositive A → sgInc A H →
    sgLine H = sgUL H → sgBip A ∧ ∀ i, sgDeg A i ≤ 2) := by
  intro h
  exact sgTriOdd (h _ _ _ _ (sgKPos 3) sgTriInc sgTriLine).1

-- Conditional reading using m and n for the line graph. Theorem 3.11
-- instead defines m and n for the Cartesian product, as retained in claim_65.
theorem srLineSize {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (H : Matrix V E ℝ) (k : ℝ) (h : sgRegular (sgLine H) (2*(k-1))) :
    let n : ℝ := Fintype.card E
    sgSize (sgLine H) = (1/2:ℝ)*2*(k-1)*n ∧
      sgSize (sgLine H) - n = (k-2)*n := by
  intro n
  unfold sgSize
  unfold sgRegular at h
  simp_rw [h]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
  constructor <;> ring

-- Convert an oriented edge incidence description into the per-column conditions.
theorem srInc {V E : Type} [Fintype V] [Fintype E] {A : SgM V}
    {l r : E → V} {H : Matrix V E ℝ} (g : rdGraph A) (h : rdInc A l r H) : sgInc A H := by
  classical
  refine ⟨⟨g.diag,g.sym,fun x y => ?_⟩,fun x e => ?_,fun e => ?_,fun x y hn => ⟨?_,?_⟩⟩
  · by_cases t : A x y = 0
    · exact Or.inl t
    · exact Or.inr (g.sign _ _ t)
  · by_cases a : x = l e
    · rw [a]; exact Or.inr (h.lh e)
    by_cases b : x = r e
    · rw [b]; exact Or.inr (h.rh e)
    exact Or.inl (h.away x e a b)
  · have col (x : V) : |H x e| =
        (if x = l e then 1 else 0) + (if x = r e then 1 else 0) := by
      by_cases a : x = l e
      · simp [a,h.ne g e,(h.lh e).abs]
      by_cases b : x = r e
      · simp [b,(h.ne g e).symm,(h.rh e).abs]
      simp [h.away _ _ a b,a,b]
    simp_rw [col]
    rw [Finset.sum_add_distrib]
    norm_num
  · simpa only [abs_mul,abs_neg] using h.offdiag g hn (fun t => |t|) abs_zero
  · intro e hx hy
    by_cases hed : rdEnds l r e x y
    · exact (h.onEdge g e hed).2
    exact (mul_ne_zero hx hy (h.off e hn hed)).elim

theorem refute_claim_32 : ¬claim_32 := by
  classical
  intro h
  have g : rdGraph (sgCartesian (sgK 3) (sgK 3)) := by
    constructor
    · intro x; simp [sgCartesian,sgK]
    · rintro ⟨i,j⟩ ⟨k,l⟩
      by_cases a : i = k <;> by_cases b : j = l <;>
        simp [sgCartesian,sgK,a,b,eq_comm]
    · rintro ⟨i,j⟩ ⟨k,l⟩
      by_cases a : i = k <;> by_cases b : j = l <;> simp [sgCartesian,sgK,a,b,rdPM]
  obtain ⟨E,inst,l,r,H,hi⟩ := rdFiniteInc g
  letI : Fintype E := inst
  have eq := (h 3 3 0 0 _ _ sgK3Ring sgK3Ring).2 E H (srInc g hi)
  have energy := eq.2.2.1.trans eq.2.2.2
  rw [sgEnergy, eq.1, sgValues,Multiset.map_add,Multiset.sum_add,Multiset.map_map,
    Multiset.map_replicate,Multiset.sum_replicate] at energy
  let x := fun p : Fin 3 × Fin 3 => sgRC 0 p.1 + sgRC 0 p.2
  change (∑ p, |2 * (x p - 1)|) + (3*3 : ℕ) • |(2:ℝ)| =
    4 * (3:ℕ) * (3:ℕ) + 2 * ∑ i, ∑ j, |x (i,j)-1| at energy
  rw [Fintype.sum_prod_type, Finset.mul_sum] at energy
  simp_rw [Finset.mul_sum,abs_mul, show |(2:ℝ)| = 2 by norm_num] at energy
  norm_num at energy
  linarith

def claim_53 : Prop := ∀ (I : Type) [Fintype I] [Nonempty I] (X : I → Type)
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
  (P : ∀ i, Matrix (X i) (X i) ℝ), (∀ i, rdGraph (P i)) →
  ∀ u v, (∀ b, rdEdge P b u v ↔ rdDiff u v = b) ∧
    ((∃ d, rdEdge P d u v) → ∃! b, rdEdge P b u v)
theorem refute_claim_53 : ¬claim_53 := by
  intro h
  apply srNonedge
  intro I _ _ X _ _ _ P g u v b
  exact (h I X P g u v).1 b

end Audit.A3636
