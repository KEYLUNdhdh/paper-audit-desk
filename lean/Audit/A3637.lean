import Mathlib.Topology.Homotopy.Path
import Mathlib.GroupTheory.Solvable
import Mathlib.Topology.Covering.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.RatFunc.Defs
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Algebraic.MvPolynomial
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Data.Set.Countable
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Nat.Find
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Instances.Int
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.NormNum
import Mathlib.SetTheory.Ordinal.Principal

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637

open scoped Classical

def grDiscrete {K : Type} [Field K] (v : K → ℝ) : Prop :=
  (∀ x, 0 ≤ v x) ∧ (∀ x, v x = 0 ↔ x = 0) ∧ (∀ x y, v (x*y) = v x * v y) ∧
  (∀ x y, v (x+y) ≤ max (v x) (v y)) ∧
  ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ x, v x < 1 → v x ≤ η

def grArch {K : Type} [Field K] (v : K → ℝ) : Prop :=
  ∃ e : K →+* ℂ, ∀ x, v x = ‖e x‖

def grFG {K : Type} [Field K] (A : Subring K) : Prop :=
  ∃ s : Finset K, Subring.closure (s : Set K) = A

def grSDEat {K : Type} [Field K] (A : Subring K) : Prop :=
  ∃ N : Finset (K → ℝ), (∀ v ∈ N, grDiscrete v) ∧
  ∃ M : Set (K → ℝ), M.Countable ∧ (∀ v ∈ M, grArch v) ∧
    ∀ k : ℝ, ∃ F : Finset (K → ℝ), (↑F : Set (K → ℝ)) ⊆ M ∧
      ∀ s : ℝ, 0 < s → {x | x ∈ A ∧ (∀ v ∈ N, v x ≤ Real.exp k) ∧
          (∀ v ∈ F, v x ≤ s)}.Finite

def grSDE (K : Type) [Field K] : Prop := ∀ A : Subring K, grFG A → grSDEat A

def grDE (K : Type) [Field K] : Prop :=
  ∀ A : Subring K, grFG A → ∃ D : Set (K → ℝ), D.Countable ∧
  (∀ v ∈ D, grDiscrete v ∨ grArch v) ∧
    ∀ N : (K → ℝ) → ℝ, (∀ v ∈ D, 0 < N v) → {x | x ∈ A ∧ ∀ v ∈ D, v x < N v}.Finite

def claim_32 : Prop := ∀ (K : Type) [Field K], grSDE K → grDE K

def claim_33 : Prop :=
  ∀ (K : Type) [Field K], ringChar K ≠ 0 →
  (∀ v : K → ℝ, ¬ grArch v) ∧
  (grSDE K ↔ ∀ A : Subring K, grFG A →
    ∃ N : Finset (K → ℝ), (∀ v ∈ N, grDiscrete v) ∧
      ∀ k : ℕ, {x | x ∈ A ∧ ∀ v ∈ N, v x ≤ Real.exp k}.Finite)

def claim_37 : Prop :=
  ∀ (K : Type) [Field K], (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → grSDE K

def claim_38 : Prop := (∀ (K : Type) [Field K] [Finite K], grSDE K) ∧ grSDE ℚ

/- The opening two sentences of the proof of Lemma 5.1.9 (p.21)
   fix the base field as countable and the extension as K(X). -/
def claim_39 : Prop :=
  ∀ (K : Type) [Field K] [Countable K], grSDE K → grSDE (FractionRing (Polynomial K))

def claim_40 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [Module.Finite K L],
    grSDE K → grSDE L

def claim_85 : Prop :=
  ∀ (K : Type) [Field K] (v : K → ℝ), grDiscrete v →
    ∃ O : Subring K, (∀ x, x ∈ O ↔ v x ≤ 1) ∧
      ∃ π₀ : O, ∀ x : O, v x < 1 ↔ π₀ ∣ x

theorem prove_claim_32 : claim_32 := by
  intro K _ h A ha
  obtain ⟨N,hN,M,hM,hA,hF⟩ := h A ha
  refine ⟨↑N ∪ M,N.countable_toSet.union hM,fun v hv => ?_,?_⟩
  · exact hv.imp (hN v) (hA v)
  intro B _
  obtain ⟨r,hr⟩ := (N.finite_toSet.image B).bddAbove
  obtain ⟨F,hFM,hfin⟩ := hF r
  obtain ⟨s,hs⟩ := (F.finite_toSet.image B).bddAbove
  apply (hfin (max 1 s) (lt_of_lt_of_le zero_lt_one (le_max_left ..))).subset
  rintro x ⟨hx,hb⟩
  exact ⟨hx,fun v hv => (hb v (.inl hv)).le.trans
        ((hr (Set.mem_image_of_mem _ hv)).trans (by linarith [Real.add_one_le_exp r])),
      fun v hv => (hb v (.inr (hFM hv))).le.trans
        ((hs (Set.mem_image_of_mem _ hv)).trans (le_max_right ..))⟩

theorem prove_claim_33 : claim_33 := by
  intro K _ h
  have h0 : ∀ v : K → ℝ, ¬ grArch v := by
    rintro _ ⟨e,_⟩
    have hz := congrArg e (CharP.cast_eq_zero K (ringChar K))
    rw [map_natCast,map_zero] at hz
    exact h (Nat.cast_eq_zero.mp hz)
  refine ⟨h0,?_,?_⟩
  · intro hs A ha
    obtain ⟨N,hN,M,_,hA,hF⟩ := hs A ha
    refine ⟨N,hN,fun k => ?_⟩
    obtain ⟨F,hFM,hfin⟩ := hF k
    exact (hfin 1 one_pos).subset fun x hx =>
      ⟨hx.1,hx.2,fun v hv => (h0 _ (hA v (hFM hv))).elim⟩
  · intro hs A ha
    obtain ⟨N,hN,hn⟩ := hs A ha
    refine ⟨N,hN,∅,Set.countable_empty,by simp,fun k => ⟨∅,by simp,?_⟩⟩
    intro s _
    obtain ⟨m,hm⟩ := exists_nat_gt k
    exact (hn m).subset fun x hx => ⟨hx.1,fun v hv =>
      (hx.2.1 v hv).trans (Real.exp_le_exp.mpr hm.le)⟩

lemma grDiscOne {K : Type} [Field K] {v : K → ℝ} (h : grDiscrete v) : v 1 = 1 := by
  have hz := mt (h.2.1 1).mp one_ne_zero
  exact mul_left_cancel₀ hz (by simpa using (h.2.2.1 1 1).symm)

lemma grDiscDiv {K : Type} [Field K] {v : K → ℝ} (h : grDiscrete v)
    (x y : K) (hy : y ≠ 0) : v (x / y) = v x / v y := by
  rw [eq_div_iff (mt (h.2.1 y).mp hy),← h.2.2.1,div_mul_cancel₀ _ hy]

theorem prove_claim_85 : claim_85 := by
  intro K _ v h
  have h1 := grDiscOne h
  have h0 := (h.2.1 0).mpr rfl
  have hneg : v (-1) = 1 := by
    have ht := h.2.2.1 (-1) (-1)
    rw [neg_mul_neg,one_mul,h1] at ht
    nlinarith [h.1 (-1)]
  let O : Subring K := {
    carrier := {x | v x ≤ 1}
    zero_mem' := h0.le.trans zero_le_one
    one_mem' := h1.le
    add_mem' := fun {x y} a b => (h.2.2.2.1 x y).trans (max_le a b)
    mul_mem' := fun {x y} a b => (h.2.2.1 x y).le.trans (mul_le_one₀ a (h.1 y) b)
    neg_mem' := by
      intro x hx
      change v (-x) ≤ 1
      rw [← neg_one_mul,h.2.2.1,hneg,one_mul]
      exact hx }
  refine ⟨O,fun _ => Iff.rfl,?_⟩
  let D := {y : ℝ | y < 1 ∧ ∃ x : K, v x = y}
  have hB : BddAbove D := ⟨1,fun _ hy => hy.1.le⟩
  have hD : (0:ℝ) ∈ D := ⟨zero_lt_one,0,h0⟩
  have hnn : 0 ≤ sSup D := le_csSup hB hD
  have hm : ∃ p, v p < 1 ∧ ∀ x, v x < 1 → v x ≤ v p := by
    rcases hnn.eq_or_lt with he|hp
    · exact ⟨0,h0.trans_lt zero_lt_one,fun x hx =>
        (le_csSup hB (show v x ∈ D from ⟨hx,x,rfl⟩)).trans (he.symm.trans h0.symm).le⟩
    obtain ⟨η,hpη,hη,ht⟩ := h.2.2.2.2
    obtain ⟨y,⟨hy,p,rfl⟩,hbig⟩ := exists_lt_of_lt_csSup (show D.Nonempty from ⟨0,hD⟩)
      (mul_lt_of_lt_one_left hp hη)
    refine ⟨p,hy,?_⟩
    intro x hx
    by_contra! hlt
    have hx0 := (h.1 p).trans_lt hlt
    have hxn := mt (h.2.1 x).mpr hx0.ne'
    have hq := ht (p/x) (by rw [grDiscDiv h _ _ hxn]; exact (div_lt_one hx0).mpr hlt)
    rw [grDiscDiv h _ _ hxn,div_le_iff₀ hx0] at hq
    exact (not_lt_of_ge (hq.trans (mul_le_mul_of_nonneg_left
      (le_csSup hB (show v x ∈ D from ⟨hx,x,rfl⟩)) hpη.le))) hbig
  obtain ⟨p,hp,hm⟩ := hm
  refine ⟨⟨p,hp.le⟩,fun x => ⟨?_,?_⟩⟩
  · intro hx
    by_cases hzero : p = 0
    · have he := (h.2.1 x).mp (le_antisymm ((hm x hx).trans (by rw [hzero,h0])) (h.1 _))
      have hz : x = 0 := Subtype.ext he
      rw [hz];exact dvd_zero _
    have hpos : 0 < v p := lt_of_le_of_ne (h.1 _) (Ne.symm (mt (h.2.1 p).mp hzero))
    refine ⟨⟨x.val / p,show v (x.val / p) ≤ 1 by
      rw [grDiscDiv h _ _ hzero]; exact (div_le_one hpos).mpr (hm x hx)⟩,?_⟩
    exact Subtype.ext (mul_div_cancel₀ x.val hzero).symm
  · rintro ⟨y,rfl⟩
    change v (p*y.val) < 1
    rw [h.2.2.1]
    exact (mul_le_of_le_one_right (h.1 p) (show v y.val ≤ 1 from y.property)).trans_lt hp

abbrev grGL (n : ℕ) (K : Type) [Field K] := (Matrix (Fin n) (Fin n) K)ˣ

def grUpper {K : Type} [Field K] {n : ℕ} (A : grGL n K) : Prop :=
  ∀ i j : Fin n, j < i → A.val i j = 0

def grD {K : Type} [Field K] {n : ℕ} (p : K) (A : grGL n K) : Prop :=
  (∀ i j : Fin n, i ≠ j → A.val i j = 0) ∧ (∀ i : Fin n, ∃ t : ℤ, A.val i i = p^t)

def grU {K : Type} [Field K] {n : ℕ} (A : grGL n K) : Prop :=
  grUpper A ∧ ∀ i : Fin n, A.val i i = 1

def grUnif {K : Type} [Field K] (v : K → ℝ) (p : K) : Prop :=
  p ≠ 0 ∧ v p < 1 ∧ ∀ x : K, v x < 1 ↔ ∃ y : K, v y ≤ 1 ∧ x = p*y

noncomputable def grEntry {K : Type} [Field K] {n : ℕ} (v : K → ℝ)
    (g : grGL n K) : ℝ := sSup (Set.range (fun ij : Fin n × Fin n => v (g.val ij.1 ij.2)))

noncomputable def grEuclid {n : ℕ} (x : Fin n → ℂ) : ℝ := Real.sqrt (∑ i, ‖x i‖^2)

noncomputable def grOp {K : Type} [Field K] {n : ℕ} (e : K →+* ℂ)
    (g : grGL n K) : ℝ :=
  sSup ((fun x : Fin n → ℂ => grEuclid (fun i => ∑ j, e (g.val i j)*x j)) ''
    {x | grEuclid x = 1})

noncomputable def grLL {K : Type} [Field K] {n : ℕ} (v : grGL n K → ℝ)
    (g : grGL n K) : ℝ := Real.log (max (v g) (v g⁻¹))

def grRestrict {K : Type} [Field K] {n : ℕ} (v : K → ℝ) (H : Subgroup (grGL n K)) : Prop :=
  let l := grLL (n:=n) (grEntry v)
  (∀ x y : H, l ((x⁻¹*y : H).val) = l (x.val⁻¹*y.val)) ∧
  (∀ x : H, l x.val ≥ 0) ∧ (∀ x : H, l x.val⁻¹ = l x.val) ∧
  l 1 = 0 ∧ (∀ x y : H, l (x.val*y.val) ≤ l x.val + l y.val)

def claim_86 : Prop :=
  ∀ (K : Type) [Field K] (v : K → ℝ), grDiscrete v →
  ∀ p : K, grUnif v p → ∀ n : ℕ, 0 < n →
    ∃ D U T : Subgroup (grGL n K),
      (∀ A, A ∈ D ↔ grD p A) ∧ (∀ B, B ∈ U ↔ grU B) ∧
      (∀ A ∈ D, ∀ B ∈ U, A * B * A⁻¹ ∈ U) ∧
      (∀ C, C ∈ T ↔ ∃ A ∈ D, ∃ B ∈ U, A * B = C) ∧ (∀ C, C ∈ T ↔ grUpper C) ∧
      grRestrict v D ∧ grRestrict v U ∧ grRestrict v T

noncomputable def grPad (p : ℕ) (x : ℚ) := (padicNorm p x : ℝ)

lemma grPadDisc (p : ℕ) [hp : Fact p.Prime] : grDiscrete (grPad p) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  refine ⟨?_,?_,?_,?_,(p:ℝ)⁻¹,by positivity,inv_lt_one_of_one_lt₀ hp',?_⟩
  · intro x
    unfold grPad
    exact_mod_cast padicNorm.nonneg (p:=p) x
  · intro x
    simp only [grPad,Rat.cast_eq_zero]
    exact ⟨padicNorm.zero_of_padicNorm_eq_zero,fun h => h.symm ▸ padicNorm.zero⟩
  · intro x y
    simp only [grPad,padicNorm.mul,Rat.cast_mul]
  · intro x y
    unfold grPad
    exact_mod_cast padicNorm.nonarchimedean (p:=p) (q:=x) (r:=y)
  intro x hx
  by_cases h : x = 0
  · subst x
    simp [grPad,inv_nonneg]
  simp only [grPad,padicNorm.eq_zpow_of_ne_zero h,Rat.cast_zpow,Rat.cast_natCast] at hx ⊢
  have hl : -padicValRat p x < (0:ℤ) := by
    by_contra! h0
    exact (not_lt_of_ge (one_le_zpow₀ hp'.le h0)) hx
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ hp'.le (by omega)

lemma grPadUnif (p : ℕ) [hp : Fact p.Prime] : grUnif (grPad p) p := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hdisc := grPadDisc p
  have hpv : grPad p p = (p : ℝ)⁻¹ := by
    simp only [grPad,padicNorm.padicNorm_p_of_prime,Rat.cast_inv,Rat.cast_natCast]
  have hnp : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hu := hpv.trans_lt (inv_lt_one_of_one_lt₀ hp')
  refine ⟨hnp,hu,fun x => ⟨?_,?_⟩⟩
  · intro hx
    have hab : grPad p x ≤ grPad p p := by
      by_cases hz : x = 0
      · exact ((hdisc.2.1 x).mpr hz).le.trans (hdisc.1 _)
      rw [hpv,← zpow_neg_one]
      simp only [grPad,padicNorm.eq_zpow_of_ne_zero hz,Rat.cast_zpow,Rat.cast_natCast] at hx ⊢
      have hl : -padicValRat p x < (0:ℤ) := by
        by_contra! h0
        exact (not_lt_of_ge (one_le_zpow₀ hp'.le h0)) hx
      exact zpow_le_zpow_right₀ hp'.le (by omega)
    exact ⟨x / p, by
      rw [grDiscDiv hdisc _ _ hnp,div_le_one (hpv.symm ▸ (by positivity : 0 < (p:ℝ)⁻¹))]
      exact hab,(mul_div_cancel₀ x hnp).symm⟩
  · rintro ⟨y,hy,rfl⟩
    rw [hdisc.2.2.1]
    exact (mul_le_of_le_one_right (hdisc.1 p) hy).trans_lt hu

theorem refute_claim_86 : ¬ claim_86 := by
  intro h
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨D,U,T,hD,hU,_,hT,hupper,_⟩ := h ℚ _ (grPadDisc 2) _ (grPadUnif 2) 1 one_pos
  let C : grGL 1 ℚ := -1
  have hc : grUpper C := fun i j hlt => False.elim (by omega)
  obtain ⟨A,ha,B,hb,he⟩ := (hT C).mp ((hupper C).mpr hc)
  obtain ⟨m,hm⟩ := ((hD A).mp ha).2 0
  have hv := ((hU B).mp hb).2 0
  have e : A.val 0 0 * B.val 0 0 = -1 := by
    have ha := congrArg (fun x : grGL 1 ℚ => x.val 0 0) he
    simpa [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_one,C] using ha
  rw [hm,hv,mul_one] at e
  have hh : 0 < ((2:ℕ):ℚ)^m := by positivity
  exact (not_lt_of_ge (by norm_num : (-1:ℚ) ≤ 0)) (e ▸ hh)

def claim_50 : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra.FiniteType ℤ R],
    let S := R ⧸ nilradical R
    ∃ P : Set (Ideal S), P.Finite ∧ (∀ J ∈ P, J.IsPrime ∧ IsDomain (S ⧸ J)) ∧
       Function.Injective (fun x : S => fun J : ↥P => Ideal.Quotient.mk J.val x)

theorem prove_claim_50 : claim_50 := by
  intro R _ _
  let S := R ⧸ nilradical R
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  haveI : IsNoetherianRing S :=
    isNoetherianRing_of_surjective R S (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  haveI : IsReduced S := (Ideal.isRadical_iff_quotient_reduced _).mp (by
    change (⊥ : Ideal R).radical.radical ≤ (⊥ : Ideal R).radical
    rw [Ideal.radical_idem])
  refine ⟨minimalPrimes S,minimalPrimes.finite_of_isNoetherianRing S,?_,?_⟩
  · intro J hJ
    haveI : J.IsPrime := hJ.1.1
    exact ⟨this,inferInstance⟩
  · intro x y h
    have hx : x - y ∈ sInf (minimalPrimes S) := by
      apply Ideal.mem_sInf.mpr
      intro J hJ
      exact Ideal.Quotient.eq.mp (congrFun h ⟨J,hJ⟩)
    change x - y ∈ sInf (⊥ : Ideal S).minimalPrimes at hx
    rw [Ideal.sInf_minimalPrimes] at hx
    exact sub_eq_zero.mp (Ideal.isRadical_bot hx)

lemma grPadBound {p : ℕ} [hp : Fact p.Prime] (x : ℕ) :
    grPad p x ≤ 1 := by
  unfold grPad
  exact_mod_cast padicNorm.of_nat (p:=p) x

lemma grPadNonPrime {p : ℕ} [hp : Fact p.Prime] (x : ℚ)
    (h : ¬ p ∣ x.den) : grPad p x ≤ 1 := by
  unfold grPad
  have hv : padicNorm p (x.den:ℚ) = 1 := (padicNorm.nat_eq_one_iff _).mpr h
  nth_rw 1 [← x.num_div_den]
  rw [padicNorm.div,hv,div_one]
  exact_mod_cast padicNorm.of_int (p:=p) x.num

lemma grPadIntegral (x : ℚ) (h : ∀ p : ℕ, p.Prime → grPad p x ≤ 1) :
    (x.num:ℚ) = x := by
  apply (Rat.den_eq_one_iff x).mp
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  haveI : Fact p.Prime := ⟨hp⟩
  have ht : padicNorm p (x.den:ℚ) < 1 := (padicNorm.nat_lt_one_iff _).mpr hd
  have hs : padicNorm p x.num = 1 := by
    apply (padicNorm.int_eq_one_iff _).mpr
    intro hx
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes x.reduced (by simpa using Int.natAbs_dvd_natAbs.mpr hx) hd)
  have he : (x.num:ℚ) = x * x.den := (div_eq_iff (Nat.cast_ne_zero.mpr x.den_ne_zero)).mp x.num_div_den
  have hk := h p hp
  unfold grPad at hk
  have hk' : padicNorm p x ≤ 1 := by exact_mod_cast hk
  rw [he,padicNorm.mul] at hs
  exact (ne_of_lt ((mul_le_of_le_one_left (padicNorm.nonneg _) hk').trans_lt ht)) hs

lemma grPadFG {p : ℕ} [hp : Fact p.Prime] (s : Finset ℚ) (h : ¬ p ∣ ∏ x ∈ s, x.den)
    {x : ℚ} (hx : x ∈ Subring.closure (s : Set ℚ)) : grPad p x ≤ 1 := by
  have hd := grPadDisc p
  induction hx using Subring.closure_induction with
  | mem t ht => exact grPadNonPrime t fun a => h (a.trans (Finset.dvd_prod_of_mem _ ht))
  | zero => exact ((hd.2.1 0).mpr rfl).le.trans zero_le_one
  | one => exact (grDiscOne hd).le
  | add a b _ _ ha hb => exact (hd.2.2.2.1 a b).trans (max_le ha hb)
  | neg a _ ha =>
    rw [← neg_one_mul,hd.2.2.1]
    have hu : grPad p (-1) ≤ 1 := by
      unfold grPad
      exact_mod_cast padicNorm.of_int (p:=p) (-1)
    exact mul_le_one₀ hu (hd.1 _) ha
  | mul a b _ _ ha hb => exact (hd.2.2.1 a b).le.trans (mul_le_one₀ ha (hd.1 _) hb)

lemma grPadPow {p : ℕ} [hp : Fact p.Prime] (x : ℚ) (m : ℕ) :
    grPad p (x^m) = (grPad p x)^m := by
  induction m with
  | zero => rw [pow_zero,pow_zero,grDiscOne (grPadDisc p)]
  | succ n ih => rw [pow_succ,pow_succ,(grPadDisc p).2.2.1,ih]

lemma grPadSmall {p : ℕ} [hp : Fact p.Prime] {D : ℕ} (h : p ∣ D) :
    grPad p D ≤ 1/2 := by
  obtain ⟨a,rfl⟩ := h
  rw [Nat.cast_mul,(grPadDisc p).2.2.1]
  refine (mul_le_of_le_one_right ((grPadDisc p).1 _) (grPadBound _)).trans ?_
  simp only [grPad,padicNorm.padicNorm_p_of_prime,Rat.cast_inv,Rat.cast_natCast,one_div]
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
  exact_mod_cast hp.out.two_le

theorem prove_claim_38 : claim_38 := by
  constructor
  · intro K _ _ A _
    exact ⟨∅,by simp,∅,Set.countable_empty,by simp,fun _ =>
      ⟨∅,by simp,fun _ _ => Set.toFinite _⟩⟩
  rintro A ⟨s,rfl⟩
  let D := ∏ q ∈ s, q.den
  have hd : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => q.den_ne_zero)
  let v : ℚ → ℝ := fun q => ‖(q:ℂ)‖
  refine ⟨D.primeFactors.image grPad,?_,{v},Set.countable_singleton _,?_,?_⟩
  · intro w hw
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
    haveI : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
    exact grPadDisc p
  · intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst w
    exact ⟨algebraMap ℚ ℂ,fun _ => rfl⟩
  intro k
  refine ⟨{v},by simp,?_⟩
  intro t ht
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (Real.exp_pos k)) (by norm_num : (1:ℝ)/2 < 1)
  let B : ℚ := (D:ℚ)^m
  have hB : B ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hd)
  obtain ⟨b,hb⟩ := exists_nat_gt (‖(B:ℂ)‖ * t)
  apply ((Set.finite_Icc (-(b:ℤ)) (b:ℤ)).image (fun z : ℤ => (z:ℚ) / B)).subset
  rintro x ⟨hx,hy,hz⟩
  have e : ((B*x).num:ℚ) = B*x := by
    apply grPadIntegral
    intro p hp
    haveI : Fact p.Prime := ⟨hp⟩
    have hv := grPadDisc p
    rw [hv.2.2.1,grPadPow]
    by_cases h : p ∣ D
    · have h1 := hy (grPad p) (Finset.mem_image.mpr ⟨p,hp.mem_primeFactors h hd,rfl⟩)
      exact (mul_le_mul (pow_le_pow_left₀ (hv.1 D) (grPadSmall h) m) h1
        (hv.1 x) (by positivity)).trans ((mul_le_mul_of_nonneg_right hm.le (Real.exp_pos k).le).trans (inv_mul_cancel₀ (Real.exp_pos k).ne').le)
    · exact mul_le_one₀ (pow_le_one₀ (hv.1 D) (grPadBound _) ) (hv.1 x) (grPadFG s h hx)
  refine ⟨(B*x).num,?_,by simp only [e,mul_div_cancel_left₀ _ hB]⟩
  have hn : ‖(((B*x).num:ℚ):ℂ)‖ < b := by
    rw [e,Rat.cast_mul,norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hz v (Finset.mem_singleton_self v)) (norm_nonneg _)) hb
  rw [Rat.cast_intCast,Complex.norm_intCast] at hn
  exact_mod_cast (abs_lt.mp hn).imp le_of_lt le_of_lt

lemma grSDEArch {F : Type} [Field F] [CharZero F] (h : grSDE F) :
    Nonempty (F →+* ℂ) := by
  by_contra hzero
  obtain ⟨N,hN,M,_,hM,hfin⟩ := h (Subring.closure ((∅ : Finset F) : Set F)) ⟨∅,rfl⟩
  obtain ⟨F',hF,hf⟩ := hfin 0
  refine Set.infinite_range_of_injective (Nat.cast_injective (R := F)) ((hf 1 one_pos).subset ?_)
  rintro x ⟨n,rfl⟩
  refine ⟨natCast_mem _ n,fun v hv => ?_,fun v hv => ?_⟩
  · rw [Real.exp_zero]
    have hd := hN v hv
    induction n with
    | zero => rw [Nat.cast_zero,(hd.2.1 0).mpr rfl]; exact zero_le_one
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (hd.2.2.2.1 _ _).trans (max_le ih (grDiscOne hd).le)
  · obtain ⟨e,_⟩ := hM v (hF hv)
    exact (hzero ⟨e⟩).elim

lemma grCHQ {K : Type} [Field K] [Algebra ℚ K] : CharZero K := by
  constructor
  intro a b hab
  apply Nat.cast_injective (R := ℚ)
  apply (algebraMap ℚ K).injective
  simpa only [map_natCast] using hab

def grLeftDist {G : Type} (op : G → G → G) (d : G → G → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
  (∀ x y z, d x z ≤ d x y + d y z) ∧
  (∀ a x y, d (op a x) (op a y) = d x y) ∧ (∀ x r, {y | d x y ≤ r}.Finite)

def grFAD {X : Type} (d : X → X → ℝ) : Prop :=
  ∃ n : ℕ, ∀ r : ℝ, 0 < r → ∃ B : ℝ, ∃ U : Fin (n+1) → Set (Set X),
    (∀ x, ∃ i, ∃ A ∈ U i, x ∈ A) ∧
    (∀ i, ∀ A ∈ U i, ∀ x ∈ A, ∀ y ∈ A, d x y ≤ B) ∧
    (∀ i, ∀ A ∈ U i, ∀ C ∈ U i, A ≠ C → ∀ x ∈ A, ∀ y ∈ C, r ≤ d x y)

def grGrpFAD {G : Type} (op : G → G → G) : Prop :=
  ∃ d : G → G → ℝ, grLeftDist op d ∧ grFAD d

open LaurentPolynomial in
noncomputable def grWrMul {R : Type} [CommRing R] (x y : LaurentPolynomial R × ℤ) :
    LaurentPolynomial R × ℤ := (x.1 + T x.2 * y.1, x.2 + y.2)

abbrev grSLMat (R : Type) [CommRing R] := Matrix (Fin 2) (Fin 2) (LaurentPolynomial R)

def grWrInSL {R : Type} [CommRing R]
    (j : LaurentPolynomial R × ℤ → grSLMat R) : Prop :=
  Function.Injective j ∧
  (∀ x y, j (grWrMul x y) = j x * j y) ∧
  (∀ x, j x 0 0 * j x 1 1 - j x 0 1 * j x 1 0 = 1)

def grWrExact (R : Type) [CommRing R] : Prop :=
  (∀ x y : LaurentPolynomial R × ℤ, (grWrMul x y).2 = x.2 + y.2) ∧
  Function.Surjective (Prod.snd : LaurentPolynomial R × ℤ → ℤ) ∧
  Function.Injective (fun a : LaurentPolynomial R => (a,(0:ℤ))) ∧
  (∀ a b : LaurentPolynomial R, grWrMul (a,0) (b,0) = (a+b,0)) ∧
  (∀ x : LaurentPolynomial R × ℤ, x.2 = 0 ↔ ∃ a, x = (a,0))

open LaurentPolynomial in
def grWrPrinted (A : grSLMat ℤ) : Prop :=
  (∃ n : ℤ, A 0 0 = T n ∧ A 1 1 = T (-n)) ∧ A 1 0 = 0 ∧
   ∀ i : ℤ, ¬ Even i → (A 0 1).coeff i = 0

/- The printed word group requires closure before one even chooses
   coordinates on the abstract wreath product. -/
def rrWrPrintedClosed3336 : Prop :=
  ∀ A B, grWrPrinted A → grWrPrinted B → grWrPrinted (A * B)
def claim_31 : Prop :=
  (∃ j : LaurentPolynomial ℤ × ℤ → grSLMat ℤ, grWrInSL j) ∧
  (¬ grGrpFAD (grWrMul (R:=ℤ))) ∧
  (∃ j : (ℕ →₀ ℤ) → LaurentPolynomial ℤ × ℤ,
    Function.Injective j ∧ ∀ x y, j (x+y) = grWrMul (j x) (j y)) ∧
  (rrWrPrintedClosed3336 ∧ ∃ j : LaurentPolynomial ℤ × ℤ → grSLMat ℤ, grWrInSL j ∧ ∀ A, A ∈ Set.range j ↔ grWrPrinted A) ∧
  (∀ p : ℕ, 1 < p →
    (∃ j : LaurentPolynomial (ZMod p) × ℤ → grSLMat (ZMod p), grWrInSL j) ∧
    grGrpFAD (grWrMul (R:=ZMod p)) ∧ grWrExact (ZMod p) ∧
    grGrpFAD ((· + ·) : LaurentPolynomial (ZMod p) → _ → _) ∧
    grGrpFAD ((· + ·) : ℤ → _ → _))

open LaurentPolynomial in
theorem rrNotWrPrintedClosed3336 : ¬ rrWrPrintedClosed3336 := by
  intro hclosed

  let A : grSLMat ℤ := Matrix.of (fun i k => if i = k then (if i = 0 then T 1 else T (-1)) else 0)
  let B : grSLMat ℤ := Matrix.of (fun i k => if i = 1 ∧ k = 0 then 0 else T 0)
  have ha : grWrPrinted A := by
    refine ⟨⟨1,?_,?_⟩,?_,?_⟩ <;> simp [A]
  have hb : grWrPrinted B := by
    refine ⟨⟨0,?_,?_⟩,?_,?_⟩
    · simp [B]
    · simp [B]
    · simp [B]
    intro i hi
    have h0 : (0:ℤ) ≠ i := by rintro rfl; exact hi ⟨0,by simp⟩
    change (T 0 : LaurentPolynomial ℤ).coeff i = 0
    rw [T_apply,if_neg h0]
  have hc := hclosed A B ha hb

  have he := hc.2.2 1 (by norm_num)
  have ha' : (A * B) 0 1 = T 1 := by simp [Matrix.mul_apply,Fin.sum_univ_two,A,B]
  rw [ha',T_apply,if_pos rfl] at he
  exact one_ne_zero he
theorem refute_claim_31 : ¬ claim_31 := fun h => rrNotWrPrintedClosed3336 h.2.2.2.1.1

structure GrSpace where
  X : Type
  d : X → X → ℝ
  pos : ∀ x y, 0 ≤ d x y
  self : ∀ x, d x x = 0
  comm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

structure GrCtrl where
  l : ℝ → ℝ
  u : ℝ → ℝ
  posL : ∀ a, 0 ≤ a → 0 ≤ l a
  posU : ∀ a, 0 ≤ a → 0 ≤ u a
  incL : Monotone l
  incU : Monotone u
  proper : ∀ r : ℝ, ∃ t : ℝ, 0 ≤ t ∧ r ≤ l t

def grIdCtrl : GrCtrl :=
  ⟨id,id,fun _ h => h,fun _ h => h,monotone_id,monotone_id,
    fun r => ⟨max 0 r,le_max_left ..,le_max_right ..⟩⟩

def grComCtrl (A B : GrCtrl) : GrCtrl :=
  ⟨B.l ∘ A.l,B.u ∘ A.u,fun a h => B.posL _ (A.posL a h),fun a h => B.posU _ (A.posU a h),
     B.incL.comp A.incL,B.incU.comp A.incU,by
       intro r
       obtain ⟨t,_,ht⟩ := B.proper r
       obtain ⟨s,hs,h⟩ := A.proper t
       exact ⟨s,hs,ht.trans (B.incL h)⟩⟩

def grEmb (X Y : GrSpace) (A : GrCtrl) (f : X.X → Y.X) : Prop :=
  ∀ x y, A.l (X.d x y) ≤ Y.d (f x) (f y) ∧ Y.d (f x) (f y) ≤ A.u (X.d x y)

lemma grEmbComp {X Y Z : GrSpace} {A B : GrCtrl} {f : X.X → Y.X} {g : Y.X → Z.X}
    (hf : grEmb X Y A f) (hg : grEmb Y Z B g) : grEmb X Z (grComCtrl A B) (g ∘ f) :=
  fun x y => ⟨(B.incL (hf x y).1).trans (hg _ _).1,(hg _ _).2.trans (B.incU (hf x y).2)⟩

def grInv (X Y : GrSpace) (A B : GrCtrl) (c : ℝ) (f : X.X → Y.X) (g : Y.X → X.X) : Prop :=
  grEmb X Y A f ∧ grEmb Y X B g ∧ (∀ x, X.d x (g (f x)) ≤ c) ∧ (∀ y, Y.d y (f (g y)) ≤ c)

def grPair (A B : GrCtrl) (c : ℝ) (X Y : GrSpace) : Prop :=
  ∃ f : X.X → Y.X, ∃ g : Y.X → X.X, grInv X Y A B c f g

def grPairBound (A B : GrCtrl) (c d : ℝ) := max (c + B.u d) (d + A.u c)

lemma grInvComp {X Y Z : GrSpace} {A B D E : GrCtrl} {c d : ℝ}
    {f : X.X → Y.X} {g : Y.X → X.X} {h : Y.X → Z.X} {i : Z.X → Y.X}
    (hf : grInv X Y A B c f g) (hh : grInv Y Z D E d h i) :
    grInv X Z (grComCtrl A D) (grComCtrl E B) (grPairBound D B c d) (h ∘ f) (g ∘ i) := by
  rcases hf with ⟨hf,hg,hgf,hfg⟩
  rcases hh with ⟨hh,hi,hih,hhi⟩
  refine ⟨grEmbComp hf hh,grEmbComp hi hg,fun x => ?_,fun z => ?_⟩
  · exact (X.tri _ (g (f x)) _).trans ((add_le_add (hgf x)
      ((hg (f x) _).2.trans (B.incU (hih _)))).trans (le_max_left ..))
  · exact (Z.tri _ (h (i z)) _).trans ((add_le_add (hhi z)
      ((hh (i z) _).2.trans (D.incU (hfg _)))).trans (le_max_right ..))

def GrFam := {s : Set GrSpace // s.Countable ∧ ∀ X ∈ s, ∀ x y, X.d x y = 0 → x = y}

def grCE (S T : GrFam) : Prop :=
  ∃ A B : GrCtrl, ∃ c : ℝ, 0 < c ∧
    (∀ X ∈ S.val, ∃ Y ∈ T.val, grPair A B c X Y) ∧
    (∀ Y ∈ T.val, ∃ X ∈ S.val, grPair A B c X Y)
/- For all families the first printed bound together with properness
   already forces a uniform reverse-composite bound. The following
   auxiliary relation uses no assertion involving f applied to y. -/
def rrFirstPair3336 (A B : GrCtrl) (c : ℝ) (X Y : GrSpace) : Prop :=
  ∃ f : X.X → Y.X, ∃ g : Y.X → X.X,
    grEmb X Y A f ∧ grEmb Y X B g ∧ ∀ x, X.d x (g (f x)) ≤ c

def rrFirstCE3336 (S T : GrFam) : Prop :=
  ∃ A B : GrCtrl, ∃ c : ℝ, 0 < c ∧
    (∀ X ∈ S.val, ∃ Y ∈ T.val, rrFirstPair3336 A B c X Y) ∧
    (∀ Y ∈ T.val, ∃ X ∈ S.val, rrFirstPair3336 A B c X Y)

theorem rrFirstIff3336 (S T : GrFam) : rrFirstCE3336 S T ↔ grCE S T := by
  constructor
  · rintro ⟨A,B,c,hc,h₁,h₂⟩
    obtain ⟨t,_,ht⟩ := B.proper (c+1)
    have recover : ∀ X Y, rrFirstPair3336 A B c X Y → grPair A B (max c t) X Y := by
      rintro X Y ⟨f,g,hf,hg,h⟩
      refine ⟨f,g,hf,hg,fun x => (h x).trans (le_max_left ..),fun y => ?_⟩
      apply le_trans _ (le_max_right c t)
      by_contra! hbad
      have hle := (ht.trans (B.incL hbad.le)).trans ((hg y (f (g y))).1.trans (h (g y)))
      linarith
    refine ⟨A,B,max c t,hc.trans_le (le_max_left ..),fun X hx => ?_,fun Y hy => ?_⟩
    · obtain ⟨Y,hy,h⟩ := h₁ X hx
      exact ⟨Y,hy,recover X Y h⟩
    · obtain ⟨X,hx,h⟩ := h₂ Y hy
      exact ⟨X,hx,recover X Y h⟩
  · rintro ⟨A,B,c,hc,h₁,h₂⟩
    refine ⟨A,B,c,hc,fun X hx => ?_,fun Y hy => ?_⟩
    · obtain ⟨Y,hy,f,g,hf,hg,h,_⟩ := h₁ X hx
      exact ⟨Y,hy,f,g,hf,hg,h⟩
    · obtain ⟨X,hx,f,g,hf,hg,h,_⟩ := h₂ Y hy
      exact ⟨X,hx,f,g,hf,hg,h⟩
/- Printed (3.3), p.10: d(x,gf(x)) ≤ C and d(y,gf(y)) ≤ C.
   The second gf does not have domain Y for arbitrary f : X → Y.
   The following statement concerns *families* as the last two sentences
   specify. Their definition explicitly requires both composites. -/
def claim_79 : Prop := Equivalence grCE

lemma grInvId (X : GrSpace) : grInv X X grIdCtrl grIdCtrl 1 id id :=
  ⟨fun _ _ => ⟨le_rfl,le_rfl⟩,fun _ _ => ⟨le_rfl,le_rfl⟩,
    fun x => (X.self x).le.trans zero_le_one,fun x => (X.self x).le.trans zero_le_one⟩

theorem prove_claim_79 : claim_79 := by
  constructor
  · intro S
    have hi : ∀ X ∈ S.val, ∃ Y ∈ S.val, grPair grIdCtrl grIdCtrl 1 X Y :=
      fun X hx => ⟨X,hx,id,id,grInvId X⟩
    exact ⟨grIdCtrl,grIdCtrl,1,one_pos,hi,fun X hx => ⟨X,hx,id,id,grInvId X⟩⟩
  · rintro S T ⟨A,B,c,hc,hst,hts⟩
    have hs : ∀ X Y, grPair A B c X Y → grPair B A c Y X := by
      rintro X Y ⟨f,g,hf,hg,h1,h2⟩
      exact ⟨g,f,hg,hf,h2,h1⟩
    refine ⟨B,A,c,hc,fun Y hy => ?_,fun X hx => ?_⟩
    · obtain ⟨X,hx,h⟩ := hts Y hy
      exact ⟨X,hx,hs _ _ h⟩
    · obtain ⟨Y,hy,h⟩ := hst X hx
      exact ⟨Y,hy,hs _ _ h⟩
  · rintro S T U ⟨A,B,c,hc,hst,hts⟩ ⟨D,E,d,hd,htu,hut⟩
    refine ⟨grComCtrl A D,grComCtrl E B,grPairBound D B c d,
      lt_of_lt_of_le (add_pos_of_pos_of_nonneg hc (B.posU d hd.le)) (le_max_left ..),
      fun X hx => ?_,fun Z hz => ?_⟩
    · obtain ⟨Y,hy,f,g,hfg⟩ := hst X hx
      obtain ⟨Z,hz,h,i,hhi⟩ := htu Y hy
      exact ⟨Z,hz,_,_,grInvComp hfg hhi⟩
    · obtain ⟨Y,hy,h,i,hhi⟩ := hut Z hz
      obtain ⟨X,hx,f,g,hfg⟩ := hts Y hy
      exact ⟨X,hx,_,_,grInvComp hfg hhi⟩

def grMan (M : GrSpace) [TopologicalSpace M.X] : Prop :=
  T2Space M.X ∧ SecondCountableTopology M.X ∧
  (∃ n : ℕ, ∀ x : M.X, ∃ e : OpenPartialHomeomorph M.X (Fin n → ℝ), x ∈ e.source) ∧
  Continuous (fun z : M.X × M.X => M.d z.1 z.2) ∧
  ∀ x r, 0 < r → IsCompact (closure {y | M.d x y < r})

def grCoarse (M N : GrSpace) (f : M.X → N.X) : Prop :=
  ∃ A B : GrCtrl, ∃ c : ℝ, 0 < c ∧ ∃ g : N.X → M.X, grInv M N A B c f g

def grMetricSub (M : GrSpace) (S : Set M.X) : GrSpace :=
  ⟨S,fun x y => M.d x y,fun x y => M.pos x y,fun x => M.self x,
    fun x y => M.comm x y,fun x y z => M.tri x y z⟩

def grNet (M : GrSpace) (S : Set M.X) : Prop :=
  (∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ M.d x y) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ x, ∃ y ∈ S, M.d x y < C

def grGeom (M : GrSpace) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ R : ℝ, 0 < R → ∃ N : ℕ, 0 < N ∧
    ∀ x, ∃ f : Fin N → M.X, ∀ y, M.d x y < R → ∃ i, M.d (f i) y < r

def grDiscrGeom (M : GrSpace) (S : Set M.X) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ N : ℕ, 0 < N ∧
    ∀ x ∈ S, ∀ f : Fin (N+1) → M.X, (∀ i, f i ∈ S ∧ M.d x (f i) < r) → ¬ Function.Injective f

def claim_93 : Prop :=
  ∀ (M : GrSpace) [TopologicalSpace M.X], grMan M → ∀ S, grNet M S →
   grCoarse (grMetricSub M S) M (fun x => x.val) ∧
   (∀ T, grNet M T → ∃ f, grCoarse (grMetricSub M S) (grMetricSub M T) f) ∧
   (grGeom M → grDiscrGeom M S)

noncomputable def grSq (x : ℝ) : ℝ := x * |x|
noncomputable def grDist (x y : ℝ) : ℝ := |x-y| + min 1 |grSq x - grSq y|

lemma grDistLo (x y : ℝ) : |x-y| ≤ grDist x y :=
  le_add_of_nonneg_right (le_min zero_le_one (abs_nonneg _))

lemma grDistHi (x y : ℝ) : grDist x y ≤ |x-y| + 1 :=
  add_le_add le_rfl (min_le_left ..)

noncomputable def grLine : GrSpace where
  X := ℝ
  d := grDist
  pos x y := (abs_nonneg _).trans (grDistLo x y)
  self x := by simp [grDist]
  comm x y := by unfold grDist; rw [abs_sub_comm x,abs_sub_comm (grSq x)]
  tri x y z := by
    unfold grDist
    rw [add_add_add_comm |x-y|]
    apply add_le_add (abs_sub_le _ _ _)
    have h := abs_sub_le (grSq x) (grSq y) (grSq z)
    have a := abs_nonneg (grSq x - grSq y)
    have b := abs_nonneg (grSq y - grSq z)
    have c := min_le_left (1:ℝ) |grSq x - grSq z|
    rw [min_def 1 |grSq x - grSq y|, min_def 1 |grSq y - grSq z|]
    split <;> split <;> first | linarith | exact (min_le_right ..).trans h

lemma grLineMan : @grMan grLine (inferInstanceAs (TopologicalSpace ℝ)) := by
  refine ⟨inferInstanceAs (T2Space ℝ),inferInstanceAs (SecondCountableTopology ℝ),?_,?_,?_⟩
  · exact ⟨1,fun _ => ⟨(Homeomorph.funUnique (Fin 1) ℝ).symm.toOpenPartialHomeomorph,Set.mem_univ _⟩⟩
  · change Continuous (fun z : ℝ × ℝ => grDist z.1 z.2)
    unfold grDist grSq
    fun_prop
  · change ∀ x r : ℝ, 0 < r → IsCompact (closure {y | grDist x y < r})
    intro x r _
    apply (isCompact_Icc (a:=x-r) (b:=x+r)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_Icc
    intro y h
    obtain ⟨hl,hr⟩ := abs_lt.mp ((grDistLo x y).trans_lt h)
    exact ⟨by linarith,by linarith⟩

lemma grLineGeom : grGeom grLine := by
  refine ⟨3,by norm_num,fun R hR => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt R
  refine ⟨2*n+3,by omega,?_⟩
  change ∀ x : ℝ, ∃ f : Fin (2*n+3) → ℝ, ∀ y : ℝ, grDist x y < R → ∃ i, grDist (f i) y < 3
  intro x
  refine ⟨fun i => x + (i.val:ℝ) - (n+1),?_⟩
  intro y hy
  obtain ⟨hl,hr⟩ := abs_lt.mp ((grDistLo x y).trans_lt hy)
  let k := ⌊y-x⌋
  have hl' : (k:ℝ) ≤ y-x := Int.floor_le _
  have hr' : y-x < (k:ℝ)+1 := Int.lt_floor_add_one _
  have hg : 0 ≤ k + (n+1:ℤ) := by
    have h' : (0:ℝ) ≤ (k:ℝ) + (n+1) := by linarith
    exact_mod_cast h'
  have hh : k < (n:ℤ) := by exact_mod_cast (show (k:ℝ) < (n:ℝ) by linarith)
  refine ⟨⟨(k+(n+1:ℤ)).toNat,by omega⟩,?_⟩
  apply (grDistHi _ _).trans_lt
  have he : ((k+(n+1:ℤ)).toNat:ℝ) = (k:ℝ)+(n+1) := by exact_mod_cast Int.toNat_of_nonneg hg
  simp only [he]
  rw [abs_of_nonpos (by linarith)]
  linarith

def grGrid : Set ℝ := {x | ∃ k : ℤ, grSq x = k}

lemma grGridInt (k : ℤ) : (k : ℝ) ∈ grGrid := by
  exact ⟨k * |k|,by simp [grSq]⟩

lemma grSqMono : StrictMono grSq := by
  intro x y h
  unfold grSq
  by_cases hx : x < 0
  · rw [abs_of_neg hx]
    rcases lt_or_ge y 0 with hy|hy
    · rw [abs_of_neg hy]; nlinarith
    · rw [abs_of_nonneg hy]; nlinarith
  · rw [abs_of_nonneg (le_of_not_gt hx),abs_of_nonneg (le_trans (le_of_not_gt hx) h.le)]
    nlinarith

lemma grLineNet : grNet grLine grGrid := by
  change (∃ r : ℝ, 0 < r ∧ ∀ x ∈ grGrid, ∀ y ∈ grGrid, x ≠ y → r ≤ grDist x y) ∧
     ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ∃ y ∈ grGrid, grDist x y < C
  constructor
  · refine ⟨1,one_pos,?_⟩
    rintro x ⟨i,hi⟩ y ⟨j,hj⟩ h
    have hij : i ≠ j := by
      intro eq
      apply h
      apply grSqMono.injective
      rw [hi,hj,eq]
    have hu : (1:ℤ) ≤ |i-j| := by
      have := abs_pos.mpr (sub_ne_zero.mpr hij)
      omega
    unfold grDist
    rw [hi,hj]
    exact (le_min le_rfl (by exact_mod_cast hu)).trans (le_add_of_nonneg_left (abs_nonneg _))
  · refine ⟨2,by norm_num,fun x => ⟨⌊x⌋,grGridInt _,?_⟩⟩
    apply (grDistHi _ _).trans_lt
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
    linarith [Int.lt_floor_add_one x]

lemma grGridNoGeom : ¬ grDiscrGeom grLine grGrid := by
  intro h
  obtain ⟨n,hn,hu⟩ := h 3 (by norm_num)
  let f : Fin (n+1) → ℝ := fun i => Real.sqrt ((n:ℝ)^2 + (i.val:ℝ))
  have eq : ∀ i, grSq (f i) = (n:ℝ)^2 + (i.val:ℝ) := by
    intro i
    unfold grSq f
    rw [abs_of_nonneg (Real.sqrt_nonneg _),← pow_two,Real.sq_sqrt (by positivity)]
  have hgrid : (n:ℝ) ∈ grGrid := by simpa using grGridInt n
  apply hu (n:ℝ) hgrid f
  · intro i
    refine ⟨⟨(n:ℤ)^2 + (i.val:ℤ),by rw [eq]; push_cast; rfl⟩,?_⟩
    change grDist (n:ℝ) (f i) < 3
    apply (grDistHi _ _).trans_lt
    have h1 : (f i)^2 = (n:ℝ)^2 + (i.val:ℝ) := Real.sq_sqrt (by positivity)
    have h2 : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have h3 : 0 ≤ f i := Real.sqrt_nonneg _
    have h4 : 0 ≤ (n:ℝ) := by positivity
    have h5 : 0 ≤ (i.val:ℝ) := by positivity
    have h6 : (n:ℝ) ≤ f i := by nlinarith
    have h7 : f i ≤ n+1 := by nlinarith
    rw [abs_of_nonpos (by linarith)]
    linarith
  · intro i j h
    have a := congrArg grSq h
    rw [eq,eq] at a
    exact Fin.ext (by exact_mod_cast add_left_cancel a)

theorem refute_claim_93 : ¬ claim_93 := by
  intro h
  exact grGridNoGeom ((@h grLine (inferInstanceAs (TopologicalSpace ℝ)) grLineMan
    grGrid grLineNet).2.2 grLineGeom)

def grTopMan (Y : Type) [TopologicalSpace Y] : Prop :=
  T2Space Y ∧ SecondCountableTopology Y ∧
   ∃ n : ℕ, ∀ x : Y, ∃ e : OpenPartialHomeomorph Y (Fin n → ℝ), x ∈ e.source

def grSimply (Y : Type) [TopologicalSpace Y] : Prop :=
  PathConnectedSpace Y ∧
    ∀ p : unitInterval → Y, Continuous p → p 0 = p 1 →
      ∃ F : unitInterval × unitInterval → Y, Continuous F ∧
       (∀ s, F (s,0) = p s) ∧ (∀ s, F (s,1) = p 0) ∧ (∀ t, F (0,t) = p 0 ∧ F (1,t) = p 0)

def grDeck {G Y : Type} [AddGroup G] [TopologicalSpace Y] (a : G → Y → Y) : Prop :=
  grTopMan Y ∧ grSimply Y ∧ (∀ y, a 0 y = y) ∧
   (∀ g h y, a (g+h) y = a g (a h y)) ∧ (∀ g, Continuous (a g)) ∧
   (∀ g y, a g y = y → g = 0) ∧
   (∀ K L : Set Y, IsCompact K → IsCompact L → {g | ∃ y ∈ K, a g y ∈ L}.Finite) ∧
   (∃ K : Set Y, IsCompact K ∧ ∀ y, ∃ g, ∃ z ∈ K, a g z = y)

def grPseudo {Y : Type} (d : Y → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
    (∀ x y z, d x z ≤ d x y + d y z)

def grAsSpace {Y : Type} (d : Y → Y → ℝ) (h : grPseudo d) : GrSpace :=
  ⟨Y,d,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

def grWord {G : Type} [AddGroup G] (w : G → G → ℝ) : Prop :=
  grPseudo w ∧ (∀ x y, w x y = 0 → x = y) ∧ (∀ g h k, w (g+h) (g+k) = w h k) ∧
    {g | w 0 g ≤ 1}.Finite ∧
    ∀ x y, x ≠ y → ∃ z, w x z = 1 ∧ w z y + 1 = w x y

def grCut {G Y : Type} [AddGroup G] [TopologicalSpace Y] (a : G → Y → Y) (c : Y → ℝ) : Prop :=
  Continuous c ∧ (∃ K : Set Y, IsCompact K ∧ ∀ x, x ∉ K → c x = 0) ∧
    (∀ y, 0 ≤ c y) ∧ ∀ y, ∑' g, c (a g y) = 1

noncomputable def grCutD {G Y : Type} [AddGroup G] (a : G → Y → Y) (c : Y → ℝ)
    (w : G → G → ℝ) (x y : Y) : ℝ :=
  ∑' p : G × G, c (a (-p.1) x) * c (a (-p.2) y) * w p.1 p.2

def claim_92 : Prop :=
  ∀ (G Y : Type) [AddGroup G] [TopologicalSpace Y] (a : G → Y → Y), grDeck a →
  ∀ (c : Y → ℝ) (w : G → G → ℝ), grCut a c → ∀ hw : grWord w,
   ∃ h : grPseudo (grCutD a c w),
    @grMan (grAsSpace _ h) (inferInstanceAs (TopologicalSpace Y)) ∧
    (∀ g x y, grCutD a c w (a g x) (a g y) = grCutD a c w x y) ∧
    (∃ f, grCoarse (grAsSpace _ h) (grAsSpace w hw.1) f) ∧
    (∀ c' w', grCut a c' → grWord w' → ∀ h' : grPseudo (grCutD a c' w'),
      grCoarse (grAsSpace _ h) (grAsSpace _ h') (fun y => y))

noncomputable def grShift (g : ℤ) (x : ℝ) : ℝ := g+x
noncomputable def grWalk (g h : ℤ) : ℝ := |(g:ℝ)-h|
noncomputable def grTent (x : ℝ) : ℝ := max 0 (1 - |x|)

lemma grShiftDeck : grDeck grShift := by
  refine ⟨⟨inferInstance,inferInstance,1,fun _ =>
    ⟨(Homeomorph.funUnique (Fin 1) ℝ).symm.toOpenPartialHomeomorph,Set.mem_univ _⟩⟩,
    ⟨inferInstance,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · intro p hp h
    refine ⟨fun z => (1 - (z.2:ℝ)) * p z.1 + (z.2 : ℝ)*p 0, by fun_prop,?_,?_,?_⟩
    · simp
    · simp
    intro t
    simp only [← h]
    constructor <;> ring
  · simp [grShift]
  · simp [grShift,add_assoc]
  · intro g; unfold grShift; fun_prop
  · simp [grShift]
  · intro K L hK hL
    obtain ⟨kl,hkl⟩ := hK.bddBelow
    obtain ⟨ku,hku⟩ := hK.bddAbove
    obtain ⟨ll,hll⟩ := hL.bddBelow
    obtain ⟨lu,hlu⟩ := hL.bddAbove
    apply (Set.finite_Icc ⌊ll-ku⌋ ⌈lu-kl⌉).subset
    rintro g ⟨y,hy,hgy⟩
    obtain ⟨a,b,c,d⟩ := And.intro (hkl hy) (And.intro (hku hy) (And.intro (hll hgy) (hlu hgy)))
    unfold grShift at c d
    exact ⟨(by simpa using (Int.floor_mono (show ll-ku ≤ (g:ℝ) by linarith))),
      (by simpa using (Int.ceil_mono (show (g:ℝ) ≤ lu-kl by linarith)))⟩
  · refine ⟨Set.Icc 0 1,isCompact_Icc,fun y => ⟨⌊y⌋,y-⌊y⌋,?_,?_⟩⟩
    · exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one y]⟩
    · simp [grShift]

lemma grWalkWord : grWord grWalk := by
  refine ⟨⟨fun _ _ => abs_nonneg _,by simp [grWalk],fun _ _ => abs_sub_comm _ _,
    fun _ _ _ => abs_sub_le _ _ _⟩,?_,?_,?_,?_⟩
  · simp [grWalk,sub_eq_zero]
  · simp [grWalk]
  · apply (Set.finite_Icc (-1:ℤ) 1).subset
    intro g h
    have hh : |(g:ℝ)| ≤ 1 := by simpa [grWalk] using h
    exact_mod_cast abs_le.mp hh
  · intro x y h
    rcases lt_or_gt_of_ne h with hl|hr
    · have ht : (x:ℝ)+1 ≤ y := by exact_mod_cast (show x+1 ≤ y by omega)
      refine ⟨x+1,by simp [grWalk],?_⟩
      unfold grWalk; push_cast
      rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
      ring
    · have ht : (y:ℝ)+1 ≤ x := by exact_mod_cast (show y+1 ≤ x by omega)
      refine ⟨x-1,by simp [grWalk],?_⟩
      unfold grWalk; push_cast
      rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
      ring

lemma grTentSupport (x : ℝ) (k : ℤ) (h : k + x ≤ 0) (h' : 0 ≤ k + 1 + x) (i : ℤ)
    (hi : i ∉ ({k,k+1} : Finset ℤ)) : grTent (grShift i x) = 0 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  apply max_eq_left
  apply sub_nonpos.mpr
  unfold grShift
  rcases (show i ≤ k-1 ∨ k+2 ≤ i by omega) with h₁|h₂
  · have ha : (i:ℝ) ≤ k-1 := by exact_mod_cast h₁
    exact le_trans (by linarith) (neg_le_abs _)
  · have ha : (k:ℝ)+2 ≤ i := by exact_mod_cast h₂
    exact le_trans (by linarith) (le_abs_self _)

lemma grTentCut : grCut grShift grTent := by
  refine ⟨by unfold grTent; fun_prop,⟨Set.Icc (-1) 1,isCompact_Icc,?_⟩,
    fun _ => le_max_left ..,?_⟩
  · intro x hx
    exact max_eq_left (sub_nonpos.mpr (le_of_not_ge (fun h => hx (abs_le.mp h))))
  intro x
  let k : ℤ := ⌊-x⌋
  have h : (k:ℝ)+x ≤ 0 := by dsimp [k]; linarith [Int.floor_le (-x)]
  have h' : 0 ≤ (k:ℝ)+1+x := by dsimp [k]; linarith [Int.lt_floor_add_one (-x)]
  rw [tsum_eq_sum (grTentSupport x k h h'),Finset.sum_pair (by omega : k ≠ k+1)]
  unfold grTent grShift
  push_cast
  rw [abs_of_nonpos h,abs_of_nonneg h',max_eq_right (by linarith),max_eq_right (by linarith)]
  ring

lemma grTentDiagonal : grCutD grShift grTent grWalk (1/2) (1/2) = 1/2 := by
  have h : ∀ i : ℤ, i ∉ ({0,1} : Finset ℤ) → grTent (grShift (-i) (1/2)) = 0 := by
    intro i hi
    apply grTentSupport (1/2) (-1) (by norm_num) (by norm_num)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢
    omega
  unfold grCutD
  rw [tsum_eq_sum (s := (({0,1} : Finset ℤ) ×ˢ ({0,1} : Finset ℤ)))]
  · rw [Finset.sum_product]
    norm_num [Finset.sum_insert,grWalk,grShift,grTent]
  · rintro ⟨i,j⟩ hij
    by_cases hi : i ∈ ({0,1} : Finset ℤ)
    · have hj : j ∉ ({0,1} : Finset ℤ) := fun cj => hij (Finset.mem_product.mpr ⟨hi,cj⟩)
      simp only [h _ hj,mul_zero,zero_mul]
    · simp only [h _ hi,zero_mul]

theorem refute_claim_92 : ¬ claim_92 := by
  intro h
  obtain ⟨hd,_⟩ := h ℤ ℝ grShift grShiftDeck grTent grWalk grTentCut grWalkWord
  have hz := hd.2.1 (1/2)
  rw [grTentDiagonal] at hz
  norm_num at hz

def grBound (M N : GrSpace) [TopologicalSpace M.X] [TopologicalSpace N.X] (f : M.X → N.X) : Prop :=
  Continuous f ∧ ∃ g, grCoarse N M g ∧ ∃ K : ℝ, 0 < K ∧ ∀ x, M.d x (g (f x)) ≤ K

def grBHomeo (M N : GrSpace) [TopologicalSpace M.X] [TopologicalSpace N.X]
    (f : M.X → N.X) : Prop :=
  (∃ e : M.X ≃ₜ N.X, ∀ x, f x = e x) ∧ grCoarse M N f

def claim_90 : Prop :=
  (∀ (M : GrSpace) [TopologicalSpace M.X], grMan M → grBound M M id) ∧
  (∀ (M N O : GrSpace) [TopologicalSpace M.X] [TopologicalSpace N.X] [TopologicalSpace O.X],
    grMan M → grMan N → grMan O → ∀ f g, grBound M N f → grBound N O g → grBound M O (g ∘ f)) ∧
  (∀ (M N : GrSpace) [TopologicalSpace M.X] [TopologicalSpace N.X],
    grMan M → grMan N → ∀ f, grBHomeo M N f ↔
      grBound M N f ∧ ∃ g, grBound N M g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f)

theorem grCoarseInv {M N : GrSpace} {A B : GrCtrl} {c : ℝ} {f : M.X → N.X} {g : N.X → M.X}
    (hc : 0 < c) (h : grInv M N A B c f g) : grCoarse N M g :=
  ⟨B,A,c,hc,f,h.2.1,h.1,h.2.2.2,h.2.2.1⟩

def grCloseCtrl (A : GrCtrl) (k : ℝ) (hk : 0 ≤ k) : GrCtrl :=
  ⟨fun r => max 0 (A.l r - 2*k),fun r => A.u r + 2*k,
    fun _ _ => le_max_left ..,fun r hr => add_nonneg (A.posU r hr) (by positivity),
    fun _ _ h => max_le_max le_rfl (sub_le_sub (A.incL h) le_rfl),
    fun _ _ h => add_le_add (A.incU h) le_rfl, by
      intro r
      obtain ⟨t,ht,hr⟩ := A.proper (r+2*k)
      exact ⟨t,ht,(le_sub_iff_add_le.mpr hr).trans (le_max_right ..)⟩⟩

lemma grBoundCoarse {M N : GrSpace} [TopologicalSpace M.X] [TopologicalSpace N.X]
    {f : M.X → N.X} (h : grBound M N f) : grCoarse M N f := by
  obtain ⟨_,g,⟨A,B,c,hc,p,hg,hp,hpg,hgp⟩,k,hk,hf⟩ := h
  let C := c + B.u k
  have hc' : 0 < C := add_pos_of_pos_of_nonneg hc (B.posU k hk.le)
  have hfp : ∀ x, N.d (f x) (p x) ≤ C := by
    intro x
    refine (N.tri _ (p (g (f x))) _).trans (add_le_add (hpg _) ((hp _ _).2.trans (B.incU ?_)))
    rw [M.comm]
    exact hf x
  let D := max k (c+C)
  refine ⟨grCloseCtrl B C hc'.le,A,D,lt_of_lt_of_le hk (le_max_left ..),g,
    ?_,hg,fun x => (hf x).trans (le_max_left ..),fun y => ?_⟩
  · intro x y
    constructor
    · apply max_le (N.pos _ _)
      have ht := N.tri (p x) (f x) (p y)
      rw [N.comm (p x) (f x)] at ht
      linarith [N.tri (f x) (f y) (p y),hfp x,hfp y,(hp x y).1]
    · change _ ≤ B.u (M.d x y) + 2*C
      have ht := N.tri (p x) (p y) (f y)
      rw [N.comm (p y) (f y)] at ht
      linarith [N.tri (f x) (p x) (f y),hfp x,hfp y,(hp x y).2]
  · refine (N.tri _ (p (g y)) _).trans ((add_le_add (hpg y) ?_).trans (le_max_right ..))
    rw [N.comm]
    exact hfp _

lemma grCoarseBound {M N : GrSpace} [TopologicalSpace M.X] [TopologicalSpace N.X]
    {f : M.X → N.X} (hf : Continuous f) (h : grCoarse M N f) : grBound M N f := by
  obtain ⟨A,B,c,hc,g,hg⟩ := h
  exact ⟨hf,g,grCoarseInv hc hg,c,hc,hg.2.2.1⟩

lemma grCoarseComp {M N O : GrSpace} {f : M.X → N.X} {g : N.X → O.X}
    (hf : grCoarse M N f) (hg : grCoarse N O g) : grCoarse M O (g ∘ f) := by
  obtain ⟨A,B,c,hc,i,hi⟩ := hf
  obtain ⟨D,E,d,hd,j,hj⟩ := hg
  exact ⟨_,_,_,lt_of_lt_of_le (add_pos_of_pos_of_nonneg hc (B.posU d hd.le)) (le_max_left ..),
    _,grInvComp hi hj⟩

theorem prove_claim_90 : claim_90 := by
  refine ⟨fun M _ _ => ?_,fun M N O _ _ _ _ _ _ f g hf hg => ?_,fun M N _ _ _ _ f => ?_⟩
  · exact grCoarseBound continuous_id ⟨_,_,1,one_pos,_,grInvId M⟩
  · exact grCoarseBound (hg.1.comp hf.1) (grCoarseComp (grBoundCoarse hf) (grBoundCoarse hg))
  constructor
  · rintro ⟨⟨e,he⟩,hf⟩
    have hfe := funext he
    subst f
    refine ⟨grCoarseBound e.continuous hf,e.symm,
      ⟨e.symm.continuous,e,hf,1,one_pos,?_⟩,e.left_inv,e.right_inv⟩
    intro y
    rw [e.apply_symm_apply,N.self]
    exact zero_le_one
  · rintro ⟨hf,g,hg,h1,h2⟩
    exact ⟨⟨⟨⟨f,g,h1,h2⟩,hf.1,hg.1⟩,fun _ => rfl⟩,grBoundCoarse hf⟩

def grBoundHom (M N : GrSpace) [TopologicalSpace M.X] [TopologicalSpace N.X]
    (f g : M.X → N.X) : Prop :=
  ∃ F : M.X × unitInterval → N.X, Continuous F ∧
    (∀ x, F (x,0) = f x) ∧ (∀ x, F (x,1) = g x) ∧
    (∃ p, grCoarse N M p ∧ ∃ K : ℝ, 0 < K ∧ ∀ x t, M.d x (p (F (x,t))) ≤ K)

def grUnifContract (M : GrSpace) [TopologicalSpace M.X] : Prop :=
  ∀ r : ℝ, 0 < r → ∃ R : ℝ, r ≤ R ∧ ∀ x,
    ∃ F : {y : M.X // M.d x y < r} × unitInterval → M.X,
      Continuous F ∧ (∀ y, F (y,0) = y.val) ∧ (∃ z, ∀ y, F (y,1) = z) ∧
        ∀ y t, M.d x (F (y,t)) < R

def claim_91 : Prop :=
  ∀ (M N : GrSpace) [TopologicalSpace M.X] [TopologicalSpace N.X], grMan M → grMan N →
   ∀ f g, grBound M N f → grBound N M g →
    grBoundHom M M (g ∘ f) id → grBoundHom N N (f ∘ g) id →
    (grUnifContract M ↔ grUnifContract N)

noncomputable def grFirst (t : unitInterval) : unitInterval :=
  ⟨max 0 (1 - 2*(t:ℝ)),le_max_left .., max_le zero_le_one (by linarith [t.2.1])⟩

noncomputable def grLast (t : unitInterval) : unitInterval :=
  ⟨max 0 (2*(t:ℝ)-1),le_max_left ..,max_le zero_le_one (by linarith [t.2.2])⟩

lemma grGlue {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (A B : Y × unitInterval → Z) (ha : Continuous A) (hb : Continuous B)
    (h : ∀ y, A (y,0) = B (y,0)) :
    ∃ F : Y × unitInterval → Z, Continuous F ∧ (∀ y, F (y,0) = A (y,1)) ∧
    (∀ y, F (y,1) = B (y,1)) ∧
    ∀ y t, ∃ s, F (y,t) = A (y,s) ∨ F (y,t) = B (y,s) := by
  let F := fun x : Y × unitInterval =>
    if (x.2:ℝ) ≤ 1/2 then A (x.1,grFirst x.2) else B (x.1,grLast x.2)
  refine ⟨F,?_,?_,?_,?_⟩
  · have hf : Continuous grFirst := by unfold grFirst; fun_prop
    have hl : Continuous grLast := by unfold grLast; fun_prop
    refine (ha.comp (continuous_fst.prodMk (hf.comp continuous_snd))).if_le
      (hb.comp (continuous_fst.prodMk (hl.comp continuous_snd)))
      (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    intro z hz
    change (z.2:ℝ) = 1/2 at hz
    have h1 : grFirst z.2 = 0 := by apply Subtype.ext; simp [grFirst,hz]
    have h2 : grLast z.2 = 0 := by apply Subtype.ext; simp [grLast,hz]
    simpa only [Function.comp_apply,h1,h2] using h z.1
  · intro y
    have h1 : grFirst 0 = 1 := by apply Subtype.ext; simp [grFirst]
    norm_num [F,h1]
  · intro y
    have h1 : grLast 1 = 1 := by apply Subtype.ext; norm_num [grLast]
    norm_num [F,h1]
  · intro y t
    unfold F
    split
    · exact ⟨_,Or.inl rfl⟩
    · exact ⟨_,Or.inr rfl⟩

lemma grHomMove {M : GrSpace} [TopologicalSpace M.X] {f : M.X → M.X}
    (h : grBoundHom M M f id) :
    ∃ F : M.X × unitInterval → M.X, Continuous F ∧ (∀ x, F (x,0) = f x) ∧
      (∀ x, F (x,1) = x) ∧ ∃ C : ℝ, ∀ x t, M.d x (F (x,t)) ≤ C := by
  obtain ⟨F,hF,h0,h1,p,⟨A,B,c,hc,q,hp,hq,hqp,hpq⟩,K,hK,hFK⟩ := h
  refine ⟨F,hF,h0,h1,c+B.u (K+K)+c,fun x t => ?_⟩
  have h2 := hFK x 1
  rw [h1,id_eq] at h2
  have h3 : M.d (p x) (p (F (x,t))) ≤ K+K := by
    apply (M.tri _ x _).trans
    rw [M.comm (p x)]
    exact add_le_add h2 (hFK _ _)
  have h4 := (hq _ _).2.trans (B.incU h3)
  refine (M.tri _ (q (p (F (x,t)))) _).trans (add_le_add ?_ ?_)
  · exact (M.tri _ (q (p x)) _).trans (add_le_add (hqp _) h4)
  · rw [M.comm]
    exact hqp _

lemma grHomContract {M N : GrSpace} [TopologicalSpace M.X] [TopologicalSpace N.X]
    {f : M.X → N.X} {g : N.X → M.X} (hf : grBound M N f) (hg : grBound N M g)
    (hgf : grBoundHom M M (g ∘ f) id) (hu : grUnifContract N) : grUnifContract M := by
  obtain ⟨A,_,_,_,_,ha,_⟩ := grBoundCoarse hf
  obtain ⟨B,_,_,_,_,hb,_⟩ := grBoundCoarse hg
  obtain ⟨F,hF,h0,h1,C,hC⟩ := grHomMove hgf
  intro r hr
  obtain ⟨s,hs,hu'⟩ := hu (A.u r+1) (by linarith [A.posU r hr.le])
  let R := max r (max (r+C) (C+B.u s)) + 1
  refine ⟨R,by unfold R; linarith [le_max_left r (max (r+C) (C+B.u s))],fun x => ?_⟩
  obtain ⟨H,hH,hh0,⟨z,hz⟩,hB⟩ := hu' (f x)
  let Y := {y : M.X // M.d x y < r}
  let p : Y → {y : N.X // N.d (f x) y < A.u r+1} := fun y =>
    ⟨f y.val,lt_of_le_of_lt ((ha _ _).2.trans (A.incU y.property.le)) (by linarith)⟩
  have hp : Continuous p := (hf.1.comp continuous_subtype_val).subtype_mk _
  let U := fun q : Y × unitInterval => F (q.1.val,q.2)
  let V := fun q : Y × unitInterval => g (H (p q.1,q.2))
  have hU : Continuous U := hF.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hV : Continuous V := hg.1.comp (hH.comp ((hp.comp continuous_fst).prodMk continuous_snd))
  have huv : ∀ y, U (y,0) = V (y,0) := by
    intro y
    simp only [U,V,h0,hh0,Function.comp_apply,p]
  obtain ⟨W,hW,hw0,hw1,hw⟩ := grGlue U V hU hV huv
  refine ⟨W,hW,fun y => (hw0 y).trans (h1 _),⟨g z,fun y => (hw1 y).trans (congrArg g (hz _))⟩,
    fun y t => ?_⟩
  have hR : max (r+C) (C+B.u s) < R :=
    lt_of_le_of_lt (le_max_right ..) (lt_add_one _)
  obtain ⟨u,he|he⟩ := hw y t
  · rw [he]
    exact lt_of_le_of_lt ((M.tri _ y.val _).trans (add_le_add y.property.le (hC _ _)))
      (lt_of_le_of_lt (le_max_left ..) hR)
  · rw [he]
    have hcx := hC x 0
    rw [h0,Function.comp_apply] at hcx
    exact lt_of_le_of_lt ((M.tri _ (g (f x)) _).trans
      (add_le_add hcx ((hb _ _).2.trans (B.incU (hB (p y) u).le))))
      (lt_of_le_of_lt (le_max_right ..) hR)

theorem prove_claim_91 : claim_91 := by
  intro M N _ _ _ _ f g hf hg hgf hfg
  exact ⟨grHomContract hg hf hfg,grHomContract hf hg hgf⟩

abbrev GrClass := (G : Type) → [Group G] → Prop

structure GrBasic (P : GrClass) : Prop where
  fin : ∀ G [Group G] [Finite G], P G
  ab : ∀ G [Group G] [Countable G], (∀ a b : G, a*b=b*a) → P G
  ext : ∀ G H [Group G] [Group H] [Countable G] [Countable H],
    ∀ p : G →* H, Function.Surjective p → P p.ker → P H → P G
  union : ∀ G [Group G] [Countable G], ∀ F : ℕ → Subgroup G,
    Monotone F → (∀ x, ∃ i, x ∈ F i) → (∀ i, P (F i)) → P G

def grSubClosed (P : GrClass) : Prop :=
  ∀ G H [Group G] [Group H] [Countable G] [Countable H], ∀ i : H →* G,
    Function.Injective i → P G → P H

def grQuotClosed (P : GrClass) : Prop :=
  ∀ G H [Group G] [Group H] [Countable G] [Countable H], ∀ p : G →* H,
    Function.Surjective p → P G → P H

def grEA (G : Type) [Group G] : Prop :=
  ∀ P : GrClass, GrBasic P → grSubClosed P → grQuotClosed P → P G

def grBuilt (G : Type) [Group G] : Prop :=
  ∀ P : GrClass, GrBasic P → P G

def claim_46 : Prop :=
  ∀ G [Group G] [Countable G], grEA G ↔ grBuilt G

def grSections (P : GrClass) (G : Type) [Group G] : Prop :=
  ∀ (H Z : Type) [Group H] [Group Z] [Countable H] [Countable Z],
    ∀ i : H →* G, Function.Injective i → ∀ p : H →* Z, Function.Surjective p → P Z

lemma grSectionsSub {P : GrClass} {G H Z : Type} [Group G] [Group H] [Group Z]
    [Countable H] [Countable Z] (i : H →* G) (hi : Function.Injective i)
    (p : H →* Z) (L : Subgroup G) (hL : grSections P L) :
    P ((L.comap i).map p) := by
  let D := L.comap i
  let f : D →* L := (i.comp D.subtype).codRestrict L (fun x => x.property)
  let g : D →* D.map p := (p.comp D.subtype).codRestrict _ (fun x => ⟨x.val,x.property,rfl⟩)
  apply hL D _ f _ g
  · rintro ⟨z,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  · intro a b h
    exact Subtype.ext (hi (congrArg Subtype.val h))

lemma grSectionsExt {P : GrClass} (hP : GrBasic P) {G B : Type} [Group G] [Group B]
    [Countable G] [Countable B] (v : G →* B) (hk : grSections P v.ker)
    (hb : grSections P B) : grSections P G := by
  intro H Z _ _ _ _ i hi p hp
  let t := v.comp i
  let N := t.ker.map p
  have hN : P N := grSectionsSub i hi p v.ker hk
  letI : N.Normal := Subgroup.Normal.map (inferInstanceAs t.ker.Normal) p hp
  let q := QuotientGroup.mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  haveI : Countable (Z ⧸ N) := hq.countable
  have hu : t.rangeRestrict.ker ≤ (q.comp p).ker := by
    intro x hx
    have ht : t x = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    exact (QuotientGroup.eq_one_iff (p x)).mpr ⟨x,ht,rfl⟩
  let e := t.rangeRestrict.liftOfSurjective t.rangeRestrict_surjective ⟨q.comp p,hu⟩
  have he : Function.Surjective e := by
    intro y
    obtain ⟨x,hx⟩ := (hq.comp hp) y
    exact ⟨t.rangeRestrict x,(MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _).trans hx⟩
  have hQ : P (Z ⧸ N) := hb t.range _ t.range.subtype (fun _ _ => Subtype.ext) e he
  apply hP.ext Z _ q hq _ hQ
  have hker : q.ker = N := QuotientGroup.ker_mk' N
  exact (congrArg (fun D : Subgroup Z => P D) hker).mpr hN

lemma grSectionsBasic {P : GrClass} (hP : GrBasic P) : GrBasic (grSections P) := by
  constructor
  · intro G _ _ H Z _ _ _ _ i hi p hp
    letI : Finite H := Finite.of_injective i hi
    letI : Finite Z := Finite.of_surjective p hp
    exact hP.fin Z
  · intro G _ _ h H Z _ _ _ _ i hi p hp
    apply hP.ab
    intro x y
    obtain ⟨a,rfl⟩ := hp x
    obtain ⟨b,rfl⟩ := hp y
    rw [← map_mul,← map_mul]
    exact congrArg p (hi (by simp only [map_mul]; exact h _ _))
  · intro G B _ _ _ _ v _ hk hb
    exact grSectionsExt hP v hk hb
  · intro G _ _ F hF hu h H Z _ _ _ _ i hi p hp
    apply hP.union Z (fun n => ((F n).comap i).map p)
    · exact fun _ _ hk => Subgroup.map_mono (Subgroup.comap_mono (hF hk))
    · intro z
      obtain ⟨x,rfl⟩ := hp z
      obtain ⟨n,hn⟩ := hu (i x)
      exact ⟨n,x,hn,rfl⟩
    · intro n
      exact grSectionsSub i hi p _ (h n)

lemma grBuiltBasic : GrBasic grBuilt := by
  constructor
  · exact fun G _ _ P h => h.fin G
  · exact fun G _ _ ha P h => h.ab G ha
  · exact fun G H _ _ _ _ p hp hk ht P h => h.ext G H p hp (hk P h) (ht P h)
  · exact fun G _ _ F hF hu ht P h => h.union G F hF hu (fun n => ht n P h)

theorem prove_claim_46 : claim_46 := by
  intro G _ _
  constructor
  · intro h
    refine h grBuilt grBuiltBasic ?_ ?_
    · intro A B _ _ _ _ i hi ha P hP
      exact ha _ (grSectionsBasic hP) B B i hi (MonoidHom.id _) Function.surjective_id
    · intro A B _ _ _ _ p hp ha P hP
      exact ha _ (grSectionsBasic hP) A B (MonoidHom.id _) Function.injective_id p hp
  · intro h P hP _ _
    exact h P hP

def grPL {G : Type} [Group G] (l : G → ℝ) : Prop :=
  (∀ g, 0 ≤ l g) ∧ l 1 = 0 ∧ (∀ g, l g⁻¹ = l g) ∧ ∀ x y, l (x*y) ≤ l x + l y

def grLength {G : Type} [Group G] (l : G → ℝ) : Prop :=
  grPL l ∧ (∀ g, l g = 0 → g = 1) ∧ ∀ r : ℝ, {g | l g ≤ r}.Finite

def grDistOfL {G : Type} [Group G] (l : G → ℝ) (h : grPL l) : GrSpace :=
  ⟨G,fun x y => l (x⁻¹*y),fun _ _ => h.1 _, by intro x; simp [h.2.1],
    by intro x y; simpa only [mul_inv_rev,inv_inv] using (h.2.2.1 (x⁻¹*y)).symm,
    by intro x y z; simpa [mul_assoc] using h.2.2.2 (x⁻¹*y) (y⁻¹*z)⟩

def claim_73 : Prop :=
  ∀ (G : Type) [Group G] [Countable G], (∃ l : G → ℝ, grLength l) ∧
    ∀ l k : G → ℝ, ∀ hl : grLength l, ∀ hk : grLength k,
      grCoarse (grDistOfL l hl.1) (grDistOfL k hk.1) (fun x => x)

def grBalls {G : Type} [Group G] (f : ℕ → G) : ℕ → Set G
  | 0 => {1}
  | n+1 =>
    let B := grBalls f n
    {f n,(f n)⁻¹} ∪ ((fun z : G × G => z.1*z.2) '' (B ×ˢ B))

lemma grOneBall {G : Type} [Group G] (f : ℕ → G) (n : ℕ) : 1 ∈ grBalls f n := by
  induction n with
  | zero => rfl
  | succ n ih => exact Or.inr ⟨(1,1),⟨ih,ih⟩,one_mul _⟩

lemma grBallsMono {G : Type} [Group G] (f : ℕ → G) : Monotone (grBalls f) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  exact Or.inr ⟨(x,1),⟨hx,grOneBall f n⟩,mul_one _⟩

lemma grBallsFin {G : Type} [Group G] (f : ℕ → G) (n : ℕ) : (grBalls f n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton _
  | succ n ih => exact (Set.finite_singleton _ |>.insert _).union ((ih.prod ih).image _)

lemma grBallsInv {G : Type} [Group G] (f : ℕ → G) (n : ℕ) (x : G)
    (hx : x ∈ grBalls f n) : x⁻¹ ∈ grBalls f n := by
  induction n generalizing x with
  | zero =>
    have : x = 1 := hx
    simpa [this] using grOneBall f 0
  | succ n ih =>
    rcases hx with (rfl | e) | ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    · exact Or.inl (Or.inr rfl)
    · change x = (f n)⁻¹ at e
      rw [e,inv_inv]
      exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨(b⁻¹,a⁻¹),⟨ih b hb,ih a ha⟩,(mul_inv_rev a b).symm⟩

lemma grBallsMul {G : Type} [Group G] (f : ℕ → G) {n m : ℕ} {x y : G}
    (hx : x ∈ grBalls f n) (hy : y ∈ grBalls f m) : x*y ∈ grBalls f (n+m) := by
  by_cases hn : n = 0
  · subst n
    have he : x = 1 := hx
    simpa [he] using hy
  by_cases hm : m = 0
  · subst m
    have he : y = 1 := hy
    simpa [he] using hx
  have hu : x*y ∈ grBalls f (max n m+1) := Or.inr ⟨(x,y),
    ⟨grBallsMono f (le_max_left ..) hx,grBallsMono f (le_max_right ..) hy⟩,rfl⟩
  exact grBallsMono f (by omega : max n m+1 ≤ n+m) hu

lemma grGetLength (G : Type) [Group G] [Countable G] : ∃ l : G → ℝ, grLength l := by
  classical
  obtain ⟨f,hf⟩ := exists_surjective_nat G
  have h : ∀ x : G, ∃ n, x ∈ grBalls f n := by
    intro x
    obtain ⟨i,rfl⟩ := hf x
    exact ⟨i+1,Or.inl (Or.inl rfl)⟩
  let l := fun x => Nat.find (h x)
  have hl : ∀ x, x ∈ grBalls f (l x) := fun x => Nat.find_spec (h x)
  have hmin : ∀ x n, x ∈ grBalls f n → l x ≤ n := fun x _ => Nat.find_min' (h x)
  refine ⟨fun x => l x,⟨fun _ => Nat.cast_nonneg _,?_,?_,?_⟩,?_,?_⟩
  · change (l 1:ℝ) = 0
    exact_mod_cast Nat.eq_zero_of_le_zero (hmin 1 0 (grOneBall _ _))
  · intro x
    apply congrArg (Nat.cast : ℕ → ℝ)
    exact le_antisymm (hmin _ _ (grBallsInv f _ _ (hl _)))
      (hmin _ _ (by simpa only [inv_inv] using grBallsInv f _ _ (hl x⁻¹)))
  · intro x y
    change (l (x*y):ℝ) ≤ l x + l y
    exact_mod_cast hmin _ _ (grBallsMul f (hl x) (hl y))
  · intro x hx
    change (l x:ℝ) = 0 at hx
    have e : l x = 0 := by exact_mod_cast hx
    have hy := hl x
    rw [e] at hy
    exact hy
  · intro r
    obtain ⟨n,hn⟩ := exists_nat_gt r
    apply (grBallsFin f n).subset
    intro x hx
    have he : (l x:ℝ) ≤ n := le_trans hx hn.le
    exact grBallsMono f (by exact_mod_cast he : l x ≤ n) (hl x)

lemma grControls {G : Type} [Group G] (l k : G → ℝ) (hl : grLength l) (hk : grLength k) :
    ∃ A : GrCtrl, grEmb (grDistOfL l hl.1) (grDistOfL k hk.1) A (fun x => x) := by
  let U : ℝ → Set ℝ := fun r => insert 0 (k '' {x | l x ≤ r})
  let D : ℝ → Set ℝ := fun r => insert (max 0 r) (k '' {x | r ≤ l x})
  have hu : ∀ r, BddAbove (U r) := fun r => (((hl.2.2 r).image k).insert 0).bddAbove
  have hd : ∀ r, ∀ a ∈ D r, 0 ≤ a := by
    rintro r a (rfl|⟨g,_,rfl⟩)
    · exact le_max_left ..
    · exact hk.1.1 _
  have hb : ∀ r, BddBelow (D r) := fun r => ⟨0,fun a ha => hd r a ha⟩
  have hne : ∀ r, (D r).Nonempty := fun r => ⟨_,Set.mem_insert ..⟩
  refine ⟨⟨fun r => sInf (D r),fun r => sSup (U r),fun r _ => le_csInf (hne r) (hd r),
    fun r _ => le_csSup (hu r) (Set.mem_insert ..),?_,?_,?_⟩,?_⟩
  · intro r s h
    apply le_csInf (hne s)
    rintro a (rfl|⟨x,hx,rfl⟩)
    · exact (csInf_le (hb r) (Set.mem_insert ..)).trans (max_le_max le_rfl h)
    · exact csInf_le (hb r) (Or.inr ⟨x,h.trans hx,rfl⟩)
  · intro r s h
    apply csSup_le (show (U r).Nonempty from ⟨_,Set.mem_insert ..⟩)
    rintro a (rfl|⟨x,hx,rfl⟩)
    · exact le_csSup (hu s) (Set.mem_insert ..)
    · exact le_csSup (hu s) (Or.inr ⟨x,le_trans hx h,rfl⟩)
  · intro r
    obtain ⟨b,hb'⟩ := ((hk.2.2 r).image l).bddAbove
    let t := max 0 (max r (b+1))
    refine ⟨t,le_max_left ..,le_csInf (hne t) ?_⟩
    rintro a (rfl|⟨x,hx,rfl⟩)
    · exact ((le_max_left r (b+1)).trans (le_max_right (0:ℝ) _)).trans (le_max_right ..)
    by_contra! hv
    have hp := hb' (Set.mem_image_of_mem l (show x ∈ {x | k x ≤ r} from hv.le))
    have ht : b+1 ≤ l x := (le_max_right r (b+1)).trans ((le_max_right ..).trans hx)
    linarith
  · intro x y
    let a : G := x
    let b : G := y
    let z := a⁻¹*b
    change sInf (D (l z)) ≤ k z ∧ k z ≤ sSup (U (l z))
    exact ⟨csInf_le (hb (l z)) (Or.inr ⟨z,le_refl (l z),rfl⟩),
      le_csSup (hu (l z)) (Or.inr ⟨z,le_refl (l z),rfl⟩)⟩

theorem prove_claim_73 : claim_73 := by
  intro G _ _
  refine ⟨grGetLength G,fun l k hl hk => ?_⟩
  obtain ⟨A,ha⟩ := grControls l k hl hk
  obtain ⟨B,hb⟩ := grControls k l hk hl
  exact ⟨A,B,1,one_pos,(fun x => x),ha,hb,
    fun x => ((grDistOfL l hl.1).self x).le.trans zero_le_one,
    fun x => ((grDistOfL k hk.1).self x).le.trans zero_le_one⟩

def grIsoSet {X : Type} (d : X → X → ℝ) (A B : Set X) : Prop :=
  ∃ e : A ≃ B, ∀ x y : A, d x y = d (e x) (e y)

def grStep {X : Type} (d : X → X → ℝ) (r : ℝ) (F H : Set (Set X)) : Prop :=
  ∀ W ∈ F, ∃ C : Bool → Set (Set X),
    (∀ x, x ∈ W ↔ ∃ i, ∃ A ∈ C i, x ∈ A) ∧
    (∀ i, ∀ A ∈ C i, ∃ B ∈ H, grIsoSet d A B) ∧
    (∀ i, ∀ A ∈ C i, ∀ B ∈ C i, A ≠ B → ∀ x ∈ A, ∀ y ∈ B, r ≤ d x y)

inductive GrLevel {X : Type} (d : X → X → ℝ) : Ordinal.{0} → Set (Set X) → Prop
  | bounded {F : Set (Set X)} : F.Countable → (∃ b : ℝ, ∀ W ∈ F, ∀ x ∈ W, ∀ y ∈ W, d x y ≤ b) →
      GrLevel d 0 F
  | decompose {F : Set (Set X)} {a : Ordinal.{0}} : F.Countable → 0 < a →
      ∀ (β : ℝ → Ordinal.{0}) (H : ℝ → Set (Set X)),
      (∀ r : ℝ, 0 < r → β r < a ∧ grStep d r F (H r)) →
      (∀ r : ℝ, 0 < r → GrLevel d (β r) (H r)) →
      GrLevel d a F

def grClassAt {X : Type} (d : X → X → ℝ) (A : Set X) (a : Ordinal.{0}) : Prop :=
  GrLevel d a {A}

def grFDCat {X : Type} (d : X → X → ℝ) (A : Set X) : Prop := ∃ a, grClassAt d A a
def grFinAt {X : Type} (d : X → X → ℝ) (A : Set X) : Prop := ∃ n : ℕ, grClassAt d A n
def grOmegaFinAt {X : Type} (d : X → X → ℝ) (A : Set X) : Prop :=
  ∃ n : ℕ, grClassAt d A (Ordinal.omega0 + n)

def grLD {G : Type} [Group G] (l : G → ℝ) (x y : G) : ℝ := l (x⁻¹*y)

def grGFDC (G : Type) [Group G] : Prop :=
  ∃ l : G → ℝ, grLength l ∧ grFDCat (grLD l) Set.univ

def grGOmega (G : Type) [Group G] : Prop :=
  ∃ l : G → ℝ, grLength l ∧ grOmegaFinAt (grLD l) Set.univ

def grGFad (G : Type) [Group G] : Prop :=
  ∃ l : G → ℝ, grLength l ∧ grFAD (grLD l)

abbrev grGLR (n : ℕ) (R : Type) [CommRing R] := (Matrix (Fin n) (Fin n) R)ˣ

def claim_30 : Prop :=
  (∀ (G K : Type) [Group G] [Countable G] [Field K] (n : ℕ), 0 < n →
    ∀ f : G →* grGLR n K, Function.Injective f → grGFDC G) ∧
  (∀ (K : Type) [Field K] (n : ℕ), 0 < n → ∀ H : Subgroup (grGLR n K),
    (∃ s : Finset (grGLR n K), Subgroup.closure (s : Set (grGLR n K)) = H) →
     (ringChar K = 0 → grGOmega H) ∧ (ringChar K ≠ 0 → grGFad H))

def claim_36 : Prop :=
  ∀ n d : ℕ, 0 < n → 0 < d →
    (∀ K : Type, ∀ [Field K] [Finite K], grGFad (grGLR d (MvPolynomial (Fin n) K))) ∧
    grGFDC (grGLR d (MvPolynomial (Fin n) ℤ))

def claim_44 : Prop :=
  ∀ G [Group G] [Countable G], ∀ l : G → ℝ, grPL l → grFinAt (grLD l) Set.univ →
   (∀ r : ℝ, 0 < r → ∃ k : G → ℝ, grPL k ∧ grFinAt (grLD k) Set.univ ∧
      (∀ s : ℝ, {x | l x ≤ r ∧ k x ≤ s}.Finite)) → grGFDC G ∧ grGOmega G

def claim_45 : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra.FiniteType ℤ A], ringChar A = 0 →
    ∀ n : ℕ, ∃ (X : GrSpace) (_hne : Nonempty X.X) (a : grGLR n A → X.X → X.X),
      grFinAt X.d Set.univ ∧
      (∀ x, a 1 x = x) ∧ (∀ g h x, a (g*h) x = a g (a h x)) ∧
      (∀ g x y, X.d (a g x) (a g y) = X.d x y) ∧
      ∀ x, ∀ r : ℝ, 0 ≤ r → ∃ l : grGLR n A → ℝ, grLength l ∧
        grFinAt (grLD l) {g | if r = 0 then a g x = x else X.d x (a g x) < r}

def claim_47 : Prop := ∀ G [Group G] [Countable G], grEA G → grGFDC G

def claim_49 : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ),
    ∀ H : Subgroup (grGLR n R), Countable H → grGFDC H

def claim_41 : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ), 0 < n →
   ((∀ v : K → ℝ, grDiscrete v → let l := grLL (n:=n) (grEntry v)
     grPL l ∧ grFinAt (grLD l) Set.univ) ∧
    (∀ e : K →+* ℂ, let l := grLL (n:=n) (grOp e)
     grPL l ∧ grFinAt (grLD l) Set.univ))

def grAsdimZero {X : Type} (d : X → X → ℝ) (U : Set X) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ b : ℝ, ∃ C : Set (Set X), ⋃₀ C = U ∧
    (∀ A ∈ C, ∀ x ∈ A, ∀ y ∈ A, d x y ≤ b) ∧
    (∀ A ∈ C, ∀ B ∈ C, A ≠ B → ∀ x ∈ A, ∀ y ∈ B, r ≤ d x y)

def grT {K : Type} [Field K] {n : ℕ} (p : K) (g : grGL n K) : Prop :=
  ∃ a u, grD p a ∧ grU u ∧ a*u = g

def claim_42 : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ), 0 < n → ∀ v : K → ℝ, grDiscrete v →
    ∀ p : K, grUnif v p →
     let d := grLD (grLL (n:=n) (grEntry v))
     grAsdimZero d {g | grU g} ∧ grClassAt d {g | grU g} 1

def claim_43 : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ), 0 < n → ∀ v : K → ℝ, grDiscrete v →
    ∀ p : K, grUnif v p →
     grClassAt (grLD (grLL (n:=n) (grEntry v))) {g | grT p g} (n+1 : Ordinal.{0})

def claim_87 : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ), 0 < n → ∀ v : K → ℝ, grDiscrete v →
    ∀ p : K, grUnif v p →
     let d := grLD (grLL (n:=n) (grEntry v))
     let T := {g | grT p g}
     ({g | grD p g} ⊆ T) ∧
     (∀ a : Ordinal.{0}, grClassAt d T a → (n : Ordinal.{0}) ≤ a) ∧ grClassAt d T n

open scoped Manifold ContDiff in
def claim_48 : Prop :=
  ∀ (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [Finite (ConnectedComponents G)],
    ∀ H : Subgroup G, Countable H → grGFDC H

abbrev grMv (n : ℕ) (K : Type) [CommRing K] := MvPolynomial (Fin n) K
abbrev grFt (n : ℕ) (K : Type) [Field K] := FractionRing (grMv n K)

noncomputable def grFrac {n : ℕ} {K : Type} [Field K] :=
  algebraMap (grMv n K) (grFt n K)

def grDegreeFamily {K : Type} [Field K] {n : ℕ} (v : Fin n → grFt n K → ℝ) : Prop :=
  ∀ i, grDiscrete (v i) ∧ ∀ p q : grMv n K, p ≠ 0 → q ≠ 0 →
    v i (grFrac p / grFrac q) =
      Real.exp ((MvPolynomial.degreeOf i p : ℝ) - (MvPolynomial.degreeOf i q : ℝ))

def grGivenSDE {K : Type} [Field K] {n : ℕ} (v : Fin n → grFt n K → ℝ)
    (A : Set (grFt n K)) : Prop :=
  ∃ M : Set (grFt n K → ℝ), M.Countable ∧ (∀ w ∈ M, grArch w) ∧
    ∀ k : ℝ, ∃ F : Finset (grFt n K → ℝ), (↑F : Set (grFt n K → ℝ)) ⊆ M ∧
      ∀ s : ℝ, 0 < s → {x | x ∈ A ∧ (∀ i, v i x ≤ Real.exp k) ∧
          (∀ w ∈ F, w x ≤ s)}.Finite

def claim_34 : Prop :=
  ∀ (K : Type) [Field K] [Finite K],
    (∃ v : Fin 1 → grFt 1 K → ℝ, grDegreeFamily v ∧
      ∀ k : ℕ, (∀ p : grMv 1 K, v 0 (grFrac p) ≤ Real.exp k ↔ MvPolynomial.degreeOf 0 p ≤ k) ∧
        {p : grMv 1 K | MvPolynomial.degreeOf 0 p ≤ k}.Finite) ∧
    (∀ n : ℕ, 0 < n → ∃ v : Fin n → grFt n K → ℝ, grDegreeFamily v ∧
      grGivenSDE v (Set.range grFrac) ∧
      (∀ k : ℕ, {p : grMv n K | ∀ i : Fin n, v i (grFrac p) ≤ Real.exp k}.Finite))

noncomputable def grZm {n : ℕ} (P : grMv n ℤ) : grFt n ℚ :=
  grFrac (MvPolynomial.map (algebraMap ℤ ℚ) P)

noncomputable def grPEval (x : ℂ) (P : grMv 1 ℤ) : ℂ :=
  MvPolynomial.eval₂ (algebraMap ℤ ℂ) (fun _ => x) P

def grInterp (k : ℕ) (t : Fin (k+1) → ℂ) : Prop :=
  (∀ y : Fin (k+1) → ℂ, ∃! P : grMv 1 ℂ, MvPolynomial.degreeOf 0 P ≤ k ∧
      (∀ i, MvPolynomial.eval (fun _ => t i) P = y i)) ∧
  (∃ ε : ℝ, 0 < ε ∧ ∀ P Q : grMv 1 ℤ, MvPolynomial.degreeOf 0 P ≤ k →
    MvPolynomial.degreeOf 0 Q ≤ k → P ≠ Q →
    ∃ a : Fin 1 →₀ ℕ, a 0 ≤ k ∧
      ε ≤ ‖(P.coeff a : ℂ) - (Q.coeff a : ℂ)‖)

def grPointNorm (t : ℂ) (w : grFt 1 ℚ → ℝ) : Prop :=
  ∃ e : grFt 1 ℚ →+* ℂ, (∀ x, w x = ‖e x‖) ∧
    (∀ P : grMv 1 ℚ, e (grFrac P) = MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun _ => t) P)

def claim_35 : Prop :=
  (∃ v : Fin 1 → grFt 1 ℚ → ℝ, grDegreeFamily v ∧
   (∀ k : ℕ, (∀ p : grMv 1 ℤ, v 0 (grZm p) ≤ Real.exp k ↔ MvPolynomial.degreeOf 0 p ≤ k) ∧
     {p : grMv 1 ℤ | MvPolynomial.degreeOf 0 p ≤ k}.Infinite) ∧
   (∀ t : ℂ, Transcendental ℚ t → ∃ w, grPointNorm t w) ∧
   (∀ t : ℕ → ℂ, Function.Injective t → (∀ i, Transcendental ℚ (t i)) →
     ∃ w : ℕ → grFt 1 ℚ → ℝ, (∀ i, grPointNorm (t i) (w i)) ∧
     (∀ k : ℕ, grInterp k (fun i => t i.val) ∧
       ∀ s : ℝ, 0 < s →
         {p : grMv 1 ℤ | MvPolynomial.degreeOf 0 p ≤ k ∧
           ∀ i : Fin (k+1), ‖grPEval (t i.val) p‖ ≤ s}.Finite) ∧
     (∀ k : ℝ, ∃ m : ℕ, ∀ s : ℝ, 0 < s →
       {x | x ∈ Set.range (grZm (n:=1)) ∧ v 0 x ≤ Real.exp k ∧
        ∀ i : Fin (m+1), w i.val x ≤ s}.Finite))) ∧
  (∀ n : ℕ, 0 < n → ∃ v : Fin n → grFt n ℚ → ℝ, grDegreeFamily v ∧
    grGivenSDE v (Set.range grZm))

def grAct {G : Type} [Group G] (X : GrSpace) (a : G → X.X → X.X) : Prop :=
  (∀ x y, X.d x y = 0 → x = y) ∧ (∀ x, a 1 x = x) ∧
   (∀ g h x, a (g*h) x = a g (a h x)) ∧ (∀ g x y, X.d (a g x) (a g y) = X.d x y)

def claim_19 : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (l : G → ℝ), grLength l →
    ∀ (X : GrSpace) (a : G → X.X → X.X), grAct X a →
    ∀ x : X.X, ∃ ρ : ℝ → ℝ, Monotone ρ ∧ (∀ r : ℝ, 0 ≤ r → 0 ≤ ρ r) ∧
      ∀ g h, X.d (a g x) (a h x) ≤ ρ (grLD l g h)

theorem prove_claim_19 : claim_19 := by
  intro G _ _ l hl X a ha x
  let b := fun g : G => X.d x (a g x)
  let F := fun r : ℝ => insert 0 (b '' {g | l g ≤ r})
  have hf : ∀ r, BddAbove (F r) := fun r => (((hl.2.2 r).image b).insert 0).bddAbove
  refine ⟨fun r => sSup (F r),?_,fun r _ => le_csSup (hf r) (Set.mem_insert ..),?_⟩
  · intro r s h
    apply csSup_le (show (F r).Nonempty from ⟨_,Set.mem_insert ..⟩)
    rintro y (rfl|⟨g,hg,rfl⟩)
    · exact le_csSup (hf s) (Set.mem_insert ..)
    · exact le_csSup (hf s) (Or.inr ⟨g,le_trans hg h,rfl⟩)
  · intro g h
    have he : X.d (a g x) (a h x) = b (g⁻¹*h) := by
      unfold b
      rw [← ha.2.2.2 g x,← ha.2.2.1,mul_inv_cancel_left]
    rw [he]
    exact le_csSup (hf _) (Or.inr ⟨g⁻¹*h,le_refl (l _),rfl⟩)

def claim_18 : Prop :=
  ∀ (G : Type) [Group G] [Countable G],
   ((∀ F : ℕ → Subgroup G, Monotone F → (∀ x, ∃ n, x ∈ F n) →
     (∀ n, grGFDC (F n)) → grGFDC G)) ∧
   (grGFDC G ↔ ∀ H : Subgroup G, (∃ s : Finset G, Subgroup.closure (s : Set G) = H) → grGFDC H)

def claim_20 : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (X : GrSpace) (a : G → X.X → X.X),
    grAct X a → grFDCat X.d Set.univ →
      (∃ x : X.X, ∃ l : G → ℝ, grLength l ∧ ∀ R : ℝ, 0 < R →
        grFDCat (grLD l) {g | X.d x (a g x) < R}) → grGFDC G

def claim_21 : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (X : GrSpace) (a : G → X.X → X.X),
    grAct X a → grFDCat X.d Set.univ → (∀ x r, {y | X.d x y ≤ r}.Finite) →
      (∃ x : X.X, ∃ H : Subgroup G, (∀ g, g ∈ H ↔ a g x = x) ∧ grGFDC H) → grGFDC G

def claim_22 : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Countable G] [Countable H],
    ∀ p : G →* H, Function.Surjective p → grGFDC p.ker → grGFDC H → grGFDC G

noncomputable def grProd (X : GrSpace) (o x y : X.X) : ℝ := (X.d x o + X.d y o - X.d x y) / 2

def grHyper (X : GrSpace) (o : X.X) : Prop :=
  ∀ x y z, min (grProd X o x y) (grProd X o y z) ≤ grProd X o x z

def grBand (X : GrSpace) (o : X.X) (r : ℝ) (k : ℕ) : Set X.X :=
  {x | k*r ≤ X.d x o ∧ X.d x o < (k+1)*r}

def grCluster (X : GrSpace) (o : X.X) (r : ℝ) (k : ℕ) (x : X.X) : Set X.X :=
  {y | y ∈ grBand X o r k ∧ k*r-r ≤ grProd X o x y}

def grLayers (X : GrSpace) (o : X.X) (r : ℝ) (i : Fin 2) : Set (Set X.X) :=
  {C | ∃ k : ℕ, k%2 = i.val ∧ ∃ x ∈ grBand X o r k, C = grCluster X o r k x}

def grOne (X : GrSpace) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ B : ℝ, ∃ U : Fin 2 → Set (Set X.X),
    (∀ x, ∃ i, ∃ C ∈ U i, x ∈ C) ∧ (∀ i, ∀ C ∈ U i, ∀ x ∈ C, ∀ y ∈ C, X.d x y ≤ B) ∧
    (∀ i, ∀ C ∈ U i, ∀ D ∈ U i, C ≠ D → ∀ x ∈ C, ∀ y ∈ D, r ≤ X.d x y)

lemma grClusterEq {X : GrSpace} {o : X.X} {r : ℝ} {k : ℕ} {x y : X.X} (h : grHyper X o)
    (hxy : k*r-r ≤ grProd X o x y) : grCluster X o r k x = grCluster X o r k y := by
  have hyx : k*r-r ≤ grProd X o y x := by
    unfold grProd at *
    rwa [X.comm y x,add_comm]
  ext z
  exact ⟨fun hz => ⟨hz.1,(le_min hyx hz.2).trans (h y x z)⟩,
    fun hz => ⟨hz.1,(le_min hxy hz.2).trans (h x y z)⟩⟩

lemma grHyperLayers {X : GrSpace} {o : X.X} (h : grHyper X o) (r : ℝ) (hr : 0 < r) :
  let U := grLayers X o r
  (∀ x, ∃ i, ∃ C ∈ U i, x ∈ C) ∧ (∀ i, ∀ C ∈ U i, ∀ x ∈ C, ∀ y ∈ C, X.d x y ≤ 4*r) ∧
    (∀ i, ∀ C ∈ U i, ∀ D ∈ U i, C ≠ D → ∀ x ∈ C, ∀ y ∈ D, r ≤ X.d x y) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    let k := ⌊X.d x o / r⌋₊
    have hx : x ∈ grBand X o r k := ⟨(le_div_iff₀ hr).mp
      (Nat.floor_le (div_nonneg (X.pos _ _) hr.le)),(div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)⟩
    refine ⟨⟨k%2,by omega⟩,grCluster X o r k x,⟨k,rfl,x,hx,rfl⟩,hx,?_⟩
    unfold grProd
    rw [X.self]
    linarith [hx.1]
  · rintro i _ ⟨k,_,z,_,rfl⟩ x hx y hy
    have hx' : x ∈ grCluster X o r k z := hx
    have hy' : y ∈ grCluster X o r k z := hy
    rw [grClusterEq h hx'.2] at hy'
    have hp := hy'.2
    unfold grProd at hp
    linarith [hx'.1.2,hy'.1.2]
  · rintro i _ ⟨k,hk,a,_,rfl⟩ _ ⟨l,hl,b,_,rfl⟩ hne x hx y hy
    by_contra! hlt
    have ht := X.tri x y o
    have hu := X.tri y x o
    rw [X.comm y x] at hu
    have hkl : k = l := by
      rcases lt_trichotomy k l with hm|hm|hm
      · have hsub : (k:ℝ)+2 ≤ l := by exact_mod_cast (show k+2 ≤ l by omega)
        linarith [mul_le_mul_of_nonneg_right hsub hr.le,hx.1.2,hy.1.1]
      · exact hm
      · have hsub : (l:ℝ)+2 ≤ k := by exact_mod_cast (show l+2 ≤ k by omega)
        linarith [mul_le_mul_of_nonneg_right hsub hr.le,hy.1.2,hx.1.1]
    subst l
    have hxy : k*r-r ≤ grProd X o x y := by
      unfold grProd
      linarith [hx.1.1,hy.1.1]
    exact hne ((grClusterEq h hx.2).trans ((grClusterEq h hxy).trans (grClusterEq h hy.2).symm))

lemma grHyperOne {X : GrSpace} {o : X.X} (h : grHyper X o) : grOne X :=
   fun r hr => ⟨4*r,grLayers X o r,grHyperLayers h r hr⟩
def claim_83 : Prop :=
  ∀ (X : GrSpace) (o : X.X), grHyper X o → grOne X ∧ grFDCat X.d Set.univ

lemma grHyperCount {X : GrSpace} [Countable X.X] {o : X.X} (h : grHyper X o) :
    grFDCat X.d Set.univ := by
  let B := fun (r : ℝ) => grLayers X o r 0 ∪ grLayers X o r 1
  refine ⟨1,GrLevel.decompose (Set.countable_singleton _) one_pos (fun _ => 0) B ?_ ?_⟩
  · intro r hr
    refine ⟨zero_lt_one,?_⟩
    rintro W hw
    rw [Set.mem_singleton_iff] at hw
    subst W
    let U := grLayers X o r
    refine ⟨fun i => U (if i then 0 else 1),?_,?_,?_⟩
    · intro x
      refine ⟨fun _ => ?_,fun _ => Set.mem_univ _⟩
      let k := ⌊X.d x o / r⌋₊
      have hx : x ∈ grBand X o r k := ⟨(le_div_iff₀ hr).mp
        (Nat.floor_le (div_nonneg (X.pos _ _) hr.le)),(div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)⟩
      refine ⟨decide (k%2=0),grCluster X o r k x,⟨k,?_,x,hx,rfl⟩,hx,?_⟩
      · by_cases he : k%2=0 <;> simp [he] <;> omega
      · unfold grProd
        rw [X.self]
        linarith [hx.1]
    · intro i C hc
      refine ⟨C,?_,Equiv.refl _,fun x y => rfl⟩
      cases i with
      | true => exact Or.inl hc
      | false => exact Or.inr hc
    · intro i A ha D hd hne x hx y hy
      exact (grHyperLayers h r hr).2.2 (if i then 0 else 1) A ha D hd hne x hx y hy
  · intro r hr
    apply GrLevel.bounded
    · apply (Set.countable_range (fun p : ℕ × X.X => grCluster X o r p.1 p.2)).mono
      rintro C (⟨k,_,x,_,rfl⟩|⟨k,_,x,_,rfl⟩)
      · exact ⟨(k,x),rfl⟩
      · exact ⟨(k,x),rfl⟩
    · refine ⟨4*r,?_⟩
      intro C hc
      rcases hc with a|b
      · exact (grHyperLayers h r hr).2.1 0 C a
      · exact (grHyperLayers h r hr).2.1 1 C b

def grHypGroup (G : Type) [Group G] : Prop :=
  ∃ l : G → ℝ, ∃ hl : grLength l,
   (∀ x y : G, x ≠ y → ∃ z : G, grLD l x z = 1 ∧ grLD l z y + 1 = grLD l x y) ∧
   (∃ δ : ℝ, 0 ≤ δ ∧ ∀ x y z : G,
    let X := grDistOfL l hl.1
    min (grProd X (1:G) x y) (grProd X (1:G) y z) ≤ grProd X (1:G) x z + δ)

open scoped Manifold ContDiff in
def claim_1 : Prop :=
  (∀ (G K : Type) [Group G] [Countable G] [Field K] (n : ℕ), 0 < n →
    ∀ f : G →* grGLR n K, Function.Injective f → grGFDC G) ∧
  (∀ (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [Finite (ConnectedComponents G)],
    ∀ H : Subgroup G, Countable H → grGFDC H) ∧
  (∀ G [Group G] [Countable G], grHypGroup G → grGFDC G) ∧
  (∀ G [Group G] [Countable G], grEA G → grGFDC G)

def grAmal {A B C G : Type} [Group A] [Group B] [Group C] [Group G]
    (i : C →* A) (j : C →* B) (u : A →* G) (v : B →* G) : Prop :=
  Function.Injective i ∧ Function.Injective j ∧ u.comp i = v.comp j ∧
   (∀ (H : Type) [Group H] (f : A →* H) (g : B →* H), f.comp i = g.comp j →
     ∃! p : G →* H, p.comp u = f ∧ p.comp v = g)

def grHNN {A C G : Type} [Group A] [Group C] [Group G]
    (i j : C →* A) (u : A →* G) (t : G) : Prop :=
  Function.Injective i ∧ Function.Injective j ∧ (∀ x, t⁻¹ * u (i x) * t = u (j x)) ∧
   (∀ (H : Type) [Group H] (f : A →* H) (s : H), (∀ x, s⁻¹ * f (i x) * s = f (j x)) →
      ∃! p : G →* H, p.comp u = f ∧ p t = s)

def claim_2 : Prop :=
  (∀ G [Group G] [Countable G], grGFDC G → ∀ H : Subgroup G, grGFDC H) ∧
  (∀ A B [Group A] [Group B] [Countable A] [Countable B],
    grGFDC A → grGFDC B → grGFDC (A × B)) ∧
  (∀ (G H : Type) [Group G] [Group H] [Countable G] [Countable H],
    ∀ p : G →* H, Function.Surjective p → grGFDC p.ker → grGFDC H → grGFDC G) ∧
  (∀ A B C G [Group A] [Group B] [Group C] [Group G] [Countable A] [Countable B]
    [Countable C] [Countable G], ∀ (i : C →* A) (j : C →* B) (u : A →* G) (v : B →* G),
    grAmal i j u v → grGFDC A → grGFDC B → grGFDC G) ∧
  (∀ A C G [Group A] [Group C] [Group G] [Countable A] [Countable C] [Countable G],
    ∀ (i j : C →* A) (u : A →* G) (t : G), grHNN i j u t → grGFDC A → grGFDC G) ∧
  (∀ G [Group G] [Countable G], ∀ F : ℕ → Subgroup G, Monotone F → (∀ x, ∃ n, x ∈ F n) →
    (∀ n, grGFDC (F n)) → grGFDC G)

def claim_23 : Prop :=
  ∀ (G V : Type) [Group G] [Countable G] (T : SimpleGraph V), T.IsTree →
    ∀ a : G → V → V, (∀ x, a 1 x = x) → (∀ g h x, a (g*h) x = a g (a h x)) →
    (∀ g x y, T.Adj x y ↔ T.Adj (a g x) (a g y)) →
    (∀ g x y, T.Adj x y → a g x = y → a g y ≠ x) →
    (∀ x, ∃ H : Subgroup G, (∀ g, g ∈ H ↔ a g x = x) ∧ grGFDC H) → grGFDC G

def claim_81 : Prop :=
  ∀ (X : Type) [MetricSpace X] [ProperSpace X],
    grFAD (dist : X → X → ℝ) →
    (∃ n : ℕ, ∃ V : Fin n → Type, ∃ T : (i : Fin n) → SimpleGraph (V i),
      (∀ i, (T i).IsTree ∧ ∀ x, ((T i).neighborSet x).Finite) ∧
      ∃ f : X → ((i : Fin n) → V i), ∃ A : GrCtrl, ∀ x y : X,
        let D := ∑ i : Fin n, ((T i).dist (f x i) (f y i) : ℝ)
        A.l (dist x y) ≤ D ∧ D ≤ A.u (dist x y)) ∧
    grFDCat (dist : X → X → ℝ) Set.univ

def grRealizes {X Y : Type} (e : Y → Y → ℝ) (f : X → Y)
    (T : Set (Set Y)) (W : Set X) : Prop :=
  ∃ V ∈ T, ∃ p : W → V, ∀ x y : W, e (f x) (f y) = e (p x) (p y)

def grLocal {X : Type} (d : X → X → ℝ) (r : ℝ) (W : Set X) (P : Set X → Prop)
    (C : Bool → Set (Set X)) : Prop :=
  (∀ x, x ∈ W ↔ ∃ i, ∃ U ∈ C i, x ∈ U) ∧
  (∀ i, ∀ U ∈ C i, U.Nonempty ∧ U ⊆ W ∧ P U) ∧
  (∀ i, ∀ U ∈ C i, ∀ V ∈ C i, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, r ≤ d x y)

lemma grRealizeLocal {X Y : Type} {d : X → X → ℝ} {e : Y → Y → ℝ} {f : X → Y}
    {r s : ℝ} {T H : Set (Set Y)} {W : Set X}
    (h : grRealizes e f T W) (hs : grStep e s T H)
    (hu : ∀ x ∈ W, ∀ y ∈ W, s ≤ e (f x) (f y) → r ≤ d x y) :
    ∃ C, grLocal d r W (grRealizes e f H) C := by
  obtain ⟨V,hV,p,hp⟩ := h
  obtain ⟨D,hd,hh,hsep⟩ := hs V hV
  let A := fun U : Set Y => {x : X | ∃ hx : x ∈ W, (p ⟨x,hx⟩).val ∈ U}
  let C := fun i : Bool => {L : Set X | L.Nonempty ∧ ∃ U ∈ D i, L = A U}
  refine ⟨C,?_,?_,?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨i,U,hu',hh'⟩ := (hd _).mp (p ⟨x,hx⟩).property
      have hA : x ∈ A U := ⟨hx,hh'⟩
      exact ⟨i,_,⟨⟨x,hA⟩,U,hu',rfl⟩,hA⟩
    · rintro ⟨i,L,⟨_,U,_,rfl⟩,hx⟩
      exact hx.choose
  · rintro i _ ⟨hne,U,hU,rfl⟩
    obtain ⟨B,hB,g,hg⟩ := hh i U hU
    have hw : A U ⊆ W := fun x hx => hx.choose
    let j := fun x : A U => (⟨x.val,hw x.property⟩ : W)
    let q := fun x : A U => (⟨(p (j x)).val,x.property.choose_spec⟩ : U)
    exact ⟨hne,hw,B,hB,fun x => g (q x),fun x y => (hp (j x) (j y)).trans (hg (q x) (q y))⟩
  · rintro i _ ⟨_,U,hU,rfl⟩ _ ⟨_,B,hB,rfl⟩ hne x ⟨hx,hpx⟩ y ⟨hy,hpy⟩
    apply hu x hx y hy
    rw [show e (f x) (f y) = _ from hp ⟨x,hx⟩ ⟨y,hy⟩]
    exact hsep i U hU B hB (fun h => hne (congrArg A h)) _ hpx _ hpy

lemma grLocalCount {X : Type} [Countable X] {d : X → X → ℝ} (hd : ∀ x, d x x = 0)
    {r : ℝ} (hr : 0 < r) {W : Set X} {P : Set X → Prop} {C : Bool → Set (Set X)}
    (hc : grLocal d r W P C) (i : Bool) : (C i).Countable := by
  classical
  let p : ↥(C i) → X := fun U => (hc.2.1 i U U.property).1.choose
  have hp : ∀ U, p U ∈ U.val := fun U => (hc.2.1 i U U.property).1.choose_spec
  apply Function.Injective.countable (f:=p)
  intro U V h
  by_contra! ne
  have ht := hc.2.2 i U U.property V V.property (fun he => ne (Subtype.ext he)) _ (hp U) _ (hp V)
  rw [h,hd] at ht
  exact hr.not_ge ht

def grHereditary {X : Type} (P : Set X → Prop) : Prop := ∀ U V : Set X, U ⊆ V → P V → P U

lemma grJoinLocal {X : Type} [Countable X] {d : X → X → ℝ} (hd : ∀ x, d x x = 0)
    {r : ℝ} (hr : 0 < r) {A : Set (Set X)} (ha : A.Countable)
    {P Q : Set X → Prop} (hq : grHereditary Q) (hqa : ∀ W ∈ A, Q W)
    (h : ∀ W ∈ A, ∃ C, grLocal d r W P C) :
    ∃ B : Set (Set X), B.Countable ∧ grStep d r A B ∧ (∀ W ∈ B, Q W) ∧ (∀ W ∈ B, P W) := by
  classical
  choose! C hc using h
  let B := ⋃ W ∈ A, ⋃ i : Bool, C W i
  have ht : ∀ W ∈ B, Q W ∧ P W := by
    intro U hu
    obtain ⟨W,hW,hi⟩ := Set.mem_iUnion₂.mp hu
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hi
    have hU := (hc W hW).2.1 i U hi
    exact ⟨hq U W hU.2.1 (hqa W hW),hU.2.2⟩
  refine ⟨B,ha.biUnion (fun W hW => Set.countable_iUnion (grLocalCount hd hr (hc W hW))),?_,
    fun W hw => (ht W hw).1,fun W hw => (ht W hw).2⟩
  intro W hw
  refine ⟨C W,(hc W hw).1,?_,(hc W hw).2.2⟩
  intro i U hu
  exact ⟨U,Set.mem_iUnion₂.mpr ⟨W,hw,Set.mem_iUnion.mpr ⟨i,hu⟩⟩,Equiv.refl _,fun _ _ => rfl⟩

lemma grDecomp {X : Type} {d : X → X → ℝ} {A : Set (Set X)} (ha : A.Countable)
    {a : Ordinal.{0}} (hp : 0 < a)
    (h : ∀ r : ℝ, 0 < r → ∃ b < a, ∃ B, grStep d r A B ∧ GrLevel d b B) : GrLevel d a A := by
  classical
  choose! β hβ C hc hg using h
  exact GrLevel.decompose ha hp β C (fun r hr => ⟨hβ r hr,hc r hr⟩) hg

lemma grPullLocal {X Y : Type} [Countable X] {d : X → X → ℝ} (hd : ∀ x, d x x = 0)
    {e : Y → Y → ℝ} {f : X → Y}
    {P : Set X → Prop}
    (hu : ∀ r : ℝ, 0 < r → ∃ s : ℝ, 0 < s ∧ ∀ W, P W →
      ∀ x ∈ W, ∀ y ∈ W, s ≤ e (f x) (f y) → r ≤ d x y)
    (hp : grHereditary P) {b : Ordinal.{0}}
    (hbase : ∀ A : Set (Set X), A.Countable → (∀ W ∈ A, P W) →
      (∃ R : ℝ, ∀ W ∈ A, ∀ x ∈ W, ∀ y ∈ W, e (f x) (f y) ≤ R) → GrLevel d b A)
    {a : Ordinal.{0}} {T : Set (Set Y)} (ht : GrLevel e a T) :
    ∀ A : Set (Set X), A.Countable → (∀ W ∈ A, P W) → (∀ W ∈ A, grRealizes e f T W) →
      GrLevel d (b+a) A := by
  induction ht with
  | bounded _ h =>
    intro A ha hP hA
    rw [add_zero]
    apply hbase A ha hP
    obtain ⟨R,hR⟩ := h
    refine ⟨R,?_⟩
    intro W hw x hx y hy
    obtain ⟨V,hV,p,hh⟩ := hA W hw
    exact (hh ⟨x,hx⟩ ⟨y,hy⟩).le.trans (hR V hV _ (p _).property _ (p _).property)
  | @decompose F a _ hap β H hs _ ih =>
    intro A ha hP hA
    apply grDecomp ha (lt_of_le_of_lt (show 0 ≤ b from zero_le) (lt_add_of_pos_right _ hap))
    intro r hr
    obtain ⟨s,hs',hc⟩ := hu r hr
    obtain ⟨B,hB,hstep,hQ,hZ⟩ := grJoinLocal hd hr ha hp hP
      (fun W hw => grRealizeLocal (hA W hw) (hs s hs').2 (hc W (hP W hw)))
    exact ⟨b + β s,add_lt_add_right (hs s hs').1 b,B,hstep,ih s hs' B hB hQ hZ⟩

lemma grPull {X Y : Type} [Countable X] {d : X → X → ℝ} (hd : ∀ x, d x x = 0)
    {e : Y → Y → ℝ} {f : X → Y}
    (hu : ∀ r : ℝ, 0 < r → ∃ s : ℝ, 0 < s ∧ ∀ x y, s ≤ e (f x) (f y) → r ≤ d x y)
    {P : Set X → Prop} (hp : grHereditary P) {b : Ordinal.{0}}
    (hbase : ∀ A : Set (Set X), A.Countable → (∀ W ∈ A, P W) →
      (∃ R : ℝ, ∀ W ∈ A, ∀ x ∈ W, ∀ y ∈ W, e (f x) (f y) ≤ R) → GrLevel d b A)
    {a : Ordinal.{0}} {T : Set (Set Y)} (ht : GrLevel e a T) :
    ∀ A : Set (Set X), A.Countable → (∀ W ∈ A, P W) → (∀ W ∈ A, grRealizes e f T W) →
      GrLevel d (b+a) A := by
  refine grPullLocal hd ?_ hp hbase ht
  intro r hr
  obtain ⟨s,hs,h⟩ := hu r hr
  exact ⟨s,hs,fun _ _ x _ y _ => h x y⟩

lemma grRaise {X : Type} {d : X → X → ℝ} {A : Set (Set X)} (ha : A.Countable)
    {a b : Ordinal.{0}} (hab : a < b) (h : GrLevel d a A) : GrLevel d b A := by
  apply grDecomp ha ((show 0 ≤ a from zero_le).trans_lt hab)
  intro r hr
  refine ⟨a,hab,A,?_,h⟩
  intro W hw
  refine ⟨fun _ => {W},?_,?_,?_⟩
  · exact fun x => ⟨fun hx => ⟨true,W,rfl,hx⟩,by rintro ⟨_,_,hU,hx⟩; rwa [Set.mem_singleton_iff.mp hU] at hx⟩
  · intro i U hU
    rw [Set.mem_singleton_iff.mp hU]
    exact ⟨W,hw,Equiv.refl _,fun _ _ => rfl⟩
  · intro i U hU V hV ne
    exact (ne ((Set.mem_singleton_iff.mp hU).trans (Set.mem_singleton_iff.mp hV).symm)).elim

lemma grLengthSep {G : Type} [Group G] {l : G → ℝ} (hl : grLength l) (k : G → ℝ)
    (r : ℝ) (_hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ ∀ x y, s ≤ grLD k x y → r ≤ grLD l x y := by
  obtain ⟨s,hs⟩ := ((hl.2.2 r).image k).bddAbove
  refine ⟨max 0 s+1,by linarith [le_max_left (0:ℝ) s],?_⟩
  intro x y h
  by_contra! h'
  have hb : grLD k x y ≤ s := hs (Set.mem_image_of_mem k (show x⁻¹*y ∈ {z | l z ≤ r} from h'.le))
  linarith [le_max_right (0:ℝ) s]

lemma grRealizeId {X : Type} (d : X → X → ℝ) (A : Set X) :
    grRealizes d id {Set.univ} A :=
  ⟨Set.univ,rfl,fun x => ⟨x.val,Set.mem_univ _⟩,fun _ _ => rfl⟩

lemma grInterior {G : Type} [Group G] [Countable G] {l : G → ℝ} (hl : grLength l)
    (k : G → ℝ) (r : ℝ) {p : G → ℝ}
    (hp : grFinAt (grLD p) Set.univ)
    (hpr : ∀ s : ℝ, {z | k z ≤ r ∧ p z ≤ s}.Finite)
    {A : Set (Set G)} (ha : A.Countable)
    (hbd : ∀ W ∈ A, ∀ x ∈ W, ∀ y ∈ W, grLD k x y ≤ r) :
    GrLevel (grLD l) Ordinal.omega0 A := by
  obtain ⟨n,hn⟩ := hp
  let P := fun W : Set G => ∀ x ∈ W, ∀ y ∈ W, grLD k x y ≤ r
  have hP : grHereditary P := fun _ _ h h' x hx y hy => h' x (h hx) y (h hy)
  have hd : ∀ x, grLD l x x = 0 := fun x => by simp [grLD,hl.1.2.1]
  apply grRaise ha (Ordinal.natCast_lt_omega0 n)
  rw [← zero_add (n : Ordinal.{0})]
  refine grPull (f:=id) (e:=grLD p) hd (grLengthSep hl p) hP ?_ hn A ha hbd (fun W _ => grRealizeId _ W)
  rintro B hb h ⟨s,hs⟩
  obtain ⟨b,hb'⟩ := ((hpr s).image l).bddAbove
  refine GrLevel.bounded hb ⟨b,?_⟩
  intro W hw x hx y hy
  exact hb' ⟨x⁻¹*y,⟨h _ hw _ hx _ hy,hs _ hw _ hx _ hy⟩,rfl⟩

theorem prove_claim_44 : claim_44 := by
  rintro G _ _ k _ ⟨n,hn⟩ hb
  obtain ⟨l,hl⟩ := grGetLength G
  have hd : ∀ x, grLD l x x = 0 := fun x => by simp [grLD,hl.1.2.1]
  have hh : grClassAt (grLD l) Set.univ (Ordinal.omega0+n) := by
    refine grPull (e:=grLD k) (f:=id) (P:=fun _ => True) hd (grLengthSep hl k)
      (fun _ _ _ _ => trivial) ?_ hn _ (Set.countable_singleton _) (fun _ _ => trivial)
      (fun W _ => grRealizeId _ W)
    rintro A ha _ ⟨b,hb'⟩
    obtain ⟨p,_,hp,hpr⟩ := hb (max 1 b) (one_pos.trans_le (le_max_left ..))
    exact grInterior hl k _ hp hpr ha (fun W hw x hx y hy =>
      (hb' W hw x hx y hy).trans (le_max_right ..))
  exact ⟨⟨l,hl,_,hh⟩,⟨l,hl,n,hh⟩⟩

lemma grSame {X : Type} [Countable X] {d : X → X → ℝ} (hd : ∀ x, d x x = 0)
    {a : Ordinal.{0}} {T A : Set (Set X)} (ht : GrLevel d a T)
    (ha : A.Countable) (h : ∀ W ∈ A, grRealizes d id T W) : GrLevel d a A := by
  rw [← zero_add a]
  refine grPull (f:=id) (P:=fun _ => True) hd
    (fun r hr => ⟨r,hr,fun _ _ h => h⟩) (fun _ _ _ _ => trivial)
    (fun B hb _ hB => GrLevel.bounded hb hB) ht A ha (fun _ _ => trivial) h

lemma grLDinv {G : Type} [Group G] (l : G → ℝ) (g x y : G) :
    grLD l (g*x) (g*y) = grLD l x y := by simp [grLD,mul_assoc]

lemma grOrbitMove {G : Type} [Group G] {X : GrSpace} {a : G → X.X → X.X}
    (ha : grAct X a) (x : X.X) (g h : G) :
    X.d x (a (g⁻¹*h) x) = X.d (a g x) (a h x) := by
  rw [← ha.2.2.2 g x,← ha.2.2.1,mul_inv_cancel_left]

theorem prove_claim_20 : claim_20 := by
  classical
  rintro G _ _ X a ha ⟨α,hα⟩ ⟨x,l,hl,hstab⟩
  let f : G → X.X := fun g => a g x
  let St := fun R : ℝ => {g : G | X.d x (a g x) < R}
  have hs : ∀ R : ℝ, 0 < R → ∃ b, grClassAt (grLD l) (St R) b := hstab
  choose! β hβ using hs
  let B : Ordinal.{0} := (⨆ R, β R) + 1
  have ht : ∀ R, β R < B := fun R =>
    lt_of_le_of_lt (Ordinal.le_iSup β R) (lt_add_of_pos_right _ one_pos)
  have hd : ∀ g, grLD l g g = 0 := by intro g; simp [grLD,hl.1.2.1]
  refine ⟨l,hl,B+α,?_⟩
  refine grPull (e:=X.d) (f:=f) (P:=fun _ => True) hd ?_ (fun _ _ _ _ => trivial)
    ?_ hα _ (Set.countable_singleton _) (fun _ _ => trivial) ?_
  · intro r hr
    obtain ⟨s,hs,h⟩ := grLengthSep hl (fun g => X.d x (a g x)) r hr
    exact ⟨s,hs,fun g k h' => h g k (le_trans h' (grOrbitMove ha x g k).ge)⟩
  · rintro A hA _ ⟨r,h⟩
    let R := max 0 r + 1
    have hR : 0 < R := (le_max_left ..).trans_lt (lt_add_one _)
    have hr : r < R := (le_max_right ..).trans_lt (lt_add_one _)
    apply grRaise hA (ht R)
    apply grSame hd (hβ R hR) hA
    intro W hw
    by_cases hn : W.Nonempty
    · obtain ⟨g,hg⟩ := hn
      let q : W → St R := fun k => ⟨g⁻¹*k.val,by
        change X.d x (a (g⁻¹*k.val) x) < R
        rw [grOrbitMove ha]
        exact lt_of_le_of_lt (h W hw g hg k k.property) hr⟩
      exact ⟨St R,rfl,q,fun i j => (grLDinv l g⁻¹ i.val j.val).symm⟩
    · exact ⟨St R,rfl,fun i => (hn ⟨i,i.property⟩).elim,fun i _ => (hn ⟨i,i.property⟩).elim⟩
  · intro W _
    exact ⟨Set.univ,rfl,fun i => ⟨f i,Set.mem_univ _⟩,fun _ _ => rfl⟩

lemma grLengthChange {G : Type} [Group G] [Countable G] (h : grGFDC G)
    {l : G → ℝ} (hl : grLength l) : grFDCat (grLD l) Set.univ := by
  rcases h with ⟨k,hk,a,ha⟩
  have hd : ∀ g, grLD l g g = 0 := by intro g; simp [grLD,hl.1.2.1]
  refine ⟨0+a,grPull (f:=id) (e:=grLD k) (P:=fun _ => True) hd (grLengthSep hl k)
    (fun _ _ _ _ => trivial) ?_ ha _ (Set.countable_singleton _) (fun _ _ => trivial)
    (fun W _ => grRealizeId _ W)⟩
  rintro A hA _ ⟨R,hR⟩
  obtain ⟨b,hb⟩ := ((hk.2.2 R).image l).bddAbove
  exact GrLevel.bounded hA ⟨b,fun W hw x hx y hy => hb ⟨x⁻¹*y,hR W hw x hx y hy,rfl⟩⟩

lemma grLengthSub {G : Type} [Group G] {l : G → ℝ} (hl : grLength l) (H : Subgroup G) :
    grLength (fun x : H => l x.val) := by
  refine ⟨⟨fun _ => hl.1.1 _,hl.1.2.1,fun _ => hl.1.2.2.1 _,fun _ _ => hl.1.2.2.2 _ _⟩,
    fun x h => Subtype.ext (hl.2.1 _ h),fun r => ?_⟩
  exact (hl.2.2 r).preimage (f:=fun x : H => x.val) Subtype.val_injective.injOn

lemma grNear {G : Type} [Group G] [Countable G] {l : G → ℝ} (hl : grLength l)
    (H : Subgroup G) (hH : grGFDC H) (A : Set G)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ A, ∃ g : H, grLD l x g ≤ C) : grFDCat (grLD l) A := by
  classical
  obtain ⟨C,hC,h⟩ := h
  choose! p hp using h
  let k : H → ℝ := fun x => l x.val
  have hg : ∀ x y z, grLD l x z ≤ grLD l x y + grLD l y z := (grDistOfL l hl.1).tri
  have hs : ∀ x y, grLD l x y = grLD l y x := (grDistOfL l hl.1).comm
  have hd : ∀ g, grLD l g g = 0 := (grDistOfL l hl.1).self
  have hm : ∀ x ∈ A, grLD l (p x) x ≤ C := by
    intro x hx
    rw [hs]
    exact hp _ hx
  obtain ⟨a,ha⟩ := grLengthChange hH (grLengthSub hl H)
  refine ⟨0+a,grPullLocal (P:=fun W => W ⊆ A) (f:=p) (e:=grLD k) hd ?_
    (fun _ _ h1 h2 => h1.trans h2) ?_ ha _ (Set.countable_singleton _)
    (fun W hw => (Set.mem_singleton_iff.mp hw).subset) ?_⟩
  · intro r hr
    refine ⟨r+2*C,by linarith,?_⟩
    intro W hw x hx y hy hs'
    change r+2*C ≤ grLD l (p x) (p y) at hs'
    linarith [hm x (hw hx),hp y (hw hy),hg (p x) x (p y),hg x y (p y)]
  · rintro B hb hb' ⟨R,hR⟩
    refine GrLevel.bounded hb ⟨R+2*C,?_⟩
    intro W hw x hx y hy
    have ht : grLD l (p x) (p y) ≤ R := hR W hw x hx y hy
    linarith [hp x (hb' W hw hx),hm y (hb' W hw hy),hg x (p x) y,hg (p x) (p y) y]
  · intro W _
    exact ⟨Set.univ,rfl,fun x => ⟨p x,Set.mem_univ _⟩,fun _ _ => rfl⟩

theorem prove_claim_21 : claim_21 := by
  classical
  rintro G _ _ X a ha hX hLf ⟨x,H,hH,hf⟩
  obtain ⟨l,hl⟩ := grGetLength G
  apply prove_claim_20 G X a ha hX
  refine ⟨x,l,hl,?_⟩
  intro R hr
  apply grNear hl H hf
  have h : ∀ y : X.X, (∃ g : G, a g x = y) → ∃ g : G, a g x = y := fun _ h => h
  choose! q hq using h
  obtain ⟨b,hb⟩ := ((hLf x R).image (fun y => l (q y))).bddAbove
  refine ⟨max 0 b,le_max_left ..,?_⟩
  intro g hg
  let t := q (a g⁻¹ x)
  have ht : a t x = a g⁻¹ x := hq _ ⟨g⁻¹,rfl⟩
  have hm : g*t ∈ H := by rw [hH,ha.2.2.1,ht,← ha.2.2.1,mul_inv_cancel,ha.2.1]
  refine ⟨⟨g*t,hm⟩,?_⟩
  change l (g⁻¹*(g*t)) ≤ _
  rw [inv_mul_cancel_left]
  apply le_trans _ (le_max_right ..)
  apply hb
  refine ⟨a g⁻¹ x,?_,rfl⟩
  change X.d x (a g⁻¹ x) ≤ R
  rw [← ha.2.2.2 g x,← ha.2.2.1,mul_inv_cancel,ha.2.1,X.comm]
  exact le_of_lt hg

theorem prove_claim_22 : claim_22 := by
  intro G H _ _ _ _ p hp hK hH
  obtain ⟨l,hl⟩ := grGetLength H
  let X := grDistOfL l hl.1
  let a : G → X.X → X.X := fun g y => p g * (show H from y)
  have ha : grAct X a := by
    constructor
    · change ∀ x y : H, l (x⁻¹*y) = 0 → x = y
      intro x y h
      exact (inv_mul_eq_one.mp (hl.2.1 _ h))
    · change (∀ x : H, p 1 * x = x) ∧ (∀ g h (x : H), p (g*h)*x = p g*(p h*x)) ∧
        (∀ g (x y : H), grLD l (p g*x) (p g*y) = grLD l x y)
      exact ⟨by simp,by simp [mul_assoc],fun _ _ _ => grLDinv _ _ _ _⟩
  refine prove_claim_21 G X a ha (grLengthChange hH hl) ?_ ⟨(1:H),p.ker,?_,hK⟩
  · change ∀ x : H, ∀ r : ℝ, {y | l (x⁻¹*y) ≤ r}.Finite
    intro x r
    apply (hl.2.2 r).preimage
    exact (mul_right_injective _).injOn
  · change ∀ g, g ∈ p.ker ↔ p g * 1 = 1
    simp [MonoidHom.mem_ker]

lemma grFDCsub {G : Type} [Group G] [Countable G] (h : grGFDC G) (H : Subgroup G) :
    grGFDC H := by
  obtain ⟨l,hl,a,ha⟩ := h
  let k := fun x : H => l x.val
  have hk : grLength k := grLengthSub hl H
  have hd : ∀ g, grLD k g g = 0 := (grDistOfL k hk.1).self
  refine ⟨k,hk,0+a,grPull (f:=fun x : H => x.val) (e:=grLD l) (P:=fun _ => True)
    hd (fun r hr => ⟨r,hr,fun _ _ h => h⟩) (fun _ _ _ _ => trivial)
    (fun B hb _ hB => GrLevel.bounded hb hB) ha _ (Set.countable_singleton _)
    (fun _ _ => trivial) ?_⟩
  exact fun W _ => ⟨Set.univ,rfl,fun x => ⟨x.val.val,Set.mem_univ _⟩,fun _ _ => rfl⟩

lemma grCosetStep {G : Type} [Group G] {l : G → ℝ} {H : Subgroup G} {r : ℝ}
    (h : ∀ x, l x ≤ r → x ∈ H) : grStep (grLD l) r {Set.univ} {(H : Set G)} := by
  let C := fun x : G => {y : G | x⁻¹*y ∈ H}
  have hm : ∀ x y z : G, x⁻¹*y ∈ H → y⁻¹*z ∈ H → x⁻¹*z ∈ H := by
    intro x y z h1 h2
    simpa [mul_assoc] using H.mul_mem h1 h2
  have hi : ∀ x y : G, x⁻¹*y ∈ H → y⁻¹*x ∈ H := by
    intro x y h
    simpa using H.inv_mem h
  have he : ∀ a b c, c ∈ C a → c ∈ C b → C a = C b := by
    intro a b c h1 h2
    ext z
    exact ⟨fun hz => hm b a z (hm b c a h2 (hi _ _ h1)) hz,
      fun hz => hm a b z (hm a c b h1 (hi _ _ h2)) hz⟩
  intro W hw
  rw [Set.mem_singleton_iff.mp hw]
  refine ⟨fun _ => Set.range C,?_,?_,?_⟩
  · intro x
    exact ⟨fun _ => ⟨true,C x,⟨x,rfl⟩,by simp [C]⟩,fun _ => Set.mem_univ _⟩
  · rintro i _ ⟨a,rfl⟩
    let p : C a ≃ H :=
      { toFun := fun x => ⟨a⁻¹*x.val,x.property⟩
        invFun := fun x => ⟨a*x.val,show a⁻¹*(a*x.val) ∈ H by simpa using x.property⟩
        left_inv := fun x => Subtype.ext (mul_inv_cancel_left _ _)
        right_inv := fun x => Subtype.ext (inv_mul_cancel_left _ _) }
    exact ⟨(H : Set G),rfl,p,fun x y => (grLDinv l a⁻¹ x.val y.val).symm⟩
  · rintro i _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ ne x hx y hy
    by_contra! hxy
    exact ne (he a b y (hm a x y hx (h _ hxy.le)) hy)

lemma grFDCunion {G : Type} [Group G] [Countable G] (F : ℕ → Subgroup G)
    (hF : Monotone F) (hu : ∀ x, ∃ n, x ∈ F n) (h : ∀ n, grGFDC (F n)) : grGFDC G := by
  classical
  obtain ⟨l,hl⟩ := grGetLength G
  have ht : ∀ n, grFDCat (grLD l) (F n : Set G) := by
    intro n
    exact grNear hl (F n) (h n) _ ⟨0,le_rfl,fun x hx =>
      ⟨⟨x,hx⟩,((grDistOfL l hl.1).self x).le⟩⟩
  unfold grFDCat at ht
  choose β hβ using ht
  choose p hp using hu
  refine ⟨l,hl,(⨆ n, β n)+1,grDecomp (Set.countable_singleton _)
     (lt_of_le_of_lt zero_le (lt_add_of_pos_right _ one_pos)) ?_⟩
  intro r hr
  obtain ⟨n,hn⟩ := ((hl.2.2 r).image p).bddAbove
  refine ⟨β n,lt_of_le_of_lt (Ordinal.le_iSup β n) (lt_add_of_pos_right _ one_pos),
    {(F n : Set G)},grCosetStep ?_,hβ n⟩
  intro x hx
  exact hF (hn (Set.mem_image_of_mem p (show x ∈ {z | l z ≤ r} from hx))) (hp x)

theorem prove_claim_18 : claim_18 := by
  classical
  intro G _ _
  refine ⟨fun F => grFDCunion F,⟨fun h H _ => grFDCsub h H,?_⟩⟩
  intro h
  obtain ⟨f,hf⟩ := exists_surjective_nat G
  let S := fun n => (Finset.range n).image f
  let F := fun n => Subgroup.closure ((S n : Finset G) : Set G)
  refine grFDCunion F ?_ ?_ (fun n => h (F n) ⟨S n,rfl⟩)
  · intro i j hij
    apply Subgroup.closure_mono
    exact Finset.image_subset_image (Finset.range_mono hij)
  · intro x
    obtain ⟨i,rfl⟩ := hf x
    exact ⟨i+1,Subgroup.subset_closure (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)⟩

lemma grFDCfinite (G : Type) [Group G] [Finite G] : grGFDC G := by
  obtain ⟨l,hl⟩ := grGetLength G
  obtain ⟨C,hc⟩ := (Set.finite_range l).bddAbove
  exact ⟨l,hl,0,GrLevel.bounded (Set.countable_singleton _)
    ⟨C,fun W _ x _ y _ => hc ⟨x⁻¹*y,rfl⟩⟩⟩

lemma grFDCinj {G H : Type} [Group G] [Group H] [Countable G]
    (i : G →* H) (hi : Function.Injective i) (h : grGFDC H) : grGFDC G := by
  obtain ⟨l,hl,a,ha⟩ := h
  let k := fun x : G => l (i x)
  have hk : grLength k := by
    refine ⟨⟨fun _ => hl.1.1 _,?_,?_,?_⟩,?_,fun r => (hl.2.2 r).preimage hi.injOn⟩
    · simp [k,hl.1.2.1]
    · simp [k,hl.1.2.2.1]
    · intro x y; unfold k; rw [map_mul]; exact hl.1.2.2.2 _ _
    · intro x hx; apply hi; rw [map_one]; exact hl.2.1 _ hx
  have hd : ∀ g, grLD k g g = 0 := (grDistOfL k hk.1).self
  have he : ∀ x y, grLD k x y = grLD l (i x) (i y) := by simp [grLD,k]
  refine ⟨k,hk,0+a,grPull (f:=i) (e:=grLD l) (P:=fun _ => True)
    hd (fun r hr => ⟨r,hr,fun x y h => h.trans (he x y).ge⟩) (fun _ _ _ _ => trivial)
    ?_ ha _ (Set.countable_singleton _) (fun _ _ => trivial) ?_⟩
  · rintro A hA _ ⟨R,hR⟩
    exact GrLevel.bounded hA ⟨R,fun W hw x hx y hy =>
      (he x y).le.trans (hR W hw x hx y hy)⟩
  · exact fun W _ => ⟨Set.univ,rfl,fun x => ⟨i x,Set.mem_univ _⟩,fun _ _ => rfl⟩

lemma grLineProd (x y z : ℝ) :
    min ((|x|+|y|-|x-y|)/2) ((|y|+|z|-|y-z|)/2) ≤ (|x|+|z|-|x-z|)/2 := by
  rcases le_total x z with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    rcases le_total y 0 with hy|hy
    · apply min_le_of_right_le
      rw [abs_of_nonpos hy]
      linarith [neg_le_abs (y-z),neg_le_abs x]
    · apply min_le_of_left_le
      rw [abs_of_nonneg hy]
      linarith [neg_le_abs (x-y),le_abs_self z]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    rcases le_total y 0 with hy|hy
    · apply min_le_of_left_le
      rw [abs_of_nonpos hy]
      linarith [le_abs_self (x-y),neg_le_abs z]
    · apply min_le_of_right_le
      rw [abs_of_nonneg hy]
      linarith [le_abs_self (y-z),le_abs_self x]

lemma grCyclicFDC (G : Type) [Group G] [Countable G] (g : G)
    (hg : Subgroup.zpowers g = ⊤) : grGFDC G := by
  rcases finite_or_infinite G with hf|hi
  · exact grFDCfinite G
  let e := (intEquivOfZPowersEqTop g hg).symm
  let X := grAsSpace grWalk grWalkWord.1
  letI : Countable X.X := inferInstanceAs (Countable ℤ)
  have hx : grFDCat X.d Set.univ := by
    apply grHyperCount (o:=(0:ℤ))
    intro a b c
    let x : ℤ := a
    let y : ℤ := b
    let z : ℤ := c
    change min ((grWalk x 0+grWalk y 0-grWalk x y)/2)
      ((grWalk y 0+grWalk z 0-grWalk y z)/2) ≤ (grWalk x 0+grWalk z 0-grWalk x z)/2
    simpa only [grWalk,Int.cast_zero,sub_zero] using grLineProd x y z
  let a : G → X.X → X.X := fun u x => (e u).toAdd + (show ℤ from x)
  have ha : grAct X a := by
    refine ⟨grWalkWord.2.1,?_,?_,?_⟩
    · change ∀ x : ℤ, (e 1).toAdd + x = x
      simp
    · change ∀ u v (x : ℤ), (e (u*v)).toAdd+x = (e u).toAdd+((e v).toAdd+x)
      simp [add_assoc]
    · exact fun u x y => grWalkWord.2.2.1 _ _ _
  apply prove_claim_21 G X a ha hx
  · change ∀ x : ℤ, ∀ r : ℝ, {y : ℤ | grWalk x y ≤ r}.Finite
    intro x r
    apply (Set.finite_Icc ⌊(x:ℝ)-r⌋ ⌈(x:ℝ)+r⌉).subset
    intro y h
    obtain ⟨h1,h2⟩ := abs_le.mp (show |(x:ℝ)-y| ≤ r from h)
    exact ⟨(by simpa using Int.floor_mono (show (x:ℝ)-r ≤ y by linarith)),
      (by simpa using Int.ceil_mono (show (y:ℝ) ≤ x+r by linarith))⟩
  · refine ⟨(0:ℤ),⊥,?_,grFDCfinite _⟩
    intro u
    change u ∈ (⊥ : Subgroup G) ↔ (e u).toAdd + (0:ℤ) = 0
    rw [Subgroup.mem_bot,add_zero]
    exact ⟨by rintro rfl; simp,fun h => e.injective (by rw [map_one]; exact h)⟩

lemma grAbFG {G : Type} [Group G] [Countable G] (ha : ∀ x y : G, x*y=y*x)
    (s : Finset G) : grGFDC (Subgroup.closure (s : Set G)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty,Subgroup.closure_empty]
    exact grFDCfinite _
  | @insert x s _ ih =>
    let A := Subgroup.closure (s : Set G)
    let B := Subgroup.closure ((insert x s : Finset G) : Set G)
    let N := A.comap B.subtype
    have hB : ∀ u v : B, u*v = v*u := fun u v => Subtype.ext (ha _ _)
    letI : N.Normal := by
      constructor
      intro n hn g
      rw [hB g n,mul_assoc,mul_inv_cancel,mul_one]
      exact hn
    let q := QuotientGroup.mk' N
    have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
    haveI : Countable (B ⧸ N) := hq.countable
    have hN : grGFDC N := by
      let i : N →* A := (B.subtype.comp N.subtype).codRestrict A (fun u => u.property)
      exact grFDCinj i (by intro a b h; exact Subtype.ext (Subtype.ext (congrArg (fun z : A => z.val) h))) ih
    have hker : q.ker = N := QuotientGroup.ker_mk' N
    have hK : grGFDC q.ker := (congrArg (fun D : Subgroup B => grGFDC D) hker).mpr hN
    apply prove_claim_22 B (B ⧸ N) q hq hK
    let v : B := ⟨x,Subgroup.subset_closure (Finset.mem_insert_self x s)⟩
    apply grCyclicFDC _ (q v)
    apply (Subgroup.eq_top_iff' _).mpr
    intro y
    obtain ⟨⟨a,h⟩,rfl⟩ := hq y
    refine Subgroup.closure_induction (p:=fun g hg => q ⟨g,hg⟩ ∈ Subgroup.zpowers (q v))
      ?_ ?_ ?_ ?_ h
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz'
      · exact Subgroup.mem_zpowers _
      · have hm : (⟨z,Subgroup.subset_closure hz⟩ : B) ∈ N := Subgroup.subset_closure hz'
        rw [show q ⟨z,Subgroup.subset_closure hz⟩ = 1 from (QuotientGroup.eq_one_iff _).mpr hm]
        exact Subgroup.one_mem _
    · change q 1 ∈ _
      rw [map_one]; exact Subgroup.one_mem _
    · intro b c hb hc h1 h2
      change q (⟨b,hb⟩*⟨c,hc⟩) ∈ _
      rw [map_mul]
      exact Subgroup.mul_mem _ h1 h2
    · intro b hb h1
      change q (⟨b,hb⟩:B)⁻¹ ∈ _
      rw [map_inv]
      exact Subgroup.inv_mem _ h1

theorem prove_claim_47 : claim_47 := by
  intro G _ _ h
  apply (prove_claim_46 G).mp h grGFDC
  constructor
  · exact fun K _ _ => grFDCfinite K
  · intro K _ _ ha
    apply (prove_claim_18 K).2.mpr
    rintro H ⟨s,rfl⟩
    exact grAbFG ha s
  · exact fun K H _ _ _ _ => prove_claim_22 K H
  · exact fun K _ _ => grFDCunion

lemma grUmul {K : Type} [Field K] {n : ℕ} {A B : grGL n K} (ha : grU A) (hb : grU B) :
    grU (A*B) := by
  constructor
  · intro i j h
    rw [Units.val_mul,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h1 : k < i
    · rw [ha.1 _ _ h1,zero_mul]
    · rw [hb.1 _ _ (lt_of_lt_of_le h (le_of_not_gt h1)),mul_zero]
  · intro i
    rw [Units.val_mul,Matrix.mul_apply,Finset.sum_eq_single i]
    · rw [ha.2,hb.2,one_mul]
    · intro k _ ne
      rcases lt_or_gt_of_ne ne with h|h
      · rw [ha.1 _ _ h,zero_mul]
      · rw [hb.1 _ _ h,mul_zero]
    · simp

lemma grUinv {K : Type} [Field K] {n : ℕ} {A : grGL n K} (ha : grU A) : grU A⁻¹ := by
  let B := A⁻¹
  have h : ∀ t : ℕ, ∀ i j : Fin n, n ≤ t+i.val → j ≤ i →
      B.val i j = if i = j then 1 else 0 := by
    intro t
    induction t with
    | zero => intro i j h; omega
    | succ t ih =>
      intro i j hi hj
      have e : (A.val * B.val) i j = if i = j then 1 else 0 := by
        rw [show A.val * B.val = 1 from A.val_inv,Matrix.one_apply]
      rw [Matrix.mul_apply,Finset.sum_eq_single i] at e
      · rwa [ha.2,one_mul] at e
      · intro k _ ne
        rcases lt_or_gt_of_ne ne with h1|h1
        · rw [ha.1 _ _ h1,zero_mul]
        · rw [ih k j (by omega) (by omega),if_neg (by omega),mul_zero]
      · simp
  exact ⟨fun i j hji => (h n i j (by omega) hji.le).trans (if_neg hji.ne'),
    fun i => (h n i i (by omega) le_rfl).trans (if_pos rfl)⟩

lemma grUSum {K I : Type} [Field K] {v : K → ℝ} (hv : grDiscrete v)
    {c : ℝ} (hc : 0 ≤ c) (s : Finset I) (f : I → K) (h : ∀ i, v (f i) ≤ c) :
    v (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,(hv.2.1 _).mpr rfl]; exact hc
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hv.2.2.2.1 _ _).trans (max_le (h i) ih)

def grGauge {K : Type} [Field K] {n : ℕ} (v : K → ℝ) (r : ℝ) (A : grGL n K) : Prop :=
  grU A ∧ ∀ i j : Fin n, v (A.val i j) ≤ Real.exp (((j.val:ℝ) - i.val)*r)

lemma grGaugeMul {K : Type} [Field K] {n : ℕ} {v : K → ℝ} (hv : grDiscrete v)
    {r : ℝ} {A B : grGL n K} (ha : grGauge v r A) (hb : grGauge v r B) :
    grGauge v r (A*B) := by
  refine ⟨grUmul ha.1 hb.1,?_⟩
  intro i j
  rw [Units.val_mul,Matrix.mul_apply]
  apply grUSum hv (Real.exp_pos _).le
  intro k
  rw [hv.2.2.1]
  refine (mul_le_mul (ha.2 i k) (hb.2 k j) (hv.1 _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

lemma grGaugeOne {K : Type} [Field K] {n : ℕ} {v : K → ℝ} (hv : grDiscrete v)
    (r : ℝ) : grGauge v r (1 : grGL n K) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j hj
    change (1 : Matrix (Fin n) (Fin n) K) i j = 0
    rw [Matrix.one_apply,if_neg hj.ne']
  · intro i
    exact Matrix.one_apply_eq _
  · intro i j
    change v ((1 : Matrix (Fin n) (Fin n) K) i j) ≤ _
    rw [Matrix.one_apply]
    split
    · rename_i e; subst j; simp [grDiscOne hv]
    · rw [(hv.2.1 _).mpr rfl]; exact (Real.exp_pos _).le

def grGaugeSub {K : Type} [Field K] {n : ℕ} {v : K → ℝ} (hv : grDiscrete v)
    (r : ℝ) : Subgroup (grGL n K) where
  carrier := {A | grGauge v r A ∧ grGauge v r A⁻¹}
  one_mem' := ⟨grGaugeOne hv _,by rw [inv_one]; exact grGaugeOne hv _⟩
  mul_mem' := by
    intro a b ha hb
    exact ⟨grGaugeMul hv ha.1 hb.1,by rw [mul_inv_rev]; exact grGaugeMul hv hb.2 ha.2⟩
  inv_mem' := by
    intro a ha
    exact ⟨ha.2,by rw [inv_inv]; exact ha.1⟩

lemma grEntryLower {K : Type} [Field K] {n : ℕ} (v : K → ℝ)
    (A : grGL n K) (i j : Fin n) : v (A.val i j) ≤ grEntry v A :=
  le_csSup (Set.finite_range _).bddAbove ⟨(i,j),rfl⟩

lemma grEntryPos {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
    {v : K → ℝ} (hv : grDiscrete v) {A : grGL n K} (ha : grU A) :
    0 < grEntry v A := by
  have e := grEntryLower v A ⟨0,hn⟩ ⟨0,hn⟩
  rw [ha.2,grDiscOne hv] at e
  exact one_pos.trans_le e

lemma grGaugeInner {K : Type} [Field K] {n : ℕ} (hn : 0 < n) {v : K → ℝ} (hv : grDiscrete v)
    {r : ℝ} (hr : 0 < r) {A : grGL n K} (ha : grU A) (he : grEntry v A ≤ Real.exp r) :
    grGauge v r A := by
  refine ⟨ha,fun i j => ?_⟩
  rcases lt_trichotomy i j with h|h|h
  · have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
    exact ((grEntryLower _ _ i j).trans he).trans
      (Real.exp_le_exp.mpr (by nlinarith))
  · subst j; simp [ha.2,grDiscOne hv]
  · rw [ha.1 _ _ h,(hv.2.1 _).mpr rfl]
    exact (Real.exp_pos _).le

lemma grGaugeContains {K : Type} [Field K] {n : ℕ} (hn : 0 < n) {v : K → ℝ} (hv : grDiscrete v)
    {r : ℝ} (hr : 0 < r) {A : grGL n K} (ha : grU A) (hl : grLL (grEntry v) A < r) :
    A ∈ grGaugeSub hv r := by
  have hm : 0 < max (grEntry v A) (grEntry v A⁻¹) :=
    (grEntryPos hn hv ha).trans_le (le_max_left ..)
  have ht := (Real.log_lt_iff_lt_exp hm).mp hl
  exact ⟨grGaugeInner hn hv hr ha ((le_max_left ..).trans ht.le),
    grGaugeInner hn hv hr (grUinv ha) ((le_max_right ..).trans ht.le)⟩

lemma grGaugeBound {K : Type} [Field K] {n : ℕ} (hn : 0 < n) {v : K → ℝ}
    {r : ℝ} (hr : 0 < r) {A : grGL n K} (ha : grGauge v r A) :
    grEntry v A ≤ Real.exp (n*r) := by
  apply csSup_le
  · exact ⟨_,⟨(⟨0,hn⟩,⟨0,hn⟩),rfl⟩⟩
  rintro _ ⟨⟨i,j⟩,rfl⟩
  refine (ha.2 _ _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hr.le))
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast j.isLt.le)

lemma grGaugeRadius {K : Type} [Field K] {n : ℕ} (hn : 0 < n) {v : K → ℝ} (hv : grDiscrete v)
    {r : ℝ} (hr : 0 < r) {A : grGL n K} (ha : A ∈ grGaugeSub hv r) :
    grLL (grEntry v) A ≤ n*r :=
  (Real.log_le_iff_le_exp ((grEntryPos hn hv ha.1.1).trans_le (le_max_left ..))).mpr
    (max_le (grGaugeBound hn hr ha.1) (grGaugeBound hn hr ha.2))

lemma grGaugeLayer {K : Type} [Field K] {n : ℕ} (hn : 0 < n) {v : K → ℝ} (hv : grDiscrete v)
    {r : ℝ} (hr : 0 < r) :
    let d := grLD (grLL (n:=n) (grEntry v))
    let H := (grGaugeSub (n:=n) hv r : Set (grGL n K))
    ∃ C : Set (Set (grGL n K)), ⋃₀ C = {A | grU A} ∧
      (∀ W ∈ C, grIsoSet d W H) ∧
      (∀ A ∈ C, ∀ B ∈ C, A ≠ B → ∀ x ∈ A, ∀ y ∈ B, r ≤ d x y) := by
  let H := grGaugeSub (n:=n) hv r
  let U := {g : grGL n K | grU g}
  let C := fun x : grGL n K => {y : grGL n K | x⁻¹*y ∈ H}
  have hm : ∀ x y z : grGL n K, x⁻¹*y ∈ H → y⁻¹*z ∈ H → x⁻¹*z ∈ H := by
    intro x y z h1 h2
    simpa [mul_assoc] using H.mul_mem h1 h2
  have hi : ∀ x y : grGL n K, x⁻¹*y ∈ H → y⁻¹*x ∈ H := by
    intro x y h
    simpa using H.inv_mem h
  have he : ∀ a b c, c ∈ C a → c ∈ C b → C a = C b := by
    intro a b c h1 h2
    ext z
    exact ⟨fun hz => hm b a z (hm b c a h2 (hi _ _ h1)) hz,
      fun hz => hm a b z (hm a c b h1 (hi _ _ h2)) hz⟩
  have hU : ∀ g ∈ U, ∀ x ∈ C g, grU x := by
    intro g hg x hx
    have hu : grU (g⁻¹*x) := hx.1.1
    simpa only [mul_inv_cancel_left] using grUmul hg hu
  refine ⟨C '' U,?_,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨_,⟨g,hg,rfl⟩,hx⟩
      exact hU g hg x hx
    · intro hx
      exact ⟨C x,⟨x,hx,rfl⟩,by simp [C]⟩
  · rintro _ ⟨a,_,rfl⟩
    let p : C a ≃ H :=
      { toFun := fun x => ⟨a⁻¹*x.val,x.property⟩
        invFun := fun x => ⟨a*x.val,show a⁻¹*(a*x.val) ∈ H by simpa using x.property⟩
        left_inv := fun x => Subtype.ext (mul_inv_cancel_left _ _)
        right_inv := fun x => Subtype.ext (inv_mul_cancel_left _ _) }
    exact ⟨p,fun x y => (grLDinv _ a⁻¹ x.val y.val).symm⟩
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ ne x hx y hy
    by_contra! hxy
    have hs := grUmul (grUinv (hU a ha x hx)) (hU b hb y hy)
    exact ne (he a b y (hm a x y hx (grGaugeContains hn hv hr hs hxy)) hy)

theorem prove_claim_42 : claim_42 := by
  intro K _ n hn v hv p hp
  let d := grLD (grLL (n:=n) (grEntry v))
  have hbd : ∀ r : ℝ, 0 < r → ∀ x ∈ grGaugeSub (n:=n) hv r, ∀ y ∈ grGaugeSub (n:=n) hv r,
      d x y ≤ n*r := fun r hr x hx y hy =>
    grGaugeRadius hn hv hr ((grGaugeSub hv r).mul_mem ((grGaugeSub hv r).inv_mem hx) hy)
  constructor
  · intro r hr
    obtain ⟨C,hC,hi,hs⟩ := grGaugeLayer hn hv hr
    refine ⟨n*r,C,hC,?_,hs⟩
    intro W hw x hx y hy
    obtain ⟨e,he⟩ := hi W hw
    exact (he ⟨x,hx⟩ ⟨y,hy⟩).le.trans
      (hbd r hr _ (e _).property _ (e _).property)
  · refine grDecomp (Set.countable_singleton _) one_pos ?_
    intro r hr
    obtain ⟨C,hC,hi,hs⟩ := grGaugeLayer hn hv hr
    refine ⟨0,zero_lt_one,{(grGaugeSub (n:=n) hv r : Set (grGL n K))},?_,
      GrLevel.bounded (Set.countable_singleton _) ⟨n*r,?_⟩⟩
    · intro W hw
      rw [Set.mem_singleton_iff.mp hw,← hC]
      refine ⟨fun _ => C,?_,fun _ A ha => ⟨_,rfl,hi A ha⟩,fun _ => hs⟩
      exact fun x => ⟨by rintro ⟨A,hA,hx⟩; exact ⟨true,A,hA,hx⟩,
        by rintro ⟨_,A,hA,hx⟩; exact ⟨A,hA,hx⟩⟩
    · intro W hw
      rw [Set.mem_singleton_iff.mp hw]
      exact hbd r hr

lemma grExtVal {A K : Type} [CommRing A] [IsDomain A] [Field K] (q : A →+* K)
    (hi : Function.Injective q) (hs : ∀ x, ∃ a b, b ≠ 0 ∧ q a / q b = x)
    (v : A → ℝ) (hz : ∀ x, v x = 0 ↔ x = 0) (hp : ∀ x, 0 ≤ v x)
    (hm : ∀ a b, v (a*b) = v a*v b)
    (ha : ∀ a b, v (a+b) ≤ max (v a) (v b))
    (hr : ∀ a b, b ≠ 0 → v a / v b < 1 → v a / v b ≤ Real.exp (-1)) :
    ∃ w : K → ℝ, grDiscrete w ∧ ∀ a b, b ≠ 0 → w (q a / q b) = v a / v b := by
  classical
  have hq : ∀ b, b ≠ 0 → q b ≠ 0 :=
    fun b hb h => hb (hi (h.trans (map_zero q).symm))
  have hv : ∀ b, b ≠ 0 → v b ≠ 0 := fun b => mt (hz b).mp
  have hfun := hs
  choose f g hg hfg using hfun
  let w := fun x => v (f x) / v (g x)
  have he : ∀ a b, b ≠ 0 → w (q a / q b) = v a / v b := by
    intro a b hb
    let x := q a / q b
    have ht := (div_eq_div_iff (hq _ (hg x)) (hq b hb)).mp (hfg x)
    rw [← map_mul,← map_mul] at ht
    exact (div_eq_div_iff (hv _ (hg x)) (hv _ hb)).mpr
      (by rw [← hm,← hm,hi ht])
  refine ⟨w,⟨fun x => div_nonneg (hp _) (hp _),?_,?_,?_,Real.exp (-1),
      Real.exp_pos _,Real.exp_lt_one_iff.mpr (by norm_num),?_⟩,he⟩
  · intro x
    obtain ⟨a,b,hb,rfl⟩ := hs x
    rw [he _ _ hb,div_eq_zero_iff,div_eq_zero_iff,hz,or_iff_left (hq b hb),or_iff_left (hv b hb)]
    exact ⟨fun h => by rw [h,map_zero],fun h => hi (h.trans (map_zero q).symm)⟩
  · intro x y
    obtain ⟨a,b,hb,rfl⟩ := hs x
    obtain ⟨c,d,hd,rfl⟩ := hs y
    rw [he _ _ hb,he _ _ hd,div_mul_div_comm,div_mul_div_comm,← map_mul,← map_mul,
      he _ _ (mul_ne_zero hb hd),hm,hm]
  · intro x y
    obtain ⟨a,b,hb,rfl⟩ := hs x
    obtain ⟨c,d,hd,rfl⟩ := hs y
    have hbd := mul_ne_zero hb hd
    have hp' : 0 < v (b*d) := lt_of_le_of_ne (hp _) (hv _ hbd).symm
    rw [he _ _ hb,he _ _ hd,div_add_div _ _ (hq _ hb) (hq _ hd)]
    simp only [← map_mul,← map_add]
    rw [he _ _ hbd]
    refine (div_le_div_of_nonneg_right (ha _ _) hp'.le).trans ?_
    rw [← max_div_div_right hp'.le,hm b d,hm,hm]
    apply max_le_max
    · exact (mul_div_mul_right _ _ (hv d hd)).le
    · exact (mul_div_mul_left _ _ (hv b hb)).le
  · intro x
    obtain ⟨a,b,hb,rfl⟩ := hs x
    rw [he _ _ hb]
    exact hr a b hb

lemma grDegMultiply {n : ℕ} {K : Type} [Field K] (i : Fin n) (p q : grMv n K)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    MvPolynomial.degreeOf i (p*q) = MvPolynomial.degreeOf i p + MvPolynomial.degreeOf i q := by
  let e := (MvPolynomial.renameEquiv K (Equiv.optionSubtypeNe i).symm).trans
    (MvPolynomial.optionEquivLeft K {j // j ≠ i})
  have h : ∀ a : grMv n K, MvPolynomial.degreeOf i a = (e a).natDegree :=
    fun a => MvPolynomial.degreeOf_eq_natDegree i a
  rw [h,h,h,map_mul,Polynomial.natDegree_mul (by simpa using hp : e p ≠ 0)
    (by simpa using hq : e q ≠ 0)]

lemma grDegreesExist (n : ℕ) (K : Type) [Field K] :
    ∃ w : Fin n → grFt n K → ℝ, grDegreeFamily w := by
  classical
  let v := fun (i : Fin n) (p : grMv n K) =>
    if p=0 then (0:ℝ) else Real.exp (MvPolynomial.degreeOf i p)
  have hp : ∀ i p, 0 ≤ v i p := by
    intro i p
    unfold v
    split <;> positivity
  have hz : ∀ i p, v i p = 0 ↔ p = 0 := by
    intro i p
    by_cases h : p = 0 <;> simp [v,h,Real.exp_ne_zero]
  have hm : ∀ i p q, v i (p*q) = v i p*v i q := by
    intro i p q
    by_cases hp' : p = 0
    · simp [v,hp']
    by_cases hq : q = 0
    · simp [v,hq]
    simp only [v,if_neg hp',if_neg hq,if_neg (mul_ne_zero hp' hq),
      grDegMultiply i p q hp' hq,Nat.cast_add,Real.exp_add]
  have ha : ∀ i p q, v i (p+q) ≤ max (v i p) (v i q) := by
    intro i p q
    by_cases hp' : p = 0
    · rw [hp',zero_add]; exact le_max_right ..
    by_cases hq : q = 0
    · rw [hq,add_zero]; exact le_max_left ..
    by_cases h : p+q = 0
    · rw [(hz i _).mpr h]
      exact (hp i p).trans (le_max_left ..)
    simp only [v,if_neg hp',if_neg hq,if_neg h]
    rcases le_max_iff.mp (MvPolynomial.degreeOf_add_le i p q) with hl|hr
    · exact le_max_of_le_left (Real.exp_le_exp.mpr (by exact_mod_cast hl))
    · exact le_max_of_le_right (Real.exp_le_exp.mpr (by exact_mod_cast hr))
  have hr : ∀ i p q, q ≠ 0 → v i p / v i q < 1 → v i p / v i q ≤ Real.exp (-1) := by
    intro i p q hq h
    by_cases h0 : p = 0
    · rw [(hz i _).mpr h0,zero_div]; exact (Real.exp_pos _).le
    simp only [v,if_neg hq,if_neg h0,← Real.exp_sub,Real.exp_lt_one_iff] at h ⊢
    have hlt : MvPolynomial.degreeOf i p < MvPolynomial.degreeOf i q :=
      by exact_mod_cast sub_neg.mp h
    have he : (MvPolynomial.degreeOf i p:ℝ)+1 ≤ MvPolynomial.degreeOf i q :=
      by exact_mod_cast Nat.succ_le_of_lt hlt
    exact Real.exp_le_exp.mpr (by linarith)
  have hs : ∀ x : grFt n K, ∃ a b : grMv n K, b ≠ 0 ∧ grFrac a / grFrac b = x := by
    intro x
    obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective (grMv n K) x
    exact ⟨a,b,mem_nonZeroDivisors_iff_ne_zero.mp hb,h⟩
  have h := fun i => grExtVal (grFrac (K:=K) (n:=n))
    (IsFractionRing.injective _ _) hs (v i) (hz i) (hp i) (hm i) (ha i) (hr i)
  choose w hw hu using h
  refine ⟨w,fun i => ⟨hw i,fun p q hp hq => ?_⟩⟩
  rw [hu _ _ _ hq]
  simp only [v,if_neg hp,if_neg hq,Real.exp_sub]

lemma grDegreesBall {n : ℕ} {K : Type} [Field K] {w : Fin n → grFt n K → ℝ}
    (hw : grDegreeFamily w) (i : Fin n) (p : grMv n K) (k : ℕ) :
    w i (grFrac p) ≤ Real.exp k ↔ MvPolynomial.degreeOf i p ≤ k := by
  by_cases h : p = 0
  · rw [h,map_zero,((hw i).1.2.1 _).mpr rfl,MvPolynomial.degreeOf_zero]
    exact iff_of_true (Real.exp_pos _).le (Nat.zero_le _)
  have he := (hw i).2 p 1 h one_ne_zero
  rw [map_one,div_one,MvPolynomial.degreeOf_one,Nat.cast_zero,sub_zero] at he
  rw [he,Real.exp_le_exp]
  exact_mod_cast Iff.rfl

lemma grPolyFinite {n : ℕ} (K : Type) [Field K] [Finite K] (k : ℕ) :
    {p : grMv n K | ∀ i, MvPolynomial.degreeOf i p ≤ k}.Finite := by
  let S := {a : Fin n →₀ ℕ | ∀ i, a i ≤ k}
  let f := fun (a : S) (i : Fin n) => (⟨a.val i,Nat.lt_succ_of_le (a.property i)⟩ : Fin (k+1))
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact Finsupp.ext fun i => congrArg Fin.val (congrFun h i)
  haveI : Finite S := Finite.of_injective f hi
  let A := {p : grMv n K | ∀ i, MvPolynomial.degreeOf i p ≤ k}
  let e : A → (S → K) := fun p a => p.val.coeff a.val
  have h0 : ∀ p : A, ∀ a, a ∉ S → p.val.coeff a = 0 := by
    intro p a ha
    by_contra h
    exact ha (fun i => MvPolynomial.degreeOf_le_iff.mp (p.property i) a
      (MvPolynomial.mem_support_iff.mpr h))
  have h1 : Function.Injective e := by
    intro p q h
    apply Subtype.ext
    apply MvPolynomial.ext
    intro a
    by_cases ha : a ∈ S
    · exact congrFun h ⟨a,ha⟩
    · rw [h0 p a ha,h0 q a ha]
  exact Finite.of_injective e h1

theorem prove_claim_34 : claim_34 := by
  intro K _ _
  constructor
  · obtain ⟨w,hw⟩ := grDegreesExist 1 K
    refine ⟨w,hw,fun k => ⟨fun p => grDegreesBall hw 0 p k,?_⟩⟩
    apply (grPolyFinite (n:=1) K k).subset
    intro p hp i
    rw [Subsingleton.elim i 0]
    exact hp
  · intro n _
    obtain ⟨w,hw⟩ := grDegreesExist n K
    have hfin : ∀ k : ℕ, {p : grMv n K | ∀ i, w i (grFrac p) ≤ Real.exp k}.Finite := by
      intro k
      exact (grPolyFinite (n:=n) K k).subset fun p hp i => (grDegreesBall hw i p k).mp (hp i)
    refine ⟨w,hw,?_,hfin⟩
    refine ⟨∅,Set.countable_empty,by simp,fun k => ⟨∅,by simp,fun s hs => ?_⟩⟩
    obtain ⟨m,hm⟩ := exists_nat_gt k
    apply ((hfin m).image grFrac).subset
    rintro x ⟨⟨p,rfl⟩,hp,_⟩
    exact ⟨p,fun i => (hp i).trans (Real.exp_le_exp.mpr hm.le),rfl⟩

open scoped Manifold ContDiff in
def claim_74 : Prop :=
  ∀ (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [ConnectedSpace G],
    (∀ N : Subgroup G, N.Normal → IsConnected (N : Set G) → IsSolvable N → N = ⊥) →
      ∀ H : Subgroup G, DiscreteTopology H → grGFad H ∧ grGFDC H

noncomputable abbrev grPiGroup (n : ℕ) :=
  Matrix.SpecialLinearGroup (Fin n) (Subring.closure ({Real.pi} : Set ℝ))

def grPiAllPositive : Prop := ∀ n : ℕ, 0 < n → grGFDC (grPiGroup n) ∧ ¬ grGFad (grPiGroup n)

theorem grPiOneCase : ¬ grPiAllPositive := by
  intro h
  apply (h 1 one_pos).2
  let G := grPiGroup 1
  let l := fun _ : G => (0:ℝ)
  have hl : grLength l :=
    ⟨⟨fun _ => le_rfl,rfl,fun _ => rfl,fun _ _ => by simp [l]⟩,
      fun _ _ => Subsingleton.elim _ _,fun _ => Set.toFinite _⟩
  refine ⟨l,hl,0,fun r hr => ⟨0,fun _ => {Set.univ},?_,?_,?_⟩⟩
  · exact fun x => ⟨0,_,rfl,Set.mem_univ _⟩
  · exact fun _ _ _ _ _ _ _ => le_rfl
  · intro i A hA C hC hne
    exact (hne ((Set.mem_singleton_iff.mp hA).trans (Set.mem_singleton_iff.mp hC).symm)).elim

/- The example illustrates the non-discrete case on p.3.
   The order-one trivial group is checked separately in grPiOneCase. -/
def claim_75 : Prop := ∀ n : ℕ, 2 ≤ n → grGFDC (grPiGroup n) ∧ ¬ grGFad (grPiGroup n)

def grExpands (m : ℕ → ℕ) (T : (i : ℕ) → SimpleGraph (Fin (m i))) : Prop :=
  (∀ i, 0 < m i ∧ (T i).Connected) ∧
  (∀ N : ℕ, ∃ i : ℕ, ∀ j ≥ i, N ≤ m j) ∧
  (∃ D : ℕ, ∀ i x, ((T i).neighborSet x).ncard ≤ D) ∧
  (∃ c : ℝ, 0 < c ∧ ∀ i, ∀ S : Finset (Fin (m i)), 2*S.card ≤ m i →
    c * S.card ≤ (({y | y ∉ S ∧ ∃ x ∈ S, (T i).Adj x y} : Set (Fin (m i))).ncard : ℝ))

def grExpMetric {m : ℕ → ℕ} (T : (i : ℕ) → SimpleGraph (Fin (m i)))
    (d : ((i : ℕ) × Fin (m i)) → ((i : ℕ) × Fin (m i)) → ℝ) : Prop :=
  grPseudo d ∧ (∀ x y, d x y = 0 → x = y) ∧
  (∀ i x y, d ⟨i,x⟩ ⟨i,y⟩ = ((T i).dist x y : ℝ)) ∧
  (∀ R : ℝ, ∃ N : ℕ, ∀ i j : ℕ, i ≠ j → N ≤ i+j → ∀ x y, R < d ⟨i,x⟩ ⟨j,y⟩)

def grWeakStep {X : Type} (d : X → X → ℝ) (r : ℝ) (F H : Set (Set X)) (n : ℕ) : Prop :=
  ∀ W ∈ F, ∃ C : Fin (n+1) → Set (Set X),
    (∀ x, x ∈ W ↔ ∃ i, ∃ A ∈ C i, x ∈ A) ∧
    (∀ i, ∀ A ∈ C i, ∃ B ∈ H, grIsoSet d A B) ∧
    (∀ i, ∀ A ∈ C i, ∀ B ∈ C i, A ≠ B → ∀ x ∈ A, ∀ y ∈ B, r ≤ d x y)

inductive GrWeak {X : Type} (d : X → X → ℝ) : Set (Set X) → Prop
  | bounded {F : Set (Set X)} : F.Countable →
      (∃ b : ℝ, ∀ W ∈ F, ∀ x ∈ W, ∀ y ∈ W, d x y ≤ b) → GrWeak d F
  | decompose {F : Set (Set X)} : F.Countable → ∀ n : ℕ, ∀ H : ℝ → Set (Set X),
      (∀ r : ℝ, 0 < r → grWeakStep d r F (H r) n) →
      (∀ r : ℝ, 0 < r → GrWeak d (H r)) → GrWeak d F

def grHilbert {X : Type} (d : X → X → ℝ) : Prop :=
  ∃ (E : Type) (_s : NormedAddCommGroup E) (_t : InnerProductSpace ℝ E) (_c : CompleteSpace E),
    ∃ f : X → E, ∃ A : GrCtrl, ∀ x y, A.l (d x y) ≤ dist (f x) (f y) ∧
       dist (f x) (f y) ≤ A.u (d x y)

def claim_84 : Prop :=
  ∀ (m : ℕ → ℕ) (T : (i : ℕ) → SimpleGraph (Fin (m i))), grExpands m T →
  ∀ d, grExpMetric T d → (¬grHilbert d) ∧ (¬ GrWeak d {Set.univ}) ∧ (¬ grFDCat d Set.univ)

open scoped Classical

def grRF {X : Type} [MetricSpace X] (d : ℝ) (S : Set X) : Set (Finset X) :=
  {t | t.Nonempty ∧ (∀ x ∈ t, x ∈ S) ∧ ∀ x ∈ t, ∀ y ∈ t, dist x y ≤ d}

def grRel {X : Type} [MetricSpace X] (a b : ℝ) (S : Set X) :=
  grRF a Set.univ ∪ grRF b S

structure GrPoint (X : Type) where
  w : X →₀ ℝ
  pos : ∀ i, 0 ≤ w i
  total : ∑ i ∈ w.support, w i = 1

def grRealize {X : Type} (K : Set (Finset X)) : Set (GrPoint X) :=
  {x | ∃ t ∈ K, x.w.support ⊆ t}

noncomputable def grEuclidSeg {X : Type} (x y : GrPoint X) : ℝ :=
  Real.sqrt ((∑ i ∈ x.w.support ∪ y.w.support, (x.w i - y.w i)^2) / 2)

inductive GrChain {X : Type} (K : Set (Finset X)) : GrPoint X → GrPoint X → ℝ → Prop
  | refl {x} : x ∈ grRealize K → GrChain K x x 0
  | step {x y z t r} : GrChain K x y r → t ∈ K → y.w.support ⊆ t → z.w.support ⊆ t →
      GrChain K x z (r + grEuclidSeg y z)

def grPathLe {X : Type} (K : Set (Finset X)) (x y : GrPoint X) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, GrChain K x y r ∧ r ≤ R+ε

def grPathEq {X : Type} (K : Set (Finset X)) (x y : GrPoint X) (R : ℝ) : Prop :=
  grPathLe K x y R ∧ ∀ r, GrChain K x y r → R ≤ r

def grContractive {X : Type} (S A B : Set (Finset X)) : Prop :=
  grRealize S ⊆ grRealize B ∧
    ∀ x ∈ grRealize S, ∀ y ∈ grRealize S, ∀ R, grPathLe A x y R → grPathLe B x y R

def grRipsAdm (X : Type) [MetricSpace X] : Prop :=
   (∀ (x : X) r, {y | dist x y ≤ r}.Finite) ∧ (∀ x y : X, x ≠ y → 1 ≤ dist x y)

def claim_89 : Prop :=
  ∀ (X : Type) [MetricSpace X],
    (∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ x : X, ∀ s : Finset X,
      (∀ y ∈ s, dist x y ≤ r) → s.card ≤ N) →
    ∀ d : ℝ, 0 ≤ d →
     let K := grRF d (Set.univ : Set X)
     ∀ x ∈ grRealize K, ∀ y ∈ grRealize K, (∃ r, GrChain K x y r) →
       ∃ R : ℝ, 0 ≤ R ∧ ∃ γ : ℝ → GrPoint X, γ 0 = x ∧ γ 1 = y ∧
         (∀ t ∈ Set.Icc (0:ℝ) 1, γ t ∈ grRealize K) ∧
         ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, grPathEq K (γ s) (γ t) (|s-t| * R)

def claim_95 : Prop :=
  (∀ (X : Type) [MetricSpace X], grRipsAdm X → ∀ (C : Set X) (d : ℝ), 0 ≤ d →
    grContractive (grRF d C) (grRF d C) (grRF d Set.univ)) ∧
  (∀ (X : Type) [MetricSpace X], grRipsAdm X → ∀ (C S W : Set X), W ⊆ S →
    ∀ a b : ℝ, 1 ≤ a → a ≤ b →
    grContractive (grRF a C) (grRF a C) (grRel a b S) ∧
    grContractive (grRF b W) (grRF b W) (grRel a b S)) ∧
  (∃ (X : Type) (_m : MetricSpace X), grRipsAdm X ∧ ∃ S W : Set X, W ⊆ S ∧
    ∃ a b : ℝ, 1 ≤ a ∧ a ≤ b ∧ ¬ grContractive (grRF b W) (grRF b Set.univ) (grRel a b S))

lemma grRFMono {X : Type} [MetricSpace X] {C S : Set X} (h : C ⊆ S) (d : ℝ) :
    grRF d C ⊆ grRF d S := fun _ ht => ⟨ht.1,fun i hi => h (ht.2.1 i hi),ht.2.2⟩

lemma grRInc {X : Type} {C K : Set (Finset X)} (h : C ⊆ K) : grRealize C ⊆ grRealize K := by
  rintro _ ⟨t,ht,hx⟩
  exact ⟨t,h ht,hx⟩

lemma grRCon {X : Type} {C A B : Set (Finset X)} (h : C ⊆ A) (h' : A ⊆ B) :
    grContractive C A B := by
  refine ⟨grRInc (h.trans h'),?_⟩
  intro x hX y hY R hR ε hε
  obtain ⟨r,hr,hb⟩ := hR ε hε
  refine ⟨r,?_,hb⟩
  clear hb hY hR
  induction hr with
  | refl h => exact GrChain.refl (grRInc h' h)
  | step _ h hs ht ih => exact GrChain.step ih (h' h) hs ht

noncomputable def grRV {X : Type} (x : X) : GrPoint X :=
  ⟨Finsupp.single x 1,fun i => by rw [Finsupp.single_apply]; split <;> simp, by simp⟩

lemma grRVSupport {X : Type} (x : X) : (grRV x).w.support = {x} := by simp [grRV]

lemma grCIso {X : Type} {K : Set (Finset X)} {x y : GrPoint X} {r : ℝ} (g : X)
    (h : ∀ t ∈ K, g ∈ t → ∀ j ∈ t, j = g) (hc : GrChain K x y r) :
    g ∈ x.w.support → g ∈ y.w.support := by
  induction hc with
  | refl => exact id
  | @step y z t r _ ht hy hz ih =>
    intro hx
    have hs := h t ht (hy (ih hx))
    have hne : z.w.support.Nonempty := by
      by_contra! he
      have htot := z.total
      rw [he,Finset.sum_empty] at htot
      exact zero_ne_one htot
    obtain ⟨i,hi⟩ := hne
    exact (hs i (hz hi)) ▸ hi

theorem prove_claim_95 : claim_95 := by
  refine ⟨fun X _ _ C d _ => grRCon le_rfl (grRFMono (Set.subset_univ C) d),
   fun X _ _ C S W h a b _ _ =>
    ⟨grRCon le_rfl ((grRFMono (Set.subset_univ C) a).trans Set.subset_union_left),
      grRCon le_rfl ((grRFMono h b).trans Set.subset_union_right)⟩,?_⟩
  let X := ↥({0,2,4} : Set ℤ)
  let a : X := ⟨0,by simp⟩
  let b : X := ⟨2,by simp⟩
  let c : X := ⟨4,by simp⟩
  let S : Set X := {a,c}
  let K := grRel 1 2 S
  let L := grRF 2 (Set.univ : Set X)
  have ad : grRipsAdm X := by
    refine ⟨fun x r => Set.toFinite _,?_⟩
    intro x y h
    exact Int.pairwise_one_le_dist (fun e => h (Subtype.ext e))
  refine ⟨X,inferInstance,ad,S,S,le_rfl,1,2,le_rfl,by norm_num,?_⟩
  have hi : ∀ t ∈ K, a ∈ t → ∀ j ∈ t, j = a := by
    intro t ht ha j hj
    rcases ht with h|h
    · have hh := h.2.2 a ha j hj
      change dist (0:ℤ) j.val ≤ 1 at hh
      have hm : j.val ∈ ({0,2,4} : Set ℤ) := j.property
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
      rw [Int.dist_eq] at hh
      apply Subtype.ext
      change j.val = 0
      rcases hm with h|h|h
      · exact h
      · rw [h] at hh; norm_num at hh
      · rw [h] at hh; norm_num at hh
    · rcases h.2.1 j hj with e|e
      · exact e
      · have hz : j = c := e
        have hh := h.2.2 a ha j hj
        rw [hz] at hh
        change dist (0:ℤ) 4 ≤ 2 at hh
        norm_num [Int.dist_eq] at hh
  have hv : ∀ x ∈ S, grRV x ∈ grRealize (grRF 2 S) := by
    intro x hx
    exact ⟨{x},⟨by simp,by simpa,by simp⟩,by simp [grRVSupport]⟩
  have heq : ∀ x y : X, dist x y = |(x.val:ℝ) - y.val| := fun x y => Int.dist_eq _ _
  have hab : ({a,b} : Finset X) ∈ L := by
    refine ⟨by simp,by simp,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro x (rfl|rfl) y (rfl|rfl) <;> norm_num [heq,a,b]
  have hbc : ({b,c} : Finset X) ∈ L := by
    refine ⟨by simp,by simp,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro x (rfl|rfl) y (rfl|rfl) <;> norm_num [heq,b,c]
  have hp : GrChain L (grRV a) (grRV c) ((0 + grEuclidSeg (grRV a) (grRV b)) +
      grEuclidSeg (grRV b) (grRV c)) := by
    exact GrChain.step (GrChain.step (GrChain.refl ⟨_,hab,by simp [grRVSupport]⟩) hab
      (by simp [grRVSupport]) (by simp [grRVSupport])) hbc (by simp [grRVSupport]) (by simp [grRVSupport])
  intro h
  have hx := h.2 (grRV a) (hv a (by simp [S])) (grRV c) (hv c (by simp [S])) _
    (fun _ hε => ⟨_,hp,le_add_of_nonneg_right hε.le⟩) 1 one_pos
  obtain ⟨r,hr,_⟩ := hx
  have he := grCIso a hi hr (by simp [grRVSupport])
  rw [grRVSupport,Finset.mem_singleton] at he
  have ht : (0:ℤ) = 4 := congrArg Subtype.val he
  norm_num at ht

lemma grHyperAtOne {X : GrSpace} [Countable X.X] {o : X.X} (h : grHyper X o) :
    grClassAt X.d Set.univ 1 := by
  let B := fun (r : ℝ) => grLayers X o r 0 ∪ grLayers X o r 1
  refine GrLevel.decompose (Set.countable_singleton _) one_pos (fun _ => 0) B ?_ ?_
  · intro r hr
    refine ⟨zero_lt_one,?_⟩
    rintro W hw
    rw [Set.mem_singleton_iff] at hw
    subst W
    let U := grLayers X o r
    refine ⟨fun i => U (if i then 0 else 1),?_,?_,?_⟩
    · intro x
      refine ⟨fun _ => ?_,fun _ => Set.mem_univ _⟩
      let k := ⌊X.d x o / r⌋₊
      have hx : x ∈ grBand X o r k := ⟨(le_div_iff₀ hr).mp
        (Nat.floor_le (div_nonneg (X.pos _ _) hr.le)),(div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)⟩
      refine ⟨decide (k%2=0),grCluster X o r k x,⟨k,?_,x,hx,rfl⟩,hx,?_⟩
      · by_cases he : k%2=0 <;> simp [he] <;> omega
      · unfold grProd
        rw [X.self]
        linarith [hx.1]
    · intro i C hc
      refine ⟨C,?_,Equiv.refl _,fun x y => rfl⟩
      cases i with
      | true => exact Or.inl hc
      | false => exact Or.inr hc
    · intro i A ha D hd hne x hx y hy
      exact (grHyperLayers h r hr).2.2 (if i then 0 else 1) A ha D hd hne x hx y hy
  · intro r hr
    apply GrLevel.bounded
    · apply (Set.countable_range (fun p : ℕ × X.X => grCluster X o r p.1 p.2)).mono
      rintro C (⟨k,_,x,_,rfl⟩|⟨k,_,x,_,rfl⟩)
      · exact ⟨(k,x),rfl⟩
      · exact ⟨(k,x),rfl⟩
    · refine ⟨4*r,?_⟩
      intro C hc
      rcases hc with a|b
      · exact (grHyperLayers h r hr).2.1 0 C a
      · exact (grHyperLayers h r hr).2.1 1 C b

lemma grIntLevel : grClassAt grWalk Set.univ 1 := by
  let X := grAsSpace grWalk grWalkWord.1
  letI : Countable X.X := inferInstanceAs (Countable ℤ)
  apply grHyperAtOne (X:=X) (o:=(0:ℤ))
  intro a b c
  let x : ℤ := a
  let y : ℤ := b
  let z : ℤ := c
  change min ((grWalk x 0+grWalk y 0-grWalk x y)/2)
    ((grWalk y 0+grWalk z 0-grWalk y z)/2) ≤ (grWalk x 0+grWalk z 0-grWalk x z)/2
  simpa only [grWalk,Int.cast_zero,sub_zero] using grLineProd x y z

def grCoordBound {X I : Type} (f : I → X → ℤ) (A : Set (Set X)) (i : I) : Prop :=
  ∃ R : ℝ, ∀ W ∈ A, ∀ x ∈ W, ∀ y ∈ W, grWalk (f i x) (f i y) ≤ R

lemma grGridPull {X I : Type} [Countable X] {d : X → X → ℝ} (hd : ∀ x, d x x = 0)
    (f : I → X → ℤ)
    (hf : ∀ i : I, ∀ r : ℝ, 0 < r → ∃ s : ℝ, 0 < s ∧
      ∀ x y, s ≤ grWalk (f i x) (f i y) → r ≤ d x y) (S : Finset I)
    {b : Ordinal.{0}} {P : Set X → Prop} (hp : grHereditary P)
    (hbase : ∀ A : Set (Set X), A.Countable → (∀ W ∈ A, P W) →
      (∀ i ∈ S, grCoordBound f A i) → GrLevel d b A) :
    ∀ A : Set (Set X), A.Countable → (∀ W ∈ A, P W) → GrLevel d (b+S.card) A := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty =>
    intro A ha h
    simpa using hbase A ha h (by simp)
  | @insert i S hi ih =>
    intro A ha h
    rw [Finset.card_insert_of_notMem hi,Nat.cast_succ,← add_assoc]
    apply grPullLocal (P:=P) (f:=f i) (e:=grWalk) hd _ hp _ grIntLevel A ha h
    · exact fun W _ => ⟨Set.univ,rfl,fun x => ⟨f i x,Set.mem_univ _⟩,fun _ _ => rfl⟩
    · intro r hr
      obtain ⟨s,hs,hu⟩ := hf i r hr
      exact ⟨s,hs,fun _ _ x _ y _ => hu x y⟩
    · rintro B hb hu ⟨R,hR⟩
      let Q := fun W => P W ∧ ∀ x ∈ W, ∀ y ∈ W, grWalk (f i x) (f i y) ≤ R
      have hQ : grHereditary Q := fun U V h hV =>
        ⟨hp U V h hV.1,fun x hx y hy => hV.2 x (h hx) y (h hy)⟩
      refine ih hQ ?_ B hb (fun W hw => ⟨hu W hw,hR W hw⟩)
      intro D hD hw hh
      refine hbase D hD (fun W ht => (hw W ht).1) ?_
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ⟨R,fun W hW => (hw W hW).2⟩
      · exact hh j hj

def claim_6 : Prop :=
  ∀ n : ℕ, ∀ d : (Fin n → ℤ) → (Fin n → ℤ) → ℝ,
    grLeftDist ((· + ·) : (Fin n → ℤ) → _ → _) d → grClassAt d Set.univ n

theorem prove_claim_6 : claim_6 := by
  classical
  intro n d h
  let X := Fin n → ℤ
  let f := fun (i : Fin n) (x : X) => x i
  have he : ∀ x y, d x y = d 0 (y-x) := by
    intro x y
    rw [← h.2.2.2.2.1 (-x) x y]
    simp only [neg_add_cancel,sub_eq_neg_add]
  have hf : ∀ i : Fin n, ∀ r : ℝ, 0 < r → ∃ s : ℝ, 0 < s ∧
      ∀ x y, s ≤ grWalk (f i x) (f i y) → r ≤ d x y := by
    intro i r _
    obtain ⟨C,hC⟩ := ((h.2.2.2.2.2 0 r).image (fun x => |(x i : ℝ)|)).bddAbove
    refine ⟨max 0 C+1,by linarith [le_max_left (0:ℝ) C],?_⟩
    intro x y hh
    by_contra! ht
    rw [he] at ht
    have hb : |((y-x) i:ℝ)| ≤ C := hC (Set.mem_image_of_mem _
      (show y-x ∈ {z | d 0 z ≤ r} from ht.le))
    rw [Pi.sub_apply,Int.cast_sub,abs_sub_comm] at hb
    change max 0 C+1 ≤ |(x i:ℝ)-y i| at hh
    linarith [le_max_right (0:ℝ) C]
  have hbase : ∀ A : Set (Set X), A.Countable → (∀ _ ∈ A, True) →
      (∀ i ∈ (Finset.univ : Finset (Fin n)), grCoordBound f A i) → GrLevel d 0 A := by
    intro A ha _ hu
    have hs := fun i => hu i (Finset.mem_univ i)
    unfold grCoordBound at hs
    choose R hR using hs
    let L := fun i => Set.Icc ⌊-R i⌋ ⌈R i⌉
    haveI : ∀ i, Finite (L i) := fun i => Set.finite_Icc _ _
    obtain ⟨C,hC⟩ := (Set.finite_range (fun t : (i : Fin n) → ↥(L i) =>
      d 0 (fun i => (t i).val))).bddAbove
    refine GrLevel.bounded ha ⟨C,?_⟩
    intro W hw x hx y hy
    rw [he]
    have hL : ∀ i : Fin n, (y-x) i ∈ L i := by
      intro i
      have h' := hR i W hw y hy x hx
      have ht : |((y-x) i:ℝ)| ≤ R i := by simpa [grWalk,f] using h'
      obtain ⟨h1,h2⟩ := abs_le.mp ht
      exact ⟨by simpa using Int.floor_mono h1,by simpa using Int.ceil_mono h2⟩
    exact hC ⟨(fun i => ⟨(y-x) i,hL i⟩),rfl⟩
  have hu := grGridPull (P:=fun _ => True) (fun x => (h.2.1 x x).mpr rfl) f hf
    Finset.univ (fun _ _ _ _ => trivial) hbase {Set.univ} (Set.countable_singleton _) (fun _ _ => trivial)
  simpa [grClassAt,X] using hu

abbrev RrFam (X : Type) := Set (Set X)

def rrBound {X : Type} [MetricSpace X] (A : RrFam X) : Prop :=
  ∃ R : ℝ, ∀ W ∈ A, ∀ x ∈ W, ∀ y ∈ W, dist x y ≤ R

def rrStep {X : Type} [MetricSpace X] (r : ℝ) (n : ℕ) (A B : RrFam X) : Prop :=
  ∀ W ∈ A, ∃ C : Fin (n+1) → RrFam X,
    (∀ x, x ∈ W ↔ ∃ i, ∃ U ∈ C i, x ∈ U) ∧
    (∀ i, C i ⊆ B) ∧
    (∀ i, ∀ U ∈ C i, ∀ V ∈ C i, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, r ≤ dist x y)

inductive RrLevel {X : Type} [MetricSpace X] (w : Bool) : Ordinal.{0} → RrFam X → Prop
  | bounded {A : RrFam X} : rrBound A → RrLevel w 0 A
  | split {A : RrFam X} {a : Ordinal.{0}} : 0 < a → ∀ n : ℕ, (w = true ∨ n = 1) →
      ∀ (β : ℝ → Ordinal.{0}) (C : ℝ → RrFam X),
        (∀ r : ℝ, 0 < r → β r < a ∧ (C r).Countable ∧ rrStep r n A (C r)) →
        (∀ r : ℝ, 0 < r → RrLevel w (β r) (C r)) → RrLevel w a A

def rrFDC {X : Type} [MetricSpace X] (w : Bool) (A : RrFam X) : Prop :=
  ∃ a, RrLevel w a A

lemma rrDec {X : Type} [MetricSpace X] {A : RrFam X} {w : Bool}
    {a : Ordinal.{0}} (hp : 0 < a) {n : ℕ} (hn : w = true ∨ n = 1)
    (h : ∀ r : ℝ, 0 < r → ∃ b < a, ∃ C : RrFam X, C.Countable ∧ rrStep r n A C ∧
      RrLevel w b C) : RrLevel w a A := by
  classical
  choose! β hb C hc hs hl using h
  exact .split hp n hn β C (fun r hr => ⟨hb r hr,hc r hr,hs r hr⟩) hl

def rrSub {X : Type} (A B : RrFam X) : Prop := ∀ W ∈ A, ∃ V ∈ B, W ⊆ V

structure RrMap (X Y : Type) where
  src : Set X
  tgt : Set Y
  fn : src → tgt

def rrMaps {X Y : Type} (A : RrFam X) (B : RrFam Y) (F : Set (RrMap X Y)) : Prop :=
  (∀ f ∈ F, f.src ∈ A ∧ f.tgt ∈ B) ∧ ∀ W ∈ A, ∃ f ∈ F, f.src = W

def rrPre {X Y : Type} (f : RrMap X Y) (V : Set Y) : Set X :=
  {x | ∃ hx : x ∈ f.src, (f.fn ⟨x,hx⟩).val ∈ V}

def rrPull {X Y : Type} (F : Set (RrMap X Y)) (B : RrFam Y) : RrFam X :=
  {W | ∃ f ∈ F, ∃ V ∈ B, W = rrPre f V}

def rrCtrl (ρ : ℝ → ℝ) : Prop := Monotone ρ ∧ ∀ r, 0 ≤ r → 0 ≤ ρ r
def rrExp {X Y : Type} [MetricSpace X] [MetricSpace Y] (F : Set (RrMap X Y)) : Prop :=
  ∃ ρ : ℝ → ℝ, rrCtrl ρ ∧ ∀ f ∈ F, ∀ x y : f.src,
      dist (f.fn x).val (f.fn y).val ≤ ρ (dist x.val y.val)

def rrEmb {X Y : Type} [MetricSpace X] [MetricSpace Y] (F : Set (RrMap X Y)) : Prop :=
  rrExp F ∧ ∃ δ : ℝ → ℝ, rrCtrl δ ∧ (∀ r, ∃ s, 0 ≤ s ∧ r < δ s) ∧
    ∀ f ∈ F, ∀ x y : f.src, δ (dist x.val y.val) ≤ dist (f.fn x).val (f.fn y).val

lemma rrPullCount {X Y : Type} {F : Set (RrMap X Y)} {B : RrFam Y}
    (hf : F.Countable) (hb : B.Countable) : (rrPull F B).Countable := by
  apply ((hf.prod hb).image (fun z => rrPre z.1 z.2)).mono
  rintro _ ⟨f,hf,V,hV,rfl⟩
  exact ⟨(f,V),⟨hf,hV⟩,rfl⟩

lemma rrLevSub {X : Type} [MetricSpace X] {A B : RrFam X} {w : Bool} {a : Ordinal.{0}}
    (ha : RrLevel w a A) (h : B ⊆ A) : RrLevel w a B := by
  cases ha with
  | bounded hA =>
    obtain ⟨R,hR⟩ := hA
    exact .bounded ⟨R,fun W hw => hR W (h hw)⟩
  | split hp n hn β C hs hc =>
    exact .split hp n hn β C (fun r hr =>
      ⟨(hs r hr).1,(hs r hr).2.1,fun W hw => (hs r hr).2.2 W (h hw)⟩) hc

lemma rrTops {X : Type} [MetricSpace X] {A B : RrFam X} {n : ℕ} {r : ℝ}
    (h : rrStep r n A B) : ∃ C : RrFam X, C ⊆ B ∧ rrSub C A ∧ rrStep r n A C := by
  let C := {U | U ∈ B ∧ ∃ W ∈ A, U ⊆ W}
  refine ⟨C,fun _ ha => ha.1,fun _ ha => ha.2,fun W hw => ?_⟩
  obtain ⟨T,hT,hC,hS⟩ := h W hw
  exact ⟨T,hT,fun i U hu => ⟨hC i hu,W,hw,fun x hx => (hT x).mpr ⟨i,U,hu,hx⟩⟩,hS⟩

lemma rrPullStep {X Y : Type} [MetricSpace X] [MetricSpace Y] {F : Set (RrMap X Y)}
    {A B : RrFam Y} {n : ℕ} {r s : ℝ} (h : rrStep s n A B)
    (hf : ∀ f ∈ F, ∀ x y : f.src, s ≤ dist (f.fn x).val (f.fn y).val → r ≤ dist x.val y.val) :
    rrStep r n (rrPull F A) (rrPull F B) := by
  rintro _ ⟨f,hf',W,hW,rfl⟩
  obtain ⟨C,hC,hB,hS⟩ := h W hW
  refine ⟨fun i => rrPre f '' C i,?_,?_,?_⟩
  · intro x
    constructor
    · rintro ⟨hx,h⟩
      obtain ⟨i,U,hu,hx'⟩ := (hC _).mp h
      exact ⟨i,_,⟨U,hu,rfl⟩,hx,hx'⟩
    · rintro ⟨i,_,⟨U,hu,rfl⟩,hx,hx'⟩
      exact ⟨hx,(hC _).mpr ⟨i,U,hu,hx'⟩⟩
  · rintro i _ ⟨U,hU,rfl⟩
    exact ⟨f,hf',U,hB i hU,rfl⟩
  · rintro i _ ⟨U,hU,rfl⟩ _ ⟨V,hV,rfl⟩ ne x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
    exact hf f hf' ⟨x,hx⟩ ⟨y,hy⟩
      (hS i _ hU _ hV (fun h => ne (congrArg (rrPre f) h)) _ hx' _ hy')

lemma rrSelect {X Y : Type} {A : RrFam X} {B : RrFam Y} {F : Set (RrMap X Y)}
    (ha : A.Countable) (h : rrMaps A B F) :
    ∃ G : Set (RrMap X Y), G ⊆ F ∧ G.Countable ∧ rrMaps A B G ∧ A ⊆ rrPull G B := by
  classical
  haveI : Countable ↥A := ha
  let g : A → RrMap X Y := fun W => (h.2 W W.property).choose
  have hg : ∀ W, g W ∈ F ∧ (g W).src = W.val := fun W => (h.2 W W.property).choose_spec
  refine ⟨Set.range g,?_,Set.countable_range _,?_,?_⟩
  · rintro _ ⟨W,rfl⟩
    exact (hg _).1
  · constructor
    · rintro _ ⟨W,rfl⟩
      exact h.1 _ (hg W).1
    · intro W hw
      exact ⟨g ⟨W,hw⟩,⟨_,rfl⟩,(hg ⟨W,hw⟩).2⟩
  · intro W hw
    let V : ↥A := ⟨W,hw⟩
    let f := g V
    refine ⟨f,⟨V,rfl⟩,f.tgt,(h.1 _ (hg V).1).2,?_⟩
    have he : W = f.src := (hg V).2.symm
    ext x
    exact ⟨fun hx => ⟨he ▸ hx,(f.fn _).property⟩, fun hx => he.symm ▸ hx.choose⟩

lemma rrRaise {X : Type} [MetricSpace X] {A : RrFam X} {w : Bool} {a b : Ordinal.{0}}
    (ha : A.Countable) (hab : a < b) (h : RrLevel w a A) : RrLevel w b A := by
  apply rrDec ((show 0 ≤ a from zero_le).trans_lt hab) (n:=1) (Or.inr rfl)
  intro r _
  refine ⟨a,hab,A,ha,?_,h⟩
  intro W hw
  refine ⟨fun _ => {W},?_,fun _ => Set.singleton_subset_iff.mpr hw,?_⟩
  · exact fun x => ⟨fun hx => ⟨0,W,rfl,hx⟩,
      by rintro ⟨_,_,hU,hx⟩; rwa [Set.mem_singleton_iff.mp hU] at hx⟩
  · intro i U hU V hV ne
    exact (ne ((Set.mem_singleton_iff.mp hU).trans (Set.mem_singleton_iff.mp hV).symm)).elim

lemma rrLift {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {F : Set (RrMap X Y)} {A : RrFam X} {B : RrFam Y} {a b : Ordinal.{0}} {w : Bool}
    (ha : A.Countable) (hb : B.Countable) (hm : rrMaps A B F)
    (hf : rrExp F) (ht : RrLevel w a B)
    (hbase : ∀ C : RrFam Y, C.Countable → rrSub C B → rrBound C → RrLevel w b (rrPull F C)) :
    RrLevel w (b+a) A := by
  classical
  obtain ⟨G,hG,hc,hg,hu⟩ := rrSelect ha hm
  obtain ⟨ρ,hρ,he⟩ := hf
  have hh : ∀ (a : Ordinal.{0}) (T : RrFam Y), RrLevel w a T →
      ∀ C, C ⊆ T → C.Countable → rrSub C B → RrLevel w (b+a) (rrPull G C) := by
    intro α T h
    induction h with
    | bounded h =>
      intro C hs hC hs'
      rw [add_zero]
      obtain ⟨R,hR⟩ := h
      apply rrLevSub (hbase C hC hs' ⟨R,fun W hw => hR W (hs hw)⟩)
      rintro _ ⟨f,hf,V,hV,rfl⟩
      exact ⟨f,hG hf,V,hV,rfl⟩
    | @split T α hα n hn β H hs _ ih =>
      intro C hCT hC hCB
      apply rrDec (lt_of_le_of_lt (show 0 ≤ b from zero_le) (lt_add_of_pos_right _ hα)) hn
      intro r hr
      let s := max 0 (ρ r) + 1
      have hsp : 0 < s := (le_max_left ..).trans_lt (lt_add_one _)
      obtain ⟨hβ,hH,hstep⟩ := hs s hsp
      have h' : rrStep s n C (H s) := fun W hw => hstep W (hCT hw)
      obtain ⟨D,hD,hd,ht⟩ := rrTops h'
      have hd' : rrSub D B := by
        intro U hU
        obtain ⟨V,hV,hh⟩ := hd U hU
        obtain ⟨W,hW,hv⟩ := hCB V hV
        exact ⟨W,hW,hh.trans hv⟩
      refine ⟨b+β s,add_lt_add_right hβ b,rrPull G D,rrPullCount hc (hH.mono hD),
        rrPullStep ht ?_,ih s hsp D hD (hH.mono hD) hd'⟩
      intro f hf x y hy
      by_contra! hh
      have hle := hy.trans ((he f (hG hf) x y).trans (hρ.1 hh.le))
      exact (not_le_of_gt ((le_max_right (0:ℝ) (ρ r)).trans_lt (lt_add_one _))) hle
  exact rrLevSub (hh a B ht B le_rfl hb (fun W hw => ⟨W,hw,le_rfl⟩)) hu

def claim_13 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (A : RrFam X) (B : RrFam Y),
   A.Countable → B.Countable → ∀ F, rrMaps A B F → rrExp F →
    ∀ w, rrFDC w B →
     (∀ C, C.Countable → rrSub C B → rrBound C → rrFDC w (rrPull F C)) → rrFDC w A

theorem prove_claim_13 : claim_13 := by
  classical
  rintro X Y _ _ A B ha hb F hm hf w ⟨a,ht⟩ h
  unfold rrFDC at h
  choose! β hh using h
  let b := (⨆ C, β C)+1
  obtain ⟨G,hG,hc,hg,hu⟩ := rrSelect ha hm
  obtain ⟨ρ,hρ,hExp⟩ := hf
  refine ⟨b+a,rrLift ha hb hg ⟨ρ,hρ,fun f h => hExp f (hG h)⟩ ht ?_⟩
  intro C hC hs hB
  apply rrRaise (rrPullCount hc hC)
    (lt_of_le_of_lt (Ordinal.le_iSup β C) (lt_add_of_pos_right _ one_pos))
  apply rrLevSub (hh C hC hs hB)
  rintro _ ⟨f,hf,V,hV,rfl⟩
  exact ⟨f,hG hf,V,hV,rfl⟩

def rrHasEmb {X Y : Type} [MetricSpace X] [MetricSpace Y] (A : RrFam X) (B : RrFam Y) : Prop :=
  ∃ F, rrMaps A B F ∧ rrEmb F

/- p.10 equation (3.3) literally repeats gf in the two slots:
   d(x,gf(x)) ≤ C and d(y,gf(y)) ≤ C. For f : X → Y, g : Y → X,
   the second gf(y) is not a term in Y. Keep this display separately on a
   common domain, where both occurrences can be evaluated without a cast.
   No common-domain hypothesis is imposed on the metric families. -/
def rrLiteral33 {X : Type} [MetricSpace X] (c : ℝ) (f g : X → X) :=
  ∀ x y : X, dist x (g (f x)) ≤ c ∧ dist y (g (f y)) ≤ c
lemma rrLiteral33Iff3336 {X : Type} [MetricSpace X] (c : ℝ) (f g : X → X) :
    rrLiteral33 c f g ↔ ∀ x, dist x (g (f x)) ≤ c :=
  ⟨fun h x => (h x x).1,fun h x y => ⟨h x,h y⟩⟩
/- The family-level sentence following (3.3) explicitly names *both*
   composites. Use that sentence for the family relation. On Y the typed
   composite is f ∘ g, a different expression from the displayed gf(y). -/
def rrFamilyComposites {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (c : ℝ) (f : RrMap X Y) (g : RrMap Y X) : Prop :=
  g.src = f.tgt ∧ g.tgt = f.src ∧
   (∀ x : f.src, ∃ h, dist x.val (g.fn ⟨(f.fn x).val,h⟩).val ≤ c) ∧
   (∀ y : g.src, ∃ h, dist y.val (f.fn ⟨(g.fn y).val,h⟩).val ≤ c)

def rrPairedFamilies {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (A : RrFam X) (B : RrFam Y)
    (close : ℝ → RrMap X Y → RrMap Y X → Prop) : Prop :=
  ∃ F G, rrMaps A B F ∧ rrEmb F ∧ rrMaps B A G ∧ rrEmb G ∧
    ∃ c : ℝ, 0 < c ∧ (∀ f ∈ F, ∃ g ∈ G, close c f g) ∧ (∀ g ∈ G, ∃ f ∈ F, close c f g)

def rrEquivalent {X Y : Type} [MetricSpace X] [MetricSpace Y] (A : RrFam X) (B : RrFam Y) : Prop :=
  rrPairedFamilies A B rrFamilyComposites

/- Coarse Invariance 3.1.3, first sentence and item (1).
   The literal scope obstruction in item (2) is recorded independently. -/
def claim_12 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (A : RrFam X) (B : RrFam Y),
    A.Countable → B.Countable → ∀ w,
     (rrHasEmb A B → rrFDC w B → rrFDC w A) ∧
     (∀ C : RrFam Y, C.Countable → rrSub C B → rrFDC w B → rrFDC w C)

lemma rrBoundPre {X Y : Type} [MetricSpace X] [MetricSpace Y] {F : Set (RrMap X Y)}
    (h : rrEmb F) {C : RrFam Y} (hc : rrBound C) : rrBound (rrPull F C) := by
  obtain ⟨_,δ,hδ,hp,he⟩ := h
  obtain ⟨r,hr⟩ := hc
  obtain ⟨s,_,hs⟩ := hp r
  refine ⟨s,?_⟩
  rintro _ ⟨f,hf,W,hw,rfl⟩ x ⟨hx,h1⟩ y ⟨hy,h2⟩
  by_contra! hh
  exact hs.not_ge ((hδ.1 hh.le).trans ((he f hf ⟨x,hx⟩ ⟨y,hy⟩).trans (hr W hw _ h1 _ h2)))

lemma rrIncl {X : Type} [MetricSpace X] {A B : RrFam X} (h : rrSub A B) : rrHasEmb A B := by
  let F : Set (RrMap X X) := {f | f.src ∈ A ∧ f.tgt ∈ B ∧ ∀ x : f.src, (f.fn x).val = x.val}
  have hid : rrCtrl id := ⟨monotone_id,fun _ h => h⟩
  refine ⟨F,⟨fun f hf => ⟨hf.1,hf.2.1⟩,?_⟩,⟨id,hid,?_⟩,id,hid,?_,?_⟩
  · intro W hw
    obtain ⟨V,hV,hWV⟩ := h W hw
    exact ⟨⟨W,V,fun x => ⟨x.val,hWV x.property⟩⟩,⟨hw,hV,fun _ => rfl⟩,rfl⟩
  · intro f hf x y
    rw [hf.2.2 x,hf.2.2 y,id_eq]
  · intro r
    exact ⟨max 0 r + 1,(le_max_left ..).trans (le_add_of_nonneg_right zero_le_one),
      (le_max_right ..).trans_lt (lt_add_one _)⟩
  · intro f hf x y
    rw [hf.2.2 x,hf.2.2 y,id_eq]

lemma rrInvariance {X Y : Type} [MetricSpace X] [MetricSpace Y] {A : RrFam X} {B : RrFam Y}
    (ha : A.Countable) (hb : B.Countable) (he : rrHasEmb A B) {w : Bool} :
    rrFDC w B → rrFDC w A := by
  obtain ⟨F,hF,h⟩ := he
  exact fun hB => prove_claim_13 X Y A B ha hb F hF h.1 w hB
    (fun _ _ _ hC => ⟨0,.bounded (rrBoundPre h hC)⟩)

/- Independently of the disputed display, any constraint imposed on
   paired inverses leaves the two required family coarse embeddings. -/
theorem rrInvarianceForEveryCloseness {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {A : RrFam X} {B : RrFam Y} (ha : A.Countable) (hb : B.Countable) (w : Bool)
    (close : ℝ → RrMap X Y → RrMap Y X → Prop) (h : rrPairedFamilies A B close) :
    rrFDC w A ↔ rrFDC w B := by
  obtain ⟨F,G,hF,hf,hG,hg,_⟩ := h
  exact ⟨rrInvariance hb ha ⟨G,hG,hg⟩,rrInvariance ha hb ⟨F,hF,hf⟩⟩

theorem prove_claim_12 : claim_12 := by
  intro X Y _ _ A B ha hb w
  exact ⟨fun he => rrInvariance ha hb he, fun C hc hs => rrInvariance hc hb (rrIncl hs)⟩

theorem rrFirstEquivalent3336 : Equivalence rrFirstCE3336 := by
  have h : rrFirstCE3336 = grCE := funext fun S => funext fun T => propext (rrFirstIff3336 S T)
  rw [h]
  exact prove_claim_79

def rrDepth {X : Type} [MetricSpace X] : ℕ → RrFam X → Prop
  | 0, A => rrBound A
  | n+1, A => rrBound A ∨ ∀ r : ℝ, 0 < r → ∃ C : RrFam X, C.Countable ∧ rrStep r 1 A C ∧ rrDepth n C

def claim_14 : Prop :=
  (∀ (X : Type) [MetricSpace X] (A : RrFam X), A.Countable → ∀ n : ℕ,
    RrLevel false n A ↔ rrDepth n A) ∧
  (∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (A : RrFam X) (B : RrFam Y),
    A.Countable → B.Countable → ∀ F, rrMaps A B F → rrExp F → ∀ n m : ℕ, RrLevel false n B →
     (∀ C : RrFam Y, C.Countable → rrSub C B → rrBound C → RrLevel false m (rrPull F C)) →
        RrLevel false (↑(n+m) : Ordinal.{0}) A)

lemma rrRankStep {X : Type} [MetricSpace X] {A : RrFam X} {n : ℕ} (hn : RrLevel false (n+1) A) :
    ∀ r : ℝ, 0 < r → ∃ C : RrFam X, C.Countable ∧ rrStep r 1 A C ∧ RrLevel false n C := by
  intro r hr
  generalize he : (n:Ordinal.{0})+1 = a at hn
  cases hn with
  | bounded _ =>
    have hp : (0:Ordinal.{0}) < n+1 := lt_of_le_of_lt zero_le (lt_add_one _)
    exact (hp.ne he.symm).elim
  | split _ k hk β C hs hl =>
    obtain ⟨hβ,hc,hh⟩ := hs r hr
    rw [← he] at hβ
    have hle : β r ≤ n := (Order.lt_succ_iff).mp hβ
    have h1 : k = 1 := hk.resolve_left (by decide)
    subst k
    refine ⟨C r,hc,hh,?_⟩
    rcases hle.eq_or_lt with e|h
    · rw [← e]; exact hl r hr
    · exact rrRaise hc h (hl r hr)

theorem prove_claim_14 : claim_14 := by
  constructor
  · intro X _ A ha n
    induction n generalizing A with
    | zero =>
      rw [Nat.cast_zero]
      constructor
      · intro h
        cases h with
        | bounded h => exact h
        | split he => exact (lt_irrefl _ he).elim
      · exact fun h => .bounded h
    | succ n ih =>
      rw [Nat.cast_succ,rrDepth]
      constructor
      · intro h
        right
        intro r hr
        obtain ⟨C,hc,hs,ht⟩ := rrRankStep h r hr
        exact ⟨C,hc,hs,(ih C hc).mp ht⟩
      · rintro (h|h)
        · exact rrRaise ha (lt_of_le_of_lt zero_le (lt_add_one _)) (.bounded h)
        · refine rrDec (lt_of_le_of_lt zero_le (lt_add_one _)) (n:=1) (Or.inr rfl) ?_
          intro r hr
          obtain ⟨C,hc,hs,ht⟩ := h r hr
          exact ⟨n,lt_add_one _,C,hc,hs,(ih C hc).mpr ht⟩
  · intro X Y _ _ A B ha hb F hm hf n m h h'
    rw [Nat.add_comm,Nat.cast_add]
    exact rrLift ha hb hm hf h h'

def claim_15 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (A : RrFam X) (B : RrFam Y),
    A.Countable → B.Countable → ∀ F, rrMaps A B F → rrExp F → (∃ n : ℕ, RrLevel false n B) →
     (∀ C : RrFam Y, C.Countable → rrSub C B → rrBound C → ∃ m : ℕ, RrLevel false m (rrPull F C)) →
       ∃ n : ℕ, RrLevel false (Ordinal.omega0+n) A

theorem prove_claim_15 : claim_15 := by
  rintro X Y _ _ A B ha hb F hm ⟨ρ,hρ,hExp⟩ ⟨n,hn⟩ h
  obtain ⟨G,hG,hc,hg,_⟩ := rrSelect ha hm
  refine ⟨n,rrLift ha hb hg ⟨ρ,hρ,fun f h => hExp f (hG h)⟩ hn ?_⟩
  intro C hC hs hB
  obtain ⟨m,ht⟩ := h C hC hs hB
  apply rrRaise (rrPullCount hc hC) (Ordinal.natCast_lt_omega0 m)
  apply rrLevSub ht
  rintro _ ⟨f,hf,V,hV,rfl⟩
  exact ⟨f,hG hf,V,hV,rfl⟩

lemma rrPad {X : Type} [MetricSpace X] {A B : RrFam X} {m n : ℕ} {r : ℝ}
    (h : rrStep r m A B) (hm : m ≤ n) : rrStep r n A B := by
  intro W hw
  obtain ⟨C,hc,hs,hd⟩ := h W hw
  let D := fun i : Fin (n+1) => if hi : i.val < m+1 then C ⟨i.val,hi⟩ else ∅
  refine ⟨D,?_,?_,?_⟩
  · intro x
    rw [hc]
    constructor
    · rintro ⟨i,U,hu,hx⟩
      exact ⟨⟨i.val,by omega⟩,U,by simpa only [D,dif_pos i.isLt] using hu,hx⟩
    · rintro ⟨i,U,hu,hx⟩
      unfold D at hu
      split at hu
      · exact ⟨_,U,hu,hx⟩
      · exact (Set.notMem_empty _ hu).elim
  · intro i
    unfold D
    split
    · exact hs _
    · exact Set.empty_subset _
  · intro i
    unfold D
    split
    · exact hd _
    · simp

lemma rrLevelMono {X : Type} [MetricSpace X] {A : RrFam X} {w : Bool}
    {a b : Ordinal.{0}} (ha : A.Countable) (hab : a ≤ b)
    (h : RrLevel w a A) : RrLevel w b A := by
  rcases hab.eq_or_lt with rfl|hlt
  · exact h
  · exact rrRaise ha hlt h

lemma rrLevelUnion {X : Type} [MetricSpace X] {w : Bool} (α : Ordinal.{0}) :
    ∀ A B : RrFam X, RrLevel w α A → RrLevel w α B → RrLevel w α (A ∪ B) := by
  induction α using WellFoundedLT.induction with
  | ind a ih =>
    intro A B ha hb
    cases ha with
    | bounded hA =>
      cases hb with
      | bounded hB =>
        obtain ⟨R,hR⟩ := hA
        obtain ⟨S,hS⟩ := hB
        refine RrLevel.bounded ⟨max R S,?_⟩
        rintro U (hu|hu) x hx y hy
        · exact (hR _ hu x hx y hy).trans (le_max_left ..)
        · exact (hS _ hu x hx y hy).trans (le_max_right ..)
      | split hh => exact (lt_irrefl _ hh).elim
    | split hp n hn β C hc _hc =>
      cases hb with
      | bounded => exact (lt_irrefl _ hp).elim
      | split _ m hm γ D hd _hd =>
        have hk : w = true ∨ max n m = 1 := by
          rcases hn with h|h
          · exact Or.inl h
          rcases hm with h'|h'
          · exact Or.inl h'
          exact Or.inr (by simp [h,h'])
        apply rrDec hp hk
        intro r hr
        obtain ⟨hβ,hC,h1⟩ := hc r hr
        obtain ⟨hγ,hD,h2⟩ := hd r hr
        have hlt := max_lt hβ hγ
        have ht := ih _ hlt (C r) (D r)
          (rrLevelMono hC (le_max_left ..) (_hc r hr)) (rrLevelMono hD (le_max_right ..) (_hd r hr))
        refine ⟨_,hlt,_,hC.union hD,?_,ht⟩
        rintro W (hW|hW)
        · obtain ⟨F,hF,hS,hs⟩ := rrPad h1 (le_max_left n m) W hW
          exact ⟨F,hF,fun i => (hS i).trans Set.subset_union_left,hs⟩
        · obtain ⟨F,hF,hS,hs⟩ := rrPad h2 (le_max_right n m) W hW
          exact ⟨F,hF,fun i => (hS i).trans Set.subset_union_right,hs⟩

lemma rrFamUnion {X : Type} [MetricSpace X] {A B : RrFam X} {w : Bool}
    (ha : A.Countable) (hb : B.Countable) (hA : rrFDC w A) (hB : rrFDC w B) :
    rrFDC w (A ∪ B) := by
  obtain ⟨a,ha'⟩ := hA
  obtain ⟨b,hb'⟩ := hB
  exact ⟨max a b,rrLevelUnion _ A B (rrLevelMono ha (le_max_left ..) ha')
    (rrLevelMono hb (le_max_right ..) hb')⟩

lemma rrTakeStep {X : Type} [MetricSpace X] {S : Set X} {w : Bool}
    (h : ∀ r : ℝ, 0 < r → ∃ C : RrFam X, C.Countable ∧ rrStep r 1 {S} C ∧ rrFDC w C) :
    rrFDC w {S} := by
  classical
  unfold rrFDC at h
  choose! F hc hs β ht using h
  let b := (⨆ r, β r) + 1
  refine ⟨b,rrDec (lt_of_le_of_lt zero_le (lt_add_of_pos_right _ one_pos)) (n:=1) (Or.inr rfl) ?_⟩
  exact fun r hr => ⟨β r,(Ordinal.le_iSup β r).trans_lt (lt_add_of_pos_right _ one_pos),
    F r,hc r hr,hs r hr,ht r hr⟩

lemma rrBinary {X : Type} [MetricSpace X] (A B : RrFam X) (S : Set X) {r : ℝ}
    (h : ∀ x, x ∈ S ↔ (∃ U ∈ A, x ∈ U) ∨ (∃ U ∈ B, x ∈ U))
    (hA : ∀ U ∈ A, ∀ V ∈ A, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, r ≤ dist x y)
    (hB : ∀ U ∈ B, ∀ V ∈ B, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, r ≤ dist x y) :
    rrStep r 1 {S} (A ∪ B) := by
  intro W hw
  rw [Set.mem_singleton_iff.mp hw]
  refine ⟨fun i => if i=0 then A else B,?_,?_,?_⟩
  · intro x
    rw [h]
    constructor
    · rintro (⟨U,hU,hx⟩|⟨U,hU,hx⟩)
      · exact ⟨0,U,by simpa,hx⟩
      · exact ⟨1,U,by simpa,hx⟩
    · rintro ⟨i,U,hU,hx⟩
      dsimp only at hU
      split at hU
      · exact Or.inl ⟨U,hU,hx⟩
      · exact Or.inr ⟨U,hU,hx⟩
  · intro i; dsimp only; split
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  · intro i; dsimp only; split
    · exact hA
    · exact hB

def claim_16 : Prop :=
  ∀ (X : Type) [MetricSpace X] (A : RrFam X), A.Finite → ⋃₀ A = Set.univ →
    ∀ w, rrFDC w A → rrFDC w {(Set.univ : Set X)}

lemma rrSingleton {X : Type} [MetricSpace X] (S : Set X) (r : ℝ) :
    ∀ U ∈ ({S} : RrFam X), ∀ V ∈ ({S} : RrFam X), U ≠ V → ∀ x ∈ U, ∀ y ∈ V, r ≤ dist x y := by
  intro U hu V hv ne
  exact (ne ((Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm)).elim

theorem prove_claim_16 : claim_16 := by
  intro X _ A ha he w h
  rw [← he]
  clear he
  induction A,ha using Set.Finite.induction_on with
  | empty =>
    rw [Set.sUnion_empty]
    refine ⟨0,.bounded ⟨0,?_⟩⟩
    simp
  | @insert S A hn ha ih =>
    obtain ⟨a,h⟩ := h
    have hs : rrFDC w {S} := ⟨a,rrLevSub h (Set.singleton_subset_iff.mpr (Set.mem_insert ..))⟩
    have ht := ih ⟨a,rrLevSub h (Set.subset_insert ..)⟩
    rw [Set.sUnion_insert]
    apply rrTakeStep
    intro r hr
    refine ⟨_,(Set.countable_singleton S).union (Set.countable_singleton (⋃₀ A)),
      rrBinary _ _ _ ?_ (rrSingleton _ _) (rrSingleton _ _),
      rrFamUnion (Set.countable_singleton _) (Set.countable_singleton _) hs ht⟩
    simp

def claim_17 : Prop :=
  ∀ (X I : Type) [MetricSpace X] (U : I → Set X), (Set.range U).Countable →
    (⋃ i, U i) = Set.univ → ∀ w, rrFDC w (Set.range U) →
    (∀ r : ℝ, 0 < r → ∃ Y : Set X, rrFDC w {Y} ∧
      (∀ i j, i ≠ j → ∀ x ∈ U i \ Y, ∀ y ∈ U j \ Y, r ≤ dist x y)) →
    rrFDC w {(Set.univ : Set X)}

theorem prove_claim_17 : claim_17 := by
  classical
  intro X I _ U hu he w h hY
  apply rrTakeStep
  intro r hr
  obtain ⟨Y,hy,hs⟩ := hY r hr
  let A := (fun W => W \ Y) '' Set.range U
  have ha : A.Countable := hu.image _
  have hsub : rrSub A (Set.range U) := by
    rintro _ ⟨W,hW,rfl⟩
    exact ⟨W,hW,Set.diff_subset⟩
  have hA := rrInvariance ha hu (rrIncl hsub) h
  refine ⟨_,(Set.countable_singleton Y).union ha,rrBinary {Y} A Set.univ ?_ (rrSingleton Y _) ?_,
    rrFamUnion (Set.countable_singleton _) ha hy hA⟩
  · intro x
    refine ⟨fun _ => ?_,fun _ => Set.mem_univ _⟩
    by_cases hx : x ∈ Y
    · exact Or.inl ⟨_,rfl,hx⟩
    have hx' : x ∈ ⋃ i, U i := he.symm ▸ Set.mem_univ x
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx'
    exact Or.inr ⟨_,⟨U i,⟨i,rfl⟩,rfl⟩,hi,hx⟩
  · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩ _ ⟨_,⟨j,rfl⟩,rfl⟩ ne
    exact hs i j (by rintro rfl; exact ne rfl)

def grRank (G : Type) [Group G] (a : Ordinal.{0}) : Prop :=
  ∃ l : G → ℝ, grLength l ∧ grClassAt (grLD l) Set.univ a

lemma grChangeAt {G : Type} [Group G] [Countable G] {a : Ordinal.{0}} (h : grRank G a)
    {l : G → ℝ} (hl : grLength l) : grClassAt (grLD l) Set.univ a := by
  rcases h with ⟨k,hk,ha⟩
  have hd : ∀ g, grLD l g g = 0 := by intro g; simp [grLD,hl.1.2.1]
  rw [← zero_add a]
  refine grPull (f:=id) (e:=grLD k) (P:=fun _ => True) hd (grLengthSep hl k)
    (fun _ _ _ _ => trivial) ?_ ha _ (Set.countable_singleton _) (fun _ _ => trivial)
    (fun W _ => grRealizeId _ W)
  rintro A hA _ ⟨R,hR⟩
  obtain ⟨b,hb⟩ := ((hk.2.2 R).image l).bddAbove
  exact GrLevel.bounded hA ⟨b,fun W hw x hx y hy => hb ⟨x⁻¹*y,hR W hw x hx y hy,rfl⟩⟩

lemma grNearAt {G : Type} [Group G] [Countable G] {l : G → ℝ} (hl : grLength l)
    (H : Subgroup G) {a : Ordinal.{0}} (hH : grRank H a) (A : Set G)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ A, ∃ g : H, grLD l x g ≤ C) : grClassAt (grLD l) A a := by
  classical
  obtain ⟨C,hC,h⟩ := h
  choose! p hp using h
  let k : H → ℝ := fun x => l x.val
  have hg : ∀ x y z, grLD l x z ≤ grLD l x y + grLD l y z := (grDistOfL l hl.1).tri
  have hs : ∀ x y, grLD l x y = grLD l y x := (grDistOfL l hl.1).comm
  have hd : ∀ g, grLD l g g = 0 := (grDistOfL l hl.1).self
  have hm : ∀ x ∈ A, grLD l (p x) x ≤ C := by
    intro x hx
    rw [hs]
    exact hp _ hx
  have ha := grChangeAt hH (grLengthSub hl H)
  rw [← zero_add a]
  refine grPullLocal (P:=fun W => W ⊆ A) (f:=p) (e:=grLD k) hd ?_
    (fun _ _ h1 h2 => h1.trans h2) ?_ ha _ (Set.countable_singleton _)
    (fun W hw => (Set.mem_singleton_iff.mp hw).subset) ?_
  · intro r hr
    refine ⟨r+2*C,by linarith,?_⟩
    intro W hw x hx y hy hs'
    change r+2*C ≤ grLD l (p x) (p y) at hs'
    linarith [hm x (hw hx),hp y (hw hy),hg (p x) x (p y),hg x y (p y)]
  · rintro B hb hb' ⟨R,hR⟩
    refine GrLevel.bounded hb ⟨R+2*C,?_⟩
    intro W hw x hx y hy
    have ht : grLD l (p x) (p y) ≤ R := hR W hw x hx y hy
    linarith [hp x (hb' W hw hx),hm y (hb' W hw hy),hg x (p x) y,hg (p x) (p y) y]
  · intro W _
    exact ⟨Set.univ,rfl,fun x => ⟨p x,Set.mem_univ _⟩,fun _ _ => rfl⟩

lemma grEmbAt {G H : Type} [Group G] [Group H] [Countable G]
    (i : G →* H) (hi : Function.Injective i) {a : Ordinal.{0}} (h : grRank H a) : grRank G a := by
  obtain ⟨l,hl,ha⟩ := h
  let k := fun x : G => l (i x)
  have hk : grLength k := by
    refine ⟨⟨fun _ => hl.1.1 _,?_,?_,?_⟩,?_,fun r => (hl.2.2 r).preimage hi.injOn⟩
    · simp [k,hl.1.2.1]
    · simp [k,hl.1.2.2.1]
    · intro x y; unfold k; rw [map_mul]; exact hl.1.2.2.2 _ _
    · intro x hx; apply hi; rw [map_one]; exact hl.2.1 _ hx
  have hd : ∀ g, grLD k g g = 0 := (grDistOfL k hk.1).self
  have he : ∀ x y, grLD k x y = grLD l (i x) (i y) := by simp [grLD,k]
  refine ⟨k,hk,?_⟩
  rw [← zero_add a]
  refine grPull (f:=i) (e:=grLD l) (P:=fun _ => True)
    hd (fun r hr => ⟨r,hr,fun x y h => h.trans (he x y).ge⟩) (fun _ _ _ _ => trivial)
    ?_ ha _ (Set.countable_singleton _) (fun _ _ => trivial) ?_
  · rintro A hA _ ⟨R,hR⟩
    exact GrLevel.bounded hA ⟨R,fun W hw x hx y hy =>
      (he x y).le.trans (hR W hw x hx y hy)⟩
  · exact fun W _ => ⟨Set.univ,rfl,fun x => ⟨i x,Set.mem_univ _⟩,fun _ _ => rfl⟩

lemma grExtAt {G H : Type} [Group G] [Group H] [Countable G] (p : G →* H)
    {a b : Ordinal.{0}} (ha : grRank p.ker a) (hb : grRank H b) : grRank G (a+b) := by
  classical
  obtain ⟨l,hl⟩ := grGetLength G
  obtain ⟨k,hk,hb⟩ := hb
  have hd : ∀ x, grLD l x x = 0 := (grDistOfL l hl.1).self
  refine ⟨l,hl,grPull (e:=grLD k) (f:=p) (P:=fun _ => True) hd ?_ (fun _ _ _ _ => trivial)
    ?_ hb _ (Set.countable_singleton _) (fun _ _ => trivial) ?_⟩
  · intro r hr
    obtain ⟨s,hs,h⟩ := grLengthSep hl (fun g => k (p g)) r hr
    exact ⟨s,hs,fun x y h' => h x y (by simpa [grLD] using h')⟩
  · rintro A hA _ ⟨r,h⟩
    let S := {x | k (p x) ≤ r}
    have ht : grClassAt (grLD l) S a := by
      apply grNearAt hl p.ker ha
      have hx : ∀ y ∈ Set.range p, ∃ x, p x = y := fun _ h => h
      choose! q hq using hx
      obtain ⟨C,hC⟩ := ((hk.2.2 r).image (fun y => l (q y))).bddAbove
      refine ⟨max 0 C,le_max_left ..,?_⟩
      intro g hg
      have he := hq (p g) ⟨g,rfl⟩
      have hm : g*(q (p g))⁻¹ ∈ p.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
      refine ⟨⟨_,hm⟩,?_⟩
      change l (g⁻¹*(g*(q (p g))⁻¹)) ≤ _
      rw [inv_mul_cancel_left,hl.1.2.2.1]
      exact le_trans (hC ⟨p g,hg,rfl⟩) (le_max_right ..)
    apply grSame hd ht hA
    intro W hw
    by_cases hn : W.Nonempty
    · obtain ⟨g,hg⟩ := hn
      let q : W → S := fun i => ⟨g⁻¹*i.val,by
        change k (p (_ * _)) ≤ r
        rw [map_mul,map_inv]
        exact h W hw g hg i i.property⟩
      exact ⟨S,rfl,q,fun i j => (grLDinv l g⁻¹ i.val j.val).symm⟩
    · exact ⟨S,rfl,fun i => (hn ⟨i,i.property⟩).elim,fun i _ => (hn ⟨i,i.property⟩).elim⟩
  · exact fun W _ => ⟨Set.univ,rfl,fun i => ⟨p i,Set.mem_univ _⟩,fun _ _ => rfl⟩

lemma grRankDir {G : Type} [Group G] [Countable G] {a : Ordinal.{0}} (ha : 0 < a)
    (h : ∀ s : Finset G, ∃ H : Subgroup G, (∀ g ∈ s, g ∈ H) ∧ ∃ b < a, grRank H b) :
    grRank G a := by
  classical
  obtain ⟨l,hl⟩ := grGetLength G
  refine ⟨l,hl,grDecomp (Set.countable_singleton _) ha ?_⟩
  intro r _
  obtain ⟨H,hH,b,hb,h⟩ := h (hl.2.2 r).toFinset
  refine ⟨b,hb,{(H : Set G)},grCosetStep (fun x hx => hH x (by simpa using hx)),?_⟩
  exact grNearAt hl H h _ ⟨0,le_rfl,fun x hx =>
      ⟨⟨x,hx⟩,((grDistOfL l hl.1).self x).le⟩⟩

lemma grFiniteSupport {G I : Type} [Group G] [Countable G]
    (A : I → Type) [∀ i, Group (A i)] (p : G →* (∀ i, A i)) (hp : Function.Injective p)
    (s : Finset G) (T : Set I) (hT : ∀ x ∈ s, ∀ i ∉ T, p x i = 1) :
    ∃ H : Subgroup G, (∀ g ∈ s, g ∈ H) ∧
      ∃ q : H →* (∀ i : T, A i), Function.Injective q := by
  let H : Subgroup G := {
    carrier := {x | ∀ i ∉ T, p x i = 1}
    one_mem' := by simp
    mul_mem' := by
      intro x y hx hy i hi
      rw [map_mul,Pi.mul_apply,hx i hi,hy i hi,mul_one]
    inv_mem' := by
      intro x hx i hi
      rw [map_inv,Pi.inv_apply,hx i hi,inv_one] }
  let q : H →* (∀ i : T, A i) := {
    toFun := fun x i => p x.val i.val
    map_one' := by ext; simp
    map_mul' := by intros; funext; simp }
  refine ⟨H,hT,q,?_⟩
  intro x y he
  apply Subtype.ext
  apply hp
  funext i
  by_cases h : i ∈ T
  · exact congrFun he ⟨i,h⟩
  · exact (x.property i h).trans (y.property i h).symm

lemma grSupportBound {G I : Type} [Group G] [Countable G]
    (A : I → Type) [∀ i, Group (A i)] (p : G →* (∀ i, A i)) (hp : Function.Injective p)
    (hs : ∀ x, {i | p x i ≠ 1}.Finite) {a : Ordinal.{0}} (ha : 0 < a)
    (h : ∀ S : Set I, S.Finite → ∃ b < a, grRank (∀ i : S, A i) b) :
    grRank G a := by
  apply grRankDir ha
  intro s
  let T := ⋃ x ∈ (s : Set G), {i | p x i ≠ 1}
  have ht : T.Finite := s.finite_toSet.biUnion (fun x _ => hs x)
  have hm : ∀ x ∈ s, ∀ i ∉ T, p x i = 1 := by
    intro x hx i hi
    by_contra hne
    exact hi (Set.mem_iUnion₂.mpr ⟨x,hx,hne⟩)
  obtain ⟨H,hH,q,hq⟩ := grFiniteSupport A p hp s T hm
  obtain ⟨b,hb,hb'⟩ := h _ ht
  exact ⟨H,hH,b,hb,grEmbAt q hq hb'⟩

abbrev grZ := Multiplicative ℤ

lemma grLDL {G : Type} [Group G] {l : G → ℝ} (hl : grLength l) :
    grLeftDist ((· * ·) : G → _ → _) (grLD l) := by
  refine ⟨fun _ _ => hl.1.1 _,?_,(grDistOfL l hl.1).comm,
    (grDistOfL l hl.1).tri,grLDinv l,?_⟩
  · intro x y
    exact ⟨fun h => inv_mul_eq_one.mp (hl.2.1 _ h),by rintro rfl; exact (grDistOfL l hl.1).self x⟩
  · intro x r
    exact (hl.2.2 r).preimage (f:=fun y : G => x⁻¹*y) (mul_right_injective _).injOn

lemma grZPow (I : Type) [Finite I] : grRank (I → grZ) (Nat.card I) := by
  classical
  letI : Countable grZ := inferInstanceAs (Countable ℤ)
  let n := Nat.card I
  let e : I ≃ Fin n := Finite.equivFin I
  let q : (I → grZ) →* (Fin n → grZ) := {
    toFun := fun f j => f (e.symm j)
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have hq : Function.Injective q := by
    intro f g h
    funext i
    have hi : f (e.symm (e i)) = g (e.symm (e i)) := congrFun h (e i)
    simpa using hi
  apply grEmbAt q hq
  obtain ⟨l,hl⟩ := grGetLength (Fin n → grZ)
  let d : (Fin n → ℤ) → (Fin n → ℤ) → ℝ := grLD (G:=Fin n → grZ) l
  exact ⟨l,hl,prove_claim_6 n d (grLDL (G:=Fin n → grZ) hl)⟩

def grWreath (A G : Type) [Group A] [Group G] : Prop :=
  ∃ p : G →* grZ, ∃ c : G → ℤ → A, (∀ x, {i | c x i ≠ 1}.Finite) ∧
    Function.Injective (fun x => (p x,c x)) ∧
    (∀ t : grZ, ∀ v : ℤ → A, {i | v i ≠ 1}.Finite → ∃ x, p x = t ∧ c x = v) ∧
    ∀ x y i, c (x*y) i = c x i * c y (i-(p x).toAdd)

lemma grWreathPower {A G : Type} [Group A] [Group G] [Countable G]
    (h : grWreath A G) {a : Ordinal.{0}} (ha : 0 < a)
    (hb : ∀ J : Type, [Finite J] → ∃ b < a, grRank (J → A) b)
    (I : Type) [Finite I] : grRank (I → G) (a+Nat.card I) := by
  classical
  obtain ⟨p,c,hc,hi,_,hm⟩ := h
  let q : (I → G) →* (I → grZ) := {
    toFun := fun x i => p (x i)
    map_one' := by funext; simp
    map_mul' := by intros; funext; simp }
  have he : ∀ x : q.ker, ∀ i, p (x.val i) = 1 := fun x i => congrFun x.property i
  apply grExtAt q _ (grZPow I)
  have ho : ∀ j, c 1 j = 1 := by
    intro j
    have hj := hm 1 1 j
    simp only [one_mul,map_one,show (1:grZ).toAdd = 0 from rfl,sub_zero] at hj
    exact mul_left_cancel (show c 1 j * c 1 j = c 1 j * 1 by rw [mul_one]; exact hj.symm)
  let v : q.ker →* (I × ℤ → A) := {
    toFun := fun x z => c (x.val z.1) z.2
    map_one' := by funext z; exact ho z.2
    map_mul' := by
      intro x y
      funext z
      change c (x.val z.1 * y.val z.1) z.2 = _ * _
      rw [hm,he]
      simp }
  have hv : Function.Injective v := by
    intro x y hx
    apply Subtype.ext
    funext i
    exact hi (Prod.ext ((he x i).trans (he y i).symm) (funext fun j => congrFun hx (i,j)))
  apply grSupportBound (fun _ => A) v hv _ ha
  · intro S hS
    letI : Finite S := hS
    exact hb S
  · intro x
    apply (Set.finite_iUnion (fun i : I => (hc (x.val i)).image (Prod.mk i))).subset
    exact fun z hz => Set.mem_iUnion.mpr ⟨z.1,z.2,hz,rfl⟩

def grDirect (A : ℕ → Type) [∀ i, Group (A i)] (G : Type) [Group G]
    (p : G →* (∀ i, A i)) : Prop :=
  Function.Injective p ∧ ∀ u : (∀ i, A i), u ∈ Set.range p ↔ {i | u i ≠ 1}.Finite

def claim_8 : Prop :=
  ∀ (G : Type) [Group G] [Countable G], grWreath grZ G → grRank G (Ordinal.omega0+1)

theorem prove_claim_8 : claim_8 := by
  intro G _ _ h
  let q : G →* (Unit → G) := {
    toFun := fun x _ => x
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have hq : Function.Injective q := fun x y he => congrFun he ()
  apply grEmbAt q hq
  have h' := grWreathPower h Ordinal.omega0_pos
    (fun J _ => ⟨Nat.card J,Ordinal.natCast_lt_omega0 _,grZPow J⟩) Unit
  simpa using h'

def claim_9 : Prop :=
  ∀ (A : ℕ → Type) [∀ i, Group (A i)] [∀ i, Countable (A i)],
    Nonempty (A 0 ≃* grZ) → (∀ n, grWreath (A n) (A (n+1))) →
    ∀ (G : Type) [Group G] [Countable G], ∀ p : G →* (∀ i, A i), grDirect A G p →
      grRank G (Ordinal.omega0 ^ (2 : Ordinal.{0}))

lemma grFiniteProduct (A : ℕ → Type) [∀ i, Group (A i)] [∀ i, Countable (A i)]
    {a : Ordinal.{0}} (ha : 0 < a) (hadd : Ordinal.IsPrincipal (· + ·) a)
    (h : ∀ i, ∃ b < a, grRank (A i) b) (S : Set ℕ) (hS : S.Finite) :
    ∃ b < a, grRank (∀ i : S, A i) b := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    let F := (i : (∅ : Set ℕ)) → A i
    haveI : Finite F := by
      haveI : Subsingleton F := ⟨fun x _ => funext fun i => (Set.notMem_empty i.val i.property).elim⟩
      infer_instance
    obtain ⟨l,hl⟩ := grGetLength F
    obtain ⟨C,hC⟩ := (Set.finite_range l).bddAbove
    exact ⟨0,ha,l,hl,GrLevel.bounded (Set.countable_singleton _)
      ⟨C,fun W _ x _ y _ => hC ⟨x⁻¹*y,rfl⟩⟩⟩
  | @insert x S hx hS ih =>
    let T := insert x S
    haveI : Finite T := hS.insert x
    let q : ((i : T) → A i) →* A x := {
      toFun := fun f => f ⟨x,Set.mem_insert _ _⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    let v : q.ker →* (∀ i : S, A i) := {
      toFun := fun f i => f.val ⟨i.val,Set.mem_insert_of_mem _ i.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    have hv : Function.Injective v := by
      intro f g he
      apply Subtype.ext
      funext i
      rcases i with ⟨i,hi⟩
      rcases Set.mem_insert_iff.mp hi with rfl|hm
      · exact (show q f.val = 1 from f.property).trans (show q g.val = 1 from g.property).symm
      · exact congrFun he ⟨i,hm⟩
    obtain ⟨b,hb,hu⟩ := ih
    obtain ⟨c,hc,hw⟩ := h x
    exact ⟨b+c,hadd hb hc,grExtAt q (grEmbAt v hv hu) hw⟩

lemma grWreathStep (n k : ℕ) :
    Ordinal.omega0.{0} * n + k < Ordinal.omega0 * (↑(n+1) : Ordinal.{0}) := by
  rw [Nat.cast_succ,mul_add_one,add_lt_add_iff_left]
  exact Ordinal.natCast_lt_omega0 _

theorem prove_claim_9 : claim_9 := by
  classical
  rintro A _ _ ⟨e⟩ hw G _ _ p h
  let u := Ordinal.omega0.{0}
  have hg : ∀ n : ℕ, ∀ I : Type, [Finite I] → grRank (I → A n) (u*n + Nat.card I) := by
    intro n
    induction n with
    | zero =>
      intro I _
      let q : (I → A 0) →* (I → grZ) := {
        toFun := fun f i => e (f i)
        map_one' := by funext; simp
        map_mul' := by intros; funext; simp }
      have hq : Function.Injective q := fun f g he => funext fun i => e.injective (congrFun he i)
      simpa using grEmbAt q hq (grZPow I)
    | succ n ih =>
      intro I _
      have ht : 0 < u * (↑(n+1) : Ordinal.{0}) := lt_of_le_of_lt zero_le (grWreathStep n 0)
      exact grWreathPower (hw n) ht (fun J _ => ⟨_,grWreathStep n (Nat.card J),ih J⟩) I
  have hlt : ∀ n, u * (↑(n+1 : ℕ) : Ordinal.{0}) < u ^ (2 : Ordinal.{0}) := by
    intro n
    simpa [u] using Ordinal.omega0_opow_mul_nat_lt (a:=1) (b:=2) (by exact one_lt_two) (n+1)
  have ht : 0 < u ^ (2 : Ordinal.{0}) := lt_of_le_of_lt zero_le (hlt 0)
  apply grSupportBound A p h.1 (fun x => (h.2 _).mp ⟨x,rfl⟩) ht
  apply grFiniteProduct A ht (Ordinal.isPrincipal_add_omega0_opow 2)
  intro n
  let q : A n →* (Unit → A n) := {
    toFun := fun x _ => x
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  exact ⟨_,(grWreathStep n (Nat.card Unit)).trans (hlt n),
    grEmbAt q (fun x y he => congrFun he ()) (hg n Unit)⟩

def grThick {G : Type} [Group G] (U : Subgroup G) (V : Set G) : Set G :=
  {x | ∃ u ∈ U, ∃ a ∈ V, u * a = x}

lemma grThickLevel {G : Type} [Group G] {l : G → ℝ} (hl : grPL l)
    (U : Subgroup G)
    (hU : ∀ t : ℝ, 0 < t → ∃ H : Subgroup G, H ≤ U ∧
      (∀ u ∈ U, l u < t → u ∈ H) ∧ ∃ R : ℝ, ∀ u ∈ H, l u ≤ R)
    {F : Set (Set G)} (hf : F.Countable) {B : ℝ} (hb : 0 ≤ B)
    (hF : ∀ W : F, ∃ z : G, ∃ V : Set G, (∀ a ∈ V, l a ≤ B) ∧
      ∀ x, x ∈ W.val ↔ z⁻¹*x ∈ grThick U V) :
    GrLevel (grLD l) 1 F := by
  classical
  letI : Countable F := hf.to_subtype
  choose z V hB hW using hF
  apply grDecomp hf zero_lt_one
  intro r hr
  obtain ⟨H,hs,hsm,R,hR⟩ := hU (r+B+B) (by linarith)
  let D := fun W : F => grThick H (V W)
  refine ⟨0,zero_lt_one,Set.range D,?_,GrLevel.bounded (Set.countable_range D)
    ⟨(R+B)+(R+B),?_⟩⟩
  · intro W hw
    let w : F := ⟨W,hw⟩
    let C := fun k : G => {x | (z w * k)⁻¹*x ∈ D w}
    have mem : ∀ k x, x ∈ C k ↔ ∃ u : G, k⁻¹*u ∈ H ∧ ∃ a ∈ V w, z w*u*a=x := by
      intro k x
      constructor
      · rintro ⟨u,hu,a,ha,h⟩
        refine ⟨k*u,by simpa using hu,a,ha,?_⟩
        simp only [mul_assoc,h]
        simp [← mul_assoc]
      · rintro ⟨u,hu,a,ha,rfl⟩
        exact ⟨k⁻¹*u,hu,a,ha,by simp [mul_assoc]⟩
    refine ⟨fun _ => C '' (U : Set G),?_,?_,?_⟩
    · intro x
      rw [show W = w.val from rfl,hW]
      constructor
      · rintro ⟨u,hu,a,ha,he⟩
        refine ⟨true,C u,⟨u,hu,rfl⟩,(mem u x).mpr ⟨u,by simp,a,ha,?_⟩⟩
        rw [mul_assoc,he,mul_inv_cancel_left]
      · rintro ⟨_,_,⟨k,hk,rfl⟩,hx⟩
        obtain ⟨u,hu,a,ha,rfl⟩ := (mem k x).mp hx
        exact ⟨u,by simpa using U.mul_mem hk (hs hu),a,ha,by simp [mul_assoc]⟩
    · rintro _ _ ⟨k,_,rfl⟩
      let e : C k ≃ D w :=
        { toFun := fun x => ⟨(z w * k)⁻¹*x.val,x.property⟩
          invFun := fun x => ⟨(z w * k)*x.val,show (z w * k)⁻¹*((z w*k)*x.val) ∈ D w by rw [inv_mul_cancel_left]; exact x.property⟩
          left_inv := fun _ => Subtype.ext (mul_inv_cancel_left _ _)
          right_inv := fun _ => Subtype.ext (inv_mul_cancel_left _ _) }
      exact ⟨D w,⟨w,rfl⟩,e,fun x y => (grLDinv l (z w*k)⁻¹ x.val y.val).symm⟩
    · rintro _ _ ⟨k,hk,rfl⟩ _ ⟨j,hj,rfl⟩ ne x hx y hy
      obtain ⟨u,hu,a,ha,rfl⟩ := (mem _ _).mp hx
      obtain ⟨v,hv,b,hb',rfl⟩ := (mem _ _).mp hy
      have uu : u ∈ U := by simpa using U.mul_mem hk (hs hu)
      have vu : v ∈ U := by simpa using U.mul_mem hj (hs hv)
      by_contra! hsmall
      have uv : u⁻¹*v ∈ H := by
        apply hsm _ (U.mul_mem (U.inv_mem uu) vu)
        let q := (z w*u*a)⁻¹*(z w*v*b)
        have he : a*q*b⁻¹ = u⁻¹*v := by
          simp [q,mul_assoc]
        have h1 : l q < r := hsmall
        rw [← he]
        have h2 := hl.2.2.2 (a*q) b⁻¹
        rw [hl.2.2.1 b] at h2
        linarith [hl.2.2.2 a q,hB w a ha,hB w b hb']
      have kj : k⁻¹*j ∈ H := by
        simpa [mul_assoc] using H.mul_mem (H.mul_mem hu uv) (H.inv_mem hv)
      apply ne
      ext q
      rw [mem,mem]
      constructor
      · rintro ⟨t,ht,c,hc,h⟩
        exact ⟨t,by simpa [mul_assoc] using H.mul_mem (H.inv_mem kj) ht,c,hc,h⟩
      · rintro ⟨t,ht,c,hc,h⟩
        exact ⟨t,by simpa [mul_assoc] using H.mul_mem kj ht,c,hc,h⟩
  · rintro _ ⟨w,rfl⟩ _ ⟨u,hu,a,ha,rfl⟩ _ ⟨v,hv,b,hb',rfl⟩
    exact (hl.2.2.2 _ _).trans (add_le_add
      (by rw [hl.2.2.1]; exact (hl.2.2.2 _ _).trans (add_le_add (hR _ hu) (hB _ _ ha)))
      ((hl.2.2.2 _ _).trans (add_le_add (hR _ hv) (hB _ _ hb'))))

def grPosStrip (s r : ℝ) (k : ℤ) : Prop :=
  (k:ℝ)*r ≤ s ∧ s < ((k:ℝ)+1)*r

lemma grStripSep {s t r : ℝ} {k j : ℤ} (hr : 0 < r) (hk : grPosStrip s r k)
    (hj : grPosStrip t r j) (h : (k % 2 = 0) ↔ (j % 2 = 0)) (hne : k ≠ j) :
    r ≤ |s-t| := by
  have hs : k+2 ≤ j ∨ j+2 ≤ k := by omega
  rcases hs with e|e
  · have h1 : (k:ℝ)+2 ≤ j := by exact_mod_cast e
    linarith [mul_le_mul_of_nonneg_right h1 hr.le,hj.1,hk.2,neg_le_abs (s-t)]
  · have h1 : (j:ℝ)+2 ≤ k := by exact_mod_cast e
    linarith [mul_le_mul_of_nonneg_right h1 hr.le,hk.1,hj.2,le_abs_self (s-t)]

lemma grStripLevel {X I : Type} {d : X → X → ℝ} (f : I → X → ℝ) (P : Set X → Prop)
    (hf : ∀ i W, P W → ∀ x ∈ W, ∀ y ∈ W, |f i x-f i y| ≤ d x y)
    (hp : ∀ i W, P W → ∀ r k, P {x | x ∈ W ∧ grPosStrip (f i x) r k})
    (hb : ∀ (F : Set (Set X)), F.Countable → (∀ W ∈ F, P W) →
      ∀ B : ℝ, 0 ≤ B → (∀ W ∈ F, ∀ i, ∀ x ∈ W, ∀ y ∈ W, |f i x-f i y| ≤ B) →
      GrLevel d 1 F)
    (S : Finset I) :
    ∀ (F : Set (Set X)), F.Countable → (∀ W ∈ F, P W) →
      ∀ B : ℝ, 0 ≤ B → (∀ W ∈ F, ∀ i ∉ S, ∀ x ∈ W, ∀ y ∈ W, |f i x-f i y| ≤ B) →
      GrLevel d (↑S.card+1) F := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro F hc h B hB hF
    simpa using hb F hc h B hB (by simpa using hF)
  | @insert i S hi ih =>
    intro F hc h B hB hF
    have hlt : (↑S.card+1 : Ordinal.{0}) < ↑(insert i S : Finset I).card+1 := by
      rw [Finset.card_insert_of_notMem hi,Nat.cast_succ]
      exact lt_add_one _
    apply grDecomp hc (zero_le.trans_lt hlt)
    intro r hr
    let C := fun W : Set X => fun k : ℤ => {x | x ∈ W ∧ grPosStrip (f i x) r k}
    let D := ⋃ W ∈ F, Set.range (C W)
    have hd : D.Countable := hc.biUnion (fun W _ => Set.countable_range _)
    refine ⟨_,hlt,D,?_,ih D hd ?_ (B+r) (by linarith) ?_⟩
    · intro W hw
      let b := fun k : ℤ => decide (k % 2 = 0)
      refine ⟨fun t => (C W) '' {k | b k = t},?_,?_,?_⟩
      · intro x
        constructor
        · intro hx
          let k := ⌊f i x / r⌋
          exact ⟨b k,C W k,⟨k,rfl,rfl⟩,hx,(le_div_iff₀ hr).mp (Int.floor_le _),
            (div_lt_iff₀ hr).mp (Int.lt_floor_add_one _)⟩
        · rintro ⟨_,_,⟨k,_,rfl⟩,hx⟩
          exact hx.1
      · rintro t _ ⟨k,_,rfl⟩
        exact ⟨C W k,Set.mem_iUnion₂.mpr ⟨W,hw,k,rfl⟩,Equiv.refl _,fun _ _ => rfl⟩
      · rintro t _ ⟨k,hk,rfl⟩ _ ⟨j,hj,rfl⟩ he x hx y hy
        have e : b k = b j := Eq.trans hk (Eq.symm hj)
        have hab : (k % 2 = 0) ↔ (j % 2 = 0) := by simpa [b] using e
        exact (grStripSep hr hx.2 hy.2 hab (fun eq => he (congrArg (C W) eq))).trans
          (hf i W (h W hw) x hx.1 y hy.1)
    · intro A hA
      obtain ⟨W,hw,k,rfl⟩ := Set.mem_iUnion₂.mp hA
      exact hp _ _ (h _ hw) _ _
    · intro A hA j hj x hx y hy
      obtain ⟨W,hw,k,rfl⟩ := Set.mem_iUnion₂.mp hA
      by_cases he : j = i
      · subst j
        exact abs_le.mpr ⟨by linarith [hx.2.1,hy.2.2],by linarith [hx.2.2,hy.2.1]⟩
      · exact (hF W hw j (by simp [he,hj]) x hx.1 y hy.1).trans (by linarith)

lemma grEntryLe {K : Type} [Field K] {n : ℕ} (hn : 0 < n) {v : K → ℝ}
    {A : grGL n K} {B : ℝ} (h : ∀ i j, v (A.val i j) ≤ B) : grEntry v A ≤ B := by
  apply csSup_le
  · exact ⟨_,⟨(⟨0,hn⟩,⟨0,hn⟩),rfl⟩⟩
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact h i j

lemma grEntrySub {K : Type} [Field K] {n : ℕ} (hn : 0 < n) {v : K → ℝ}
    (hv : grDiscrete v) (A B : grGL n K) :
    grEntry v (A*B) ≤ grEntry v A * grEntry v B := by
  have pos : ∀ C : grGL n K, 0 ≤ grEntry v C :=
    fun C => (hv.1 _).trans (grEntryLower v C ⟨0,hn⟩ ⟨0,hn⟩)
  apply grEntryLe hn
  intro i j
  rw [Units.val_mul,Matrix.mul_apply]
  refine grUSum hv (mul_nonneg (pos _) (pos _)) _ _ ?_
  intro k
  rw [hv.2.2.1]
  exact mul_le_mul (grEntryLower v A i k) (grEntryLower v B k j) (hv.1 _) (pos _)

lemma grEntryUnit {K : Type} [Field K] {n : ℕ} (hn : 0 < n) {v : K → ℝ}
    (hv : grDiscrete v) : grEntry v (1 : grGL n K) = 1 := by
  apply le_antisymm
  · apply grEntryLe hn
    intro i j
    rw [Units.val_one,Matrix.one_apply]
    split
    · exact (grDiscOne hv).le
    · exact ((hv.2.1 _).mpr rfl).le.trans zero_le_one
  · simpa [grDiscOne hv] using grEntryLower v (1 : grGL n K) ⟨0,hn⟩ ⟨0,hn⟩

lemma grEntryMax {K : Type} [Field K] {n : ℕ} (hn : 0 < n) {v : K → ℝ}
    (hv : grDiscrete v) (A : grGL n K) :
    1 ≤ max (grEntry v A) (grEntry v A⁻¹) := by
  have h := grEntrySub hn hv A A⁻¹
  rw [mul_inv_cancel,grEntryUnit hn hv] at h
  by_contra! he
  have e := max_lt_iff.mp he
  have ht := (hv.1 _).trans (grEntryLower v A ⟨0,hn⟩ ⟨0,hn⟩)
  linarith [mul_le_mul_of_nonneg_left e.2.le ht]

lemma grLLPL {K : Type} [Field K] {n : ℕ} (hn : 0 < n) {v : K → ℝ}
    (hv : grDiscrete v) : grPL (grLL (n:=n) (grEntry v)) := by
  refine ⟨fun x => Real.log_nonneg (grEntryMax hn hv _),?_,?_,?_⟩
  · simp [grLL,grEntryUnit hn hv]
  · intro x
    simp only [grLL,inv_inv,max_comm]
  · intro x y
    let m := fun A : grGL n K => max (grEntry v A) (grEntry v A⁻¹)
    have hm : ∀ A, 0 < m A := fun A => zero_lt_one.trans_le (grEntryMax hn hv _)
    have he : ∀ a b, grEntry v (a*b) ≤ m a * m b := by
      intro a b
      refine (grEntrySub hn hv a b).trans (mul_le_mul (le_max_left ..) (le_max_left ..) ?_ (hm _).le)
      exact (hv.1 _).trans (grEntryLower _ _ ⟨0,hn⟩ ⟨0,hn⟩)
    change Real.log (m (x*y)) ≤ Real.log (m x) + Real.log (m y)
    rw [← Real.log_mul (hm x).ne' (hm y).ne']
    refine Real.log_le_log (hm _) (max_le (he x y) ?_)
    rw [mul_inv_rev]
    simpa [m,max_comm,mul_comm] using he y⁻¹ x⁻¹

def grDiag {K : Type} [Field K] {n : ℕ} (A : grGL n K) : Prop :=
  ∀ i j, i ≠ j → A.val i j = 0

lemma grDiagUp {K : Type} [Field K] {n : ℕ} {A : grGL n K} (ha : grDiag A) :
    grUpper A := fun i j h => ha i j h.ne'

lemma grDiagLeft {K : Type} [Field K] {n : ℕ} {A : grGL n K}
    (ha : grDiag A) (B : grGL n K) (i j : Fin n) :
    (A*B).val i j = A.val i i * B.val i j := by
  rw [Units.val_mul,Matrix.mul_apply,Finset.sum_eq_single i]
  · intro k _ ne
    rw [ha _ _ ne.symm,zero_mul]
  · simp

lemma grDiagRight {K : Type} [Field K] {n : ℕ} {A : grGL n K}
    (ha : grDiag A) (B : grGL n K) (i j : Fin n) :
    (B*A).val i j = B.val i j * A.val j j := by
  rw [Units.val_mul,Matrix.mul_apply,Finset.sum_eq_single j]
  · intro k _ ne
    rw [ha _ _ ne,mul_zero]
  · simp

lemma grDiagOne {K : Type} [Field K] {n : ℕ} {A : grGL n K}
    (ha : grDiag A) (i : Fin n) : A.val i i * (A⁻¹).val i i = 1 := by
  rw [← grDiagLeft ha,mul_inv_cancel,Units.val_one,Matrix.one_apply_eq]

lemma grDiagInv {K : Type} [Field K] {n : ℕ} {A : grGL n K}
    (ha : grDiag A) : grDiag A⁻¹ := by
  intro i j hij
  have he := grDiagLeft ha A⁻¹ i j
  rw [mul_inv_cancel,Units.val_one,Matrix.one_apply_ne hij] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (left_ne_zero_of_mul_eq_one (grDiagOne ha i))

lemma grDiagMul {K : Type} [Field K] {n : ℕ} {A B : grGL n K}
    (ha : grDiag A) (hb : grDiag B) : grDiag (A*B) := by
  intro i j h
  rw [grDiagLeft ha,hb _ _ h,mul_zero]

lemma grDiagNormal {K : Type} [Field K] {n : ℕ} {A B : grGL n K}
    (ha : grDiag A) (hb : grU B) : grU (A*B*A⁻¹) := by
  constructor
  · intro i j h
    rw [grDiagRight (grDiagInv ha),grDiagLeft ha,hb.1 i j h,mul_zero,zero_mul]
  · intro i
    rw [grDiagRight (grDiagInv ha),grDiagLeft ha,hb.2 i,mul_one,grDiagOne ha]

def grBUp {K : Type} [Field K] {n : ℕ} (A : grGL n K) : Prop :=
  grUpper A ∧ grUpper A⁻¹

lemma grUpperProd {K : Type} [Field K] {n : ℕ} {A B : grGL n K}
    (ha : grUpper A) (hb : grUpper B) : grUpper (A*B) := by
  intro i j h
  rw [Units.val_mul,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h1 : k < i
  · rw [ha _ _ h1,zero_mul]
  · rw [hb _ _ (lt_of_lt_of_le h (le_of_not_gt h1)),mul_zero]

lemma grUpperDiag {K : Type} [Field K] {n : ℕ} {A B : grGL n K}
    (ha : grUpper A) (hb : grUpper B) (i : Fin n) :
    (A*B).val i i = A.val i i * B.val i i := by
  rw [Units.val_mul,Matrix.mul_apply,Finset.sum_eq_single i]
  · intro k _ ne
    rcases lt_or_gt_of_ne ne with h|h
    · rw [ha _ _ h,zero_mul]
    · rw [hb _ _ h,mul_zero]
  · simp

lemma grBUpMul {K : Type} [Field K] {n : ℕ} {A B : grGL n K}
    (ha : grBUp A) (hb : grBUp B) : grBUp (A*B) :=
  ⟨grUpperProd ha.1 hb.1,by rw [mul_inv_rev]; exact grUpperProd hb.2 ha.2⟩

lemma grBUpInv {K : Type} [Field K] {n : ℕ} {A : grGL n K}
    (ha : grBUp A) : grBUp A⁻¹ := ⟨ha.2,by rw [inv_inv]; exact ha.1⟩

lemma grBUpD {K : Type} [Field K] {n : ℕ} {A : grGL n K}
    (ha : grDiag A) : grBUp A :=
  ⟨grDiagUp ha,grDiagUp (grDiagInv ha)⟩

noncomputable def grDC {K : Type} [Field K] {n : ℕ} (v : K → ℝ)
    (i : Fin n) (A : grGL n K) := Real.log (v (A.val i i))

lemma grBUpPos {K : Type} [Field K] {n : ℕ} {v : K → ℝ}
    (hv : grDiscrete v) {A : grGL n K} (ha : grBUp A) (i : Fin n) :
    0 < v (A.val i i) := by
  apply lt_of_le_of_ne (hv.1 _)
  have he := grUpperDiag ha.1 ha.2 i
  rw [mul_inv_cancel,Units.val_one,Matrix.one_apply_eq] at he
  exact Ne.symm (mt (hv.2.1 _).mp (left_ne_zero_of_mul_eq_one he.symm))

lemma grDCmul {K : Type} [Field K] {n : ℕ} {v : K → ℝ}
    (hv : grDiscrete v) {A B : grGL n K} (ha : grBUp A) (hb : grBUp B) (i : Fin n) :
    grDC v i (A*B) = grDC v i A + grDC v i B := by
  unfold grDC
  rw [grUpperDiag ha.1 hb.1,hv.2.2.1,Real.log_mul (grBUpPos hv ha i).ne' (grBUpPos hv hb i).ne']

lemma grDCsub {K : Type} [Field K] {n : ℕ} {v : K → ℝ}
    (hv : grDiscrete v) {A B : grGL n K} (ha : grBUp A) (hb : grBUp B) (i : Fin n) :
    grDC v i (A⁻¹*B) = grDC v i B - grDC v i A := by
  have h := grDCmul hv ha (grBUpInv ha) i
  rw [mul_inv_cancel,show grDC v i (1 : grGL n K) = 0 by simp [grDC,grDiscOne hv]] at h
  rw [grDCmul hv (grBUpInv ha) hb]
  linarith

lemma grDCLip {K : Type} [Field K] {n : ℕ} {v : K → ℝ}
    (hv : grDiscrete v) {A B : grGL n K} (ha : grBUp A) (hb : grBUp B) (i : Fin n) :
    |grDC v i A-grDC v i B| ≤ grLD (grLL (grEntry v)) A B := by
  apply abs_le.mpr
  unfold grLD grLL
  constructor
  · rw [neg_le,neg_sub,← grDCsub hv ha hb]
    exact Real.log_le_log (grBUpPos hv (grBUpMul (grBUpInv ha) hb) i)
      ((grEntryLower _ _ i i).trans (le_max_left ..))
  · rw [← grDCsub hv hb ha,mul_inv_rev,inv_inv]
    exact Real.log_le_log (grBUpPos hv (grBUpMul (grBUpInv hb) ha) i)
      ((grEntryLower _ _ i i).trans (le_max_right ..))

lemma grDCbound {K : Type} [Field K] {n : ℕ} (hn : 0 < n) {v : K → ℝ}
    (hv : grDiscrete v) {A : grGL n K} (ha : grDiag A) {R : ℝ}
    (h : ∀ i, grDC v i A ≤ R) : grEntry v A ≤ Real.exp R := by
  apply grEntryLe hn
  intro i j
  by_cases he : i = j
  · subst j
    exact (Real.log_le_iff_le_exp (grBUpPos hv (grBUpD ha) i)).mp (h _)
  · rw [ha i j he,(hv.2.1 _).mpr rfl]
    exact (Real.exp_pos _).le

lemma grDCeq {K : Type} [Field K] {n : ℕ} (hn : 0 < n) {v : K → ℝ}
    (hv : grDiscrete v) {A B : grGL n K} (ha : grDiag A) (hb : grDiag B) {R : ℝ}
    (h : ∀ i, |grDC v i A - grDC v i B| ≤ R) :
    grLL (grEntry v) (A⁻¹*B) ≤ R := by
  apply (Real.log_le_iff_le_exp (zero_lt_one.trans_le (grEntryMax hn hv _))).mpr
  apply max_le
  · apply grDCbound hn hv (grDiagMul (grDiagInv ha) hb)
    intro i
    rw [grDCsub hv (grBUpD ha) (grBUpD hb)]
    linarith [(abs_le.mp (h i)).1]
  · rw [mul_inv_rev,inv_inv]
    apply grDCbound hn hv (grDiagMul (grDiagInv hb) ha)
    intro i
    rw [grDCsub hv (grBUpD hb) (grBUpD ha)]
    exact (abs_le.mp (h i)).2

def grRect {K : Type} [Field K] {n : ℕ} (W : Set (grGL n K)) : Prop :=
  ∃ V : Set (grGL n K), (∀ a ∈ V, grDiag a) ∧
    ∀ x, x ∈ W ↔ ∃ a ∈ V, ∃ u, grU u ∧ a*u=x

lemma grRectUp {K : Type} [Field K] {n : ℕ} {W : Set (grGL n K)}
    (hw : grRect W) {x} (hx : x ∈ W) : grBUp x := by
  obtain ⟨V,hD,hV⟩ := hw
  obtain ⟨a,ha,u,hu,rfl⟩ := (hV x).mp hx
  exact grBUpMul (grBUpD (hD _ ha)) ⟨hu.1,(grUinv hu).1⟩

lemma grRectStrip {K : Type} [Field K] {n : ℕ} (v : K → ℝ)
    (i : Fin n) (W : Set (grGL n K)) (hw : grRect W) (r : ℝ) (k : ℤ) :
    grRect {x | x ∈ W ∧ grPosStrip (grDC v i x) r k} := by
  obtain ⟨V,hD,hV⟩ := hw
  refine ⟨{a | a ∈ V ∧ grPosStrip (grDC v i a) r k},fun a h => hD a h.1,?_⟩
  have he : ∀ a ∈ V, ∀ u, grU u → grDC v i (a*u) = grDC v i a := by
    intro a ha u hu
    unfold grDC
    rw [grDiagLeft (hD _ ha),hu.2,mul_one]
  intro x
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨a,ha,u,hu,rfl⟩ := (hV x).mp hx
    rw [he _ ha _ hu] at h
    exact ⟨a,⟨ha,h⟩,u,hu,rfl⟩
  · rintro ⟨a,⟨ha,h⟩,u,hu,rfl⟩
    exact ⟨(hV _).mpr ⟨a,ha,u,hu,rfl⟩,by rw [he _ ha _ hu]; exact h⟩

def grUSub (n : ℕ) (K : Type) [Field K] : Subgroup (grGL n K) where
  carrier := {a | grU a}
  one_mem' := ⟨fun i j h => by rw [Units.val_one,Matrix.one_apply_ne h.ne'],
    fun i => by rw [Units.val_one,Matrix.one_apply_eq]⟩
  mul_mem' := fun h g => grUmul h g
  inv_mem' := fun h => grUinv h

lemma grRectBase {K : Type} [Field K] {n : ℕ} (hn : 0 < n) {v : K → ℝ}
    (hv : grDiscrete v) (F : Set (Set (grGL n K))) (hc : F.Countable)
    (hp : ∀ W ∈ F, grRect W) (B : ℝ) (hb : 0 ≤ B)
    (hF : ∀ W ∈ F, ∀ i, ∀ x ∈ W, ∀ y ∈ W, |grDC v i x - grDC v i y| ≤ B) :
    GrLevel (grLD (grLL (grEntry v))) 1 F := by
  apply grThickLevel (grLLPL hn hv) (grUSub n K) _ hc hb
  · intro W
    obtain ⟨V,hD,hV⟩ := hp _ W.property
    by_cases he : V.Nonempty
    · obtain ⟨z,hz⟩ := he
      let D := (fun a => z⁻¹*a) '' V
      refine ⟨z,D,?_,?_⟩
      · have sub : V ⊆ W.val := fun a ha => (hV _).mpr
          ⟨a,ha,1,(grUSub n K).one_mem,mul_one _⟩
        rintro _ ⟨a,ha,rfl⟩
        exact grDCeq hn hv (hD _ hz) (hD _ ha)
          (fun i => hF _ W.property i z (sub hz) a (sub ha))
      · intro x
        rw [hV]
        constructor
        · rintro ⟨a,ha,u,hu,rfl⟩
          have hd := grDiagMul (grDiagInv (hD _ hz)) (hD _ ha)
          exact ⟨(z⁻¹*a)*u*(z⁻¹*a)⁻¹,grDiagNormal hd hu,z⁻¹*a,⟨a,ha,rfl⟩,
            by rw [inv_mul_cancel_right,mul_assoc]⟩
        · rintro ⟨u,hu,_,⟨a,ha,rfl⟩,heq⟩
          have hd := grDiagMul (grDiagInv (hD _ hz)) (hD _ ha)
          have hu' : grU ((z⁻¹*a)⁻¹*u*(z⁻¹*a)) := by
            simpa only [inv_inv] using grDiagNormal (grDiagInv hd) (show grU u from hu)
          refine ⟨a,ha,_,hu',?_⟩
          calc
            _ = z*(u*(z⁻¹*a)) := by simp [mul_assoc]
            _ = x := by rw [heq,mul_inv_cancel_left]
    · rw [Set.not_nonempty_iff_eq_empty.mp he] at hV
      refine ⟨1,∅,by simp,fun x => ?_⟩
      simp [hV,grThick]
  · intro t ht
    exact ⟨grGaugeSub hv t,fun _ h => h.1.1,fun _ h => grGaugeContains hn hv ht h,
      n*t,fun _ h => grGaugeRadius hn hv ht h⟩

theorem prove_claim_43 : claim_43 := by
  intro K _ n hn v hv p hp
  let T := {g : grGL n K | grT p g}
  have hT : grRect T := by
    refine ⟨{g | grD p g},fun _ h => h.1,fun x => ?_⟩
    exact ⟨fun ⟨a,u,ha,hu,h⟩ => ⟨a,ha,u,hu,h⟩,
      fun ⟨a,ha,u,hu,h⟩ => ⟨a,u,ha,hu,h⟩⟩
  have h := grStripLevel (grDC (n:=n) v) grRect
    (fun i W hW x hx y hy => grDCLip hv (grRectUp hW hx) (grRectUp hW hy) i)
    (grRectStrip v) (grRectBase hn hv) Finset.univ {T} (Set.countable_singleton _)
    (fun _ hw => (Set.mem_singleton_iff.mp hw).symm ▸ hT) 0 le_rfl (by simp)
  simpa [grClassAt,T] using h

def grWeight {G : Type} [Group G] (p : G →* (ℕ → grZ)) (l : G → ℝ) : Prop :=
  ∀ x : G, ∀ N : ℕ, (∀ i, N ≤ i → p x i = 1) →
    l x = ∑ i ∈ Finset.range N, ((i:ℝ)+1)*|((p x i).toAdd:ℝ)|

def grFSFirst {G : Type} [Group G] (p : G →* (ℕ → grZ)) (n : ℕ) : Subgroup G where
  carrier := {x | ∀ i : ℕ, n ≤ i → p x i = 1}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy i hi
    rw [map_mul,Pi.mul_apply,hx i hi,hy i hi,mul_one]
  inv_mem' := by
    intro x hx i hi
    rw [map_inv,Pi.inv_apply,hx i hi,inv_one]

def grFSFirstCosets {G : Type} [Group G] (p : G →* (ℕ → grZ)) (n : ℕ) : Set (Set G) :=
  Set.range (fun x : G => {y | x⁻¹*y ∈ grFSFirst p n})

def grIsCover {G : Type} [Group G] (l : G → ℝ) (C : Set (Set G)) (r : ℝ) : Prop :=
  (∀ x, ∃ W ∈ C, x ∈ W) ∧
   ∀ W ∈ C, ∀ V ∈ C, W ≠ V → ∀ x ∈ W, ∀ y ∈ V, r ≤ grLD l x y

def claim_7 : Prop :=
  ∀ G [Group G] [Countable G], ∀ p : G →* (ℕ → grZ),
    grDirect (fun _ => grZ) G p →
    ∀ l : G → ℝ, grLength l → grWeight p l →
      grClassAt (grLD l) Set.univ Ordinal.omega0 ∧
      (∀ r : ℝ, 0 < r → ∀ n : ℕ, r < n →
        grIsCover l (grFSFirstCosets p n) r ∧ GrLevel (grLD l) n (grFSFirstCosets p n)) ∧
      ¬ grFAD (grLD l) ∧ ¬ ∃ n : ℕ, grClassAt (grLD l) Set.univ n

lemma grSumOmega {G : Type} [Group G] [Countable G] {p : G →* (ℕ → grZ)}
    (hp : grDirect (fun _ => grZ) G p) {l : G → ℝ} (hl : grLength l) :
    grClassAt (grLD l) Set.univ Ordinal.omega0 := by
  apply grChangeAt _ hl
  apply grSupportBound (fun _ => grZ) p hp.1 (fun x => (hp.2 _).mp ⟨x,rfl⟩)
    (Ordinal.omega0_pos)
  intro S hS
  letI : Finite S := hS.to_subtype
  exact ⟨_,Ordinal.natCast_lt_omega0 _,grZPow S⟩

lemma grWeightLow {G : Type} [Group G] {p : G →* (ℕ → grZ)}
    (hp : grDirect (fun _ => grZ) G p) {l : G → ℝ} (hw : grWeight p l)
    (x : G) (i : ℕ) (hi : p x i ≠ 1) : (i:ℝ)+1 ≤ l x := by
  obtain ⟨m,hm⟩ := ((hp.2 _).mp ⟨x,rfl⟩).bddAbove
  have h : ∀ j, m+1 ≤ j → p x j = 1 := by
    intro j hj
    by_contra he
    exact (not_le.mpr hj) (hm (show j ∈ {i | p x i ≠ 1} from he))
  have hy : (p x i).toAdd ≠ 0 := fun e => hi (congrArg Multiplicative.ofAdd e)
  have he : (1:ℝ) ≤ |((p x i).toAdd:ℝ)| := by
    have h1 : 1 ≤ |(p x i).toAdd| := Int.add_one_le_of_lt (abs_pos.mpr hy)
    exact_mod_cast h1
  rw [hw _ _ h]
  refine (le_mul_of_one_le_right (by positivity : 0 ≤ (i:ℝ)+1) he).trans ?_
  apply Finset.single_le_sum (f:=fun j : ℕ => ((j:ℝ)+1)*|((p x j).toAdd:ℝ)|)
  · intro j _
    positivity
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hm (show i ∈ {i | p x i ≠ 1} from hi)))

lemma grCosetCover {G : Type} [Group G] {p : G →* (ℕ → grZ)}
    (hp : grDirect (fun _ => grZ) G p) {l : G → ℝ} (hw : grWeight p l)
    {r : ℝ} {n : ℕ} (hn : r < n) : grIsCover l (grFSFirstCosets p n) r := by
  let H := grFSFirst p n
  let C := fun x : G => {y | x⁻¹*y ∈ H}
  refine ⟨fun x => ⟨C x,⟨x,rfl⟩,by simp [C]⟩,?_⟩
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ ne x hx y hy
  have h0 : x⁻¹*y ∉ H := by
    intro h
    have h1 : a⁻¹*b ∈ H := by
      simpa [mul_assoc] using H.mul_mem (H.mul_mem hx h) (H.inv_mem hy)
    apply ne
    ext z
    constructor
    · intro hz
      simpa [mul_assoc] using H.mul_mem (H.inv_mem h1) hz
    · intro hz
      simpa [mul_assoc] using H.mul_mem h1 hz
  change ¬ (∀ i, n ≤ i → p (x⁻¹*y) i = 1) at h0
  push Not at h0
  obtain ⟨i,hi,he⟩ := h0
  have he' : (n:ℝ) ≤ i := by exact_mod_cast hi
  unfold grLD
  linarith [grWeightLow hp hw _ _ he]

lemma grCosetRank {G : Type} [Group G] [Countable G] {p : G →* (ℕ → grZ)}
    (hp : grDirect (fun _ => grZ) G p) {l : G → ℝ} (hl : grLength l)
    (n : ℕ) : GrLevel (grLD l) n (grFSFirstCosets p n) := by
  let H := grFSFirst p n
  let q : H →* (Fin n → grZ) := {
    toFun := fun x i => p x.val i.val
    map_one' := by ext; simp
    map_mul' := by intros; funext; simp }
  have hq : Function.Injective q := by
    intro x y he
    apply Subtype.ext
    apply hp.1
    funext i
    by_cases hi : i < n
    · exact congrFun he ⟨i,hi⟩
    · rw [x.property i (le_of_not_gt hi),y.property i (le_of_not_gt hi)]
  have hH : grRank H n := grEmbAt q hq (by simpa using grZPow (Fin n))
  have hd : ∀ x, grLD l x x = 0 := fun x => by simp [grLD,hl.1.2.1]
  have h0 := grNearAt hl H hH H ⟨0,le_rfl,fun x hx => ⟨⟨x,hx⟩,(hd _).le⟩⟩
  apply grSame hd h0 (Set.countable_range _)
  rintro _ ⟨a,rfl⟩
  exact ⟨H,rfl,fun x => ⟨a⁻¹*x.val,x.property⟩,fun x y => (grLDinv l a⁻¹ x.val y.val).symm⟩

def claim_10 : Prop :=
  ∀ ρ : ℝ → ℝ, rrCtrl ρ → ∀ r : ℝ, 0 < r → ∃ s : ℝ, 0 < s ∧
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (A : RrFam X) (B : RrFam Y),
    A.Countable → B.Countable → ∀ F, rrMaps A B F →
    (∀ f ∈ F, ∀ x y : f.src, dist (f.fn x).val (f.fn y).val ≤ ρ (dist x.val y.val)) →
    ∀ C D : RrFam Y, C.Countable → D.Countable → rrSub C B → rrSub D B → rrStep s 1 D C →
      rrStep r 1 (rrPull F D) (rrPull F C)

theorem prove_claim_10 : claim_10 := by
  intro ρ hρ r hr
  refine ⟨ρ r + 1,by linarith [hρ.2 _ hr.le],?_⟩
  intro X Y _ _ A B ha hb F hf he C D hc hd hs ht h
  apply rrPullStep h
  intro f hF x y hy
  by_contra! hlt
  exact (lt_add_one _).not_ge (hy.trans ((he f hF x y).trans (hρ.1 hlt.le)))

def rrLower {X Y : Type} [MetricSpace X] [MetricSpace Y] (F : Set (RrMap X Y)) : Prop :=
  ∃ δ : ℝ → ℝ, rrCtrl δ ∧ (∀ r, ∃ s, 0 ≤ s ∧ r < δ s) ∧
    ∀ f ∈ F, ∀ x y : f.src, δ (dist x.val y.val) ≤ dist (f.fn x).val (f.fn y).val

def rrMembers77 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (A : RrFam X) (B : RrFam Y),
    A.Countable → B.Countable → ∀ F, rrMaps A B F →
    ∀ C : RrFam Y, C.Countable → rrSub C B → rrSub (rrPull F C) A

theorem rrMembers77Proof : rrMembers77 := by
  intro X Y _ _ A B ha hb F h C hc hC
  rintro _ ⟨f,hf,V,hv,rfl⟩
  exact ⟨_,(h.1 f hf).1,fun _ hx => (by obtain ⟨hh,_⟩ := hx; exact hh)⟩

def claim_11 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (A : RrFam X) (B : RrFam Y),
    A.Countable → B.Countable → ∀ F, rrMaps A B F → rrLower F →
    ∀ C : RrFam Y, C.Countable → rrSub C B → rrBound C →
    rrSub (rrPull F C) A ∧ rrBound (rrPull F C)

theorem prove_claim_11 : claim_11 := by
  intro X Y _ _ A B ha hb F h H C hc hC hB
  refine ⟨rrMembers77Proof X Y A B ha hb F h C hc hC,?_⟩
  obtain ⟨δ,hδ,hp,he⟩ := H
  obtain ⟨r,hr⟩ := hB
  obtain ⟨s,_,hs⟩ := hp r
  refine ⟨s,?_⟩
  rintro _ ⟨f,hf,W,hw,rfl⟩ x ⟨hx,h1⟩ y ⟨hy,h2⟩
  by_contra! hh
  exact hs.not_ge ((hδ.1 hh.le).trans ((he f hf ⟨x,hx⟩ ⟨y,hy⟩).trans (hr W hw _ h1 _ h2)))

def claim_78 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (A : RrFam X) (B : RrFam Y),
    A.Countable → B.Countable → ∀ F, rrMaps A B F → rrEmb F → ¬ rrBound A →
    ∀ ρ : ℝ → ℝ, rrCtrl ρ →
    (∀ f ∈ F, ∀ x y : f.src, dist (f.fn x).val (f.fn y).val ≤ ρ (dist x.val y.val)) →
    ∀ r, ∃ s, 0 ≤ s ∧ r < ρ s

theorem prove_claim_78 : claim_78 := by
  intro X Y _ _ A B ha hb F h H hu ρ hρ he r
  obtain ⟨δ,hδ,hp,hL⟩ := H.2
  obtain ⟨s,_,hs⟩ := hp r
  unfold rrBound at hu
  push Not at hu
  obtain ⟨W,hW,x,hx,y,hy,hxy⟩ := hu s
  obtain ⟨f,hf,rfl⟩ := h.2 W hW
  exact ⟨dist x y,dist_nonneg,hs.trans_le ((hδ.1 hxy.le).trans
    ((hL f hf ⟨x,hx⟩ ⟨y,hy⟩).trans (he f hf _ _)))⟩

def rrDim {X : Type} [MetricSpace X] (A : RrFam X) (n : ℕ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ B : RrFam X, B.Countable ∧ rrStep r n A B ∧ rrBound B

def claim_76 : Prop :=
  ∀ (X : Type) [MetricSpace X] (A : RrFam X), A.Countable → rrDim A 1 → rrFDC false A

theorem prove_claim_76 : claim_76 := by
  intro X _ A ha h
  refine ⟨1,rrDec zero_lt_one (Or.inr rfl) ?_⟩
  intro r hr
  obtain ⟨B,hb,hs,hB⟩ := h r hr
  exact ⟨0,zero_lt_one,B,hb,hs,RrLevel.bounded hB⟩

def claim_80 : Prop :=
  ∀ (X : Type) [MetricSpace X] [DiscreteTopology X],
    ProperSpace X ↔ ∀ x : X, ∀ r : ℝ, {y | dist x y ≤ r}.Finite

theorem prove_claim_80 : claim_80 := by
  intro X _ _
  constructor
  · intro hp x r
    simpa [Metric.closedBall,dist_comm] using (isCompact_closedBall x r).finite_of_discrete
  · intro h
    exact ⟨fun x r => by simpa [Metric.closedBall,dist_comm] using (h x r).isCompact⟩

def claim_82 : Prop := ∀ X : GrSpace, ∀ o p : X.X, grHyper X o ↔ grHyper X p

lemma grHyperBase {X : GrSpace} {o : X.X} (h : grHyper X o) (p : X.X) : grHyper X p := by
  intro x y z
  have h1 := h x y z
  have h2 := h y x p
  have h3 := h y z p
  have h4 := h x p z
  unfold grProd at *
  rw [X.comm y x] at h2
  rw [X.comm p z] at h4
  by_contra! he
  obtain ⟨e1,e2⟩ := lt_min_iff.mp he
  rcases min_le_iff.mp h1 with a|a <;> rcases min_le_iff.mp h2 with b|b <;>
    rcases min_le_iff.mp h3 with c|c <;> rcases min_le_iff.mp h4 with d|d <;> linarith

theorem prove_claim_82 : claim_82 := by
  intro X o p
  exact ⟨fun h => grHyperBase h p, fun h => grHyperBase h o⟩

abbrev grTails {X : Type} (x : X) := {F : Finset X // x ∈ F}

def claim_25 : Prop :=
  ∀ (X : Type) [MetricSpace X] (x : X), ∃ T : Filter (grTails x),
    (∀ A, A ∈ T ↔ ∃ F : grTails x, ∀ G : grTails x, F.val ⊆ G.val → G ∈ A) ∧
    (∃ U : Ultrafilter (grTails x), (U : Filter (grTails x)) ≤ T) ∧
    (∀ U : Ultrafilter (grTails x), (U : Filter (grTails x)) ≤ T →
      ∀ f : grTails x → ℝ, ∀ r : ℝ, Filter.Tendsto f Filter.atTop (nhds r) →
       Filter.Tendsto f (U : Filter (grTails x)) (nhds r))

theorem prove_claim_25 : claim_25 := by
  classical
  intro X _ x
  letI : Nonempty (grTails x) := ⟨⟨{x},by simp⟩⟩
  letI : IsDirected (grTails x) (· ≤ ·) :=
    ⟨fun a b => ⟨⟨a.val ∪ b.val,Finset.mem_union_left _ a.property⟩,
      Finset.subset_union_left,Finset.subset_union_right⟩⟩
  exact ⟨Filter.atTop,fun _ => Filter.mem_atTop_sets,
    ⟨Ultrafilter.of _,Ultrafilter.of_le _⟩,fun U hu f r h => h.mono_left hu⟩

def grBallBound {X : Type} [MetricSpace X] (N : ℝ → ℕ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ x : X, ∃ F : Finset X, F.card ≤ N r ∧ ∀ y, dist x y ≤ r → y ∈ F

def claim_88 : Prop :=
  ∀ (X : Type) [MetricSpace X], ∀ d : ℝ, 0 ≤ d →
    (∀ N, grBallBound (X:=X) N → ∀ t ∈ grRF d (Set.univ : Set X),
      t.card ≤ if d = 0 then 1 else N d) ∧
    ((∀ x : X, ∀ r : ℝ, {y | dist x y ≤ r}.Finite) →
        ∀ x : X, {t | t ∈ grRF d Set.univ ∧ x ∈ t}.Finite)

theorem prove_claim_88 : claim_88 := by
  classical
  intro X _ d hd
  constructor
  · intro N hN t ht
    obtain ⟨x,hx⟩ := ht.1
    split
    · next e =>
      have hh : t ⊆ {x} := by
        intro y hy
        exact Finset.mem_singleton.mpr (dist_eq_zero.mp (le_antisymm ((ht.2.2 _ hy _ hx).trans e.le) dist_nonneg))
      simpa using Finset.card_le_card hh
    · next e =>
      obtain ⟨F,hF,h⟩ := hN d (lt_of_le_of_ne hd (Ne.symm e)) x
      exact (Finset.card_le_card (show t ⊆ F from fun y hy => h _ (ht.2.2 _ hx _ hy))).trans hF
  · intro h x
    apply ((h x d).toFinset.powerset).finite_toSet.subset
    intro t ht
    apply Finset.mem_powerset.mpr
    intro y hy
    exact (h x d).mem_toFinset.mpr (ht.1.2.2 x ht.2 y hy)

def grFamRF {X : Type} [MetricSpace X] (d : ℝ) (C : Set (Set X)) : Set (Finset X) :=
  {t | ∃ U ∈ C, t ∈ grRF d U}

def grRelFam {X : Type} [MetricSpace X] (a b : ℝ) (C W : Set (Set X)) :=
  grFamRF a C ∪ grFamRF b W

def grPairwise {X : Type} (C D : Set (Set X)) : Set (Set X) :=
  {E | ∃ U ∈ C, ∃ V ∈ D, U ∩ V = E}

def claim_96 : Prop :=
  ∀ (X : Type) [MetricSpace X], grRipsAdm X → ∀ d : ℝ, 0 ≤ d →
    ∀ C : Set (Set X), C.Countable →
      (∀ U ∈ C, ∀ V ∈ C, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, d ≤ dist x y) →
    grFamRF d C = grRF d (⋃₀ C)

theorem refute_claim_96 : ¬ claim_96 := by
  classical
  let X := ↥({0,1} : Set ℤ)
  let a : X := ⟨0,by simp⟩
  let b : X := ⟨1,by simp⟩
  have ab : a ≠ b := fun e => (by norm_num : (0:ℤ) ≠ 1) (congrArg Subtype.val e)
  have ad : grRipsAdm X := by
    refine ⟨fun x r => Set.toFinite _,?_⟩
    intro x y h
    exact Int.pairwise_one_le_dist (fun e => h (Subtype.ext e))
  let C := Set.range (fun x : X => ({x} : Set X))
  intro h
  have eq := h X ad 1 zero_le_one C (Set.countable_range _) (by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he u hu v hv
    rw [Set.mem_singleton_iff.mp hu,Set.mem_singleton_iff.mp hv]
    exact ad.2 _ _ (fun e => he (congrArg (fun z => ({z} : Set X)) e)))
  have hit : ({a,b} : Finset X) ∈ grRF 1 (⋃₀ C) := by
    refine ⟨⟨a,by simp⟩,fun x _ => Set.mem_sUnion.mpr ⟨{x},⟨x,rfl⟩,rfl⟩,?_⟩
    have d : dist a b = 1 := by
      change dist (0:ℤ) 1 = 1
      norm_num [Int.dist_eq]
    intro x hx y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx,hy]
    · simp
    · exact d.le
    · rw [dist_comm]; exact d.le
    · simp
  rw [← eq] at hit
  obtain ⟨_,⟨c,rfl⟩,ht⟩ := hit
  exact ab ((Set.mem_singleton_iff.mp (ht.2.1 a (by simp))).trans
    (Set.mem_singleton_iff.mp (ht.2.1 b (by simp))).symm)

def claim_97 : Prop :=
  ∀ (X : Type) [MetricSpace X], grRipsAdm X → ∀ d : ℝ, 0 ≤ d →
    ∀ C D : Set (Set X), C.Countable → D.Countable →
    grFamRF d (C ∪ D) = grFamRF d C ∪ grFamRF d D ∧
    grFamRF d (grPairwise C D) = grFamRF d C ∩ grFamRF d D

theorem prove_claim_97 : claim_97 := by
  intro X _ h d hd C D hc hh
  constructor
  · ext t
    constructor
    · rintro ⟨U,hu|hu,ht⟩
      · exact Or.inl ⟨U,hu,ht⟩
      · exact Or.inr ⟨U,hu,ht⟩
    · rintro (⟨U,hu,ht⟩|⟨U,hu,ht⟩)
      · exact ⟨U,Or.inl hu,ht⟩
      · exact ⟨U,Or.inr hu,ht⟩
  · ext t
    constructor
    · rintro ⟨_,⟨U,hu,V,hv,rfl⟩,ht⟩
      exact ⟨⟨U,hu,grRFMono Set.inter_subset_left d ht⟩,
        ⟨V,hv,grRFMono Set.inter_subset_right d ht⟩⟩
    · rintro ⟨⟨U,hu,ht⟩,⟨V,hv,hs⟩⟩
      exact ⟨U ∩ V,⟨U,hu,V,hv,rfl⟩,ht.1,fun x hx => ⟨ht.2.1 x hx,hs.2.1 x hx⟩,ht.2.2⟩

def claim_98 : Prop :=
  ∀ (X : Type) [MetricSpace X], grRipsAdm X → ∀ a : ℝ, 1 ≤ a → ∀ S : Set X,
    grRel a a S = grRF a Set.univ ∧
    ∀ C W : Set (Set X), C.Countable → W.Countable → (∀ U ∈ W, U ⊆ S) →
      grRelFam a a C W = grFamRF a (C ∪ W)

theorem prove_claim_98 : claim_98 := by
  intro X _ h a ha S
  exact ⟨Set.union_eq_self_of_subset_right (grRFMono (Set.subset_univ _) a),
    fun C W hc hw _ => (prove_claim_97 X h a (zero_le_one.trans ha) C W hc hw).1.symm⟩

def claim_99 : Prop :=
  ∀ (X : Type) [MetricSpace X], grRipsAdm X → ∀ a b : ℝ, 1 ≤ a → a ≤ b →
   ∀ S : Set X, ∀ C D W : Set (Set X), C.Countable → D.Countable → W.Countable →
    (∀ U ∈ W, U ⊆ S) →
    grRelFam a b (C ∪ D) W = grRelFam a b C W ∪ grRelFam a b D W ∧
    grRelFam a b (grPairwise C D) W = grRelFam a b C W ∩ grRelFam a b D W

theorem prove_claim_99 : claim_99 := by
  intro X _ h a b ha hb S C D W hc hd hw hW
  obtain ⟨h1,h2⟩ := prove_claim_97 X h a (zero_le_one.trans ha) C D hc hd
  unfold grRelFam
  rw [h1,h2]
  constructor <;> ext t <;> simp only [Set.mem_union, Set.mem_inter_iff] <;> tauto

def grBelow {T : Set (List ℕ)} (v w : T) : Prop :=
  ∃ t : List ℕ, t ≠ [] ∧ v.val = t ++ w.val

def grTree (T : Set (List ℕ)) : Prop :=
  [] ∈ T ∧ (∀ k s, k::s ∈ T → s ∈ T) ∧
  (∀ s ∈ T, (∃ k, k::s ∈ T) → ∀ k, k::s ∈ T) ∧
  WellFounded (@grBelow T)

def grOrdCount (a : Ordinal.{0}) : Prop := (Set.Iio a).Countable

def claim_4 : Prop :=
  ∀ T : Set (List ℕ), grTree T → ∃ α : T → Ordinal.{0},
    (∀ v, grOrdCount (α v)) ∧
    (∀ v, (∀ k, k::v.val ∉ T) → α v = 0) ∧
    ∀ v, (∃ k, k::v.val ∈ T) →
      α v = ⨆ w : {w : T // grBelow w v}, α w.val + 1

theorem prove_claim_4 : claim_4 := by
  intro T h
  letI : WellFounded (@grBelow T) := h.2.2.2
  let f := WellFounded.rank (@grBelow T)
  refine ⟨f,?_,?_,?_⟩
  · intro v
    exact (Set.countable_range f).mono (fun b hb =>
      WellFounded.mem_range_rank_of_le (show b ≤ f v from (show b < f v from hb).le))
  · intro v hv
    apply le_antisymm _ zero_le
    change WellFounded.rank (@grBelow T) v ≤ 0
    rw [WellFounded.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨w,t,ht,he⟩
    have hw : t ++ v.val ∈ T := he ▸ w.property
    exfalso
    clear he w
    induction t with
    | nil => exact ht rfl
    | cons i s ih =>
      cases s with
      | nil => exact hv i hw
      | cons j s => exact ih (by simp) (h.2.1 i _ hw)
  · intro v _
    exact WellFounded.rank_eq (@grBelow T) v

inductive RrTree {X : Type} [MetricSpace X] : RrFam X → Prop
  | leaf {A : RrFam X} : rrBound A → RrTree A
  | node {A : RrFam X} (B : ℕ → RrFam X) :
     (∀ k, (B k).Countable ∧ rrStep ((k:ℝ)+1) 1 A (B k)) →
     (∀ k, RrTree (B k)) → RrTree A

def rrMinimal {X : Type} [MetricSpace X] (A : RrFam X) : Prop :=
  ∀ D : RrFam X → Prop, (∀ B : RrFam X, B.Countable → rrBound B → D B) →
    (∀ B : RrFam X, B.Countable →
      (∀ r : ℝ, 0 < r → ∃ C : RrFam X, C.Countable ∧ rrStep r 1 B C ∧ D C) → D B) → D A

def claim_5 : Prop :=
  ∀ (X : Type) [MetricSpace X] (A : RrFam X), A.Countable →
    (rrMinimal A ↔ RrTree A) ∧
    (RrTree A ↔ ∃ α, grOrdCount α ∧ RrLevel false α A)

lemma rrMinTree {X : Type} [MetricSpace X] {A : RrFam X} (h : rrMinimal A) : RrTree A := by
  apply h RrTree (fun _ _ => RrTree.leaf)
  intro B _ hB
  choose C hc hs hC using fun k : ℕ => hB (k+1) (by positivity)
  exact RrTree.node C (fun k => ⟨hc k,hs k⟩) hC

lemma rrTreeOrd {X : Type} [MetricSpace X] {A : RrFam X} (h : RrTree A) :
    ∃ α, grOrdCount α ∧ RrLevel false α A := by
  induction h with
  | leaf hb =>
    refine ⟨0,?_,RrLevel.bounded hb⟩
    exact (Set.countable_empty).mono (fun a ha => False.elim (not_lt_of_ge (zero_le : (0 : Ordinal.{0}) ≤ a) ha))
  | @node A B hB _ ih =>
    choose f hc hf using ih
    let α := ⨆ k : ℕ, Order.succ (f k)
    have ht : ∀ k, f k < α :=
      fun k => (Order.lt_succ _).trans_le (Ordinal.le_iSup _ k)
    refine ⟨α,?_,rrDec (zero_le.trans_lt (ht 0)) (Or.inr rfl) ?_⟩
    · have hU : (⋃ k, insert (f k) (Set.Iio (f k))).Countable :=
        Set.countable_iUnion (fun k => (hc k).insert _)
      apply hU.mono
      intro a ha
      obtain ⟨k,hk⟩ := Ordinal.lt_iSup_iff.mp (show a < ⨆ k : ℕ, Order.succ (f k) from ha)
      exact Set.mem_iUnion.mpr ⟨k,(Order.lt_succ_iff.mp hk).eq_or_lt⟩
    · intro r hr
      obtain ⟨k,hk⟩ := exists_nat_gt r
      refine ⟨f k,ht k,B k,(hB k).1,?_,hf k⟩
      intro W hw
      obtain ⟨C,h,h1,h2⟩ := (hB k).2 _ hw
      exact ⟨C,h,h1,fun i U hu V hv e x hx y hy =>
        (show r ≤ (k:ℝ)+1 by linarith).trans (h2 i U hu V hv e x hx y hy)⟩

lemma rrOrdMin {X : Type} [MetricSpace X] {A : RrFam X} {a : Ordinal.{0}}
    (h : RrLevel false a A) (ha : A.Countable) : rrMinimal A := by
  intro D bd step
  induction h with
  | bounded hb => exact bd _ ha hb
  | @split B α hp n hn β C hs ht ih =>
    have en := hn.resolve_left (by decide)
    subst n
    refine step B ha ?_
    intro r hr
    exact ⟨C r,(hs r hr).2.1,(hs r hr).2.2,ih _ hr (hs r hr).2.1⟩

theorem prove_claim_5 : claim_5 := by
  intro X _ A ha
  have hm : (∃ α, grOrdCount α ∧ RrLevel false α A) → rrMinimal A :=
    fun ⟨_,_,h⟩ => rrOrdMin h ha
  exact ⟨⟨rrMinTree,fun h => hm (rrTreeOrd h)⟩,
    ⟨rrTreeOrd,fun h => rrMinTree (hm h)⟩⟩

def claim_3 : Prop :=
  (∀ (X : Type) [MetricSpace X] (A : RrFam X), A.Countable →
    ((∃ n, rrDim A n) → rrFDC true A) ∧ (rrFDC false A → rrFDC true A)) ∧
  (∀ (X : Type) [MetricSpace X] [ProperSpace X], grFAD (X:=X) dist → grFDCat dist (Set.univ : Set X))

lemma rrWeakConsequences {X : Type} [MetricSpace X] (A : RrFam X) (ha : A.Countable) :
    ((∃ n, rrDim A n) → rrFDC true A) ∧ (rrFDC false A → rrFDC true A) := by
  constructor
  · rintro ⟨n,h⟩
    refine ⟨1,rrDec zero_lt_one (n:=n) (Or.inl rfl) ?_⟩
    intro r hr
    obtain ⟨B,hb,hs,hB⟩ := h r hr
    exact ⟨0,zero_lt_one,B,hb,hs,RrLevel.bounded hB⟩
  · rintro ⟨a,h⟩
    refine ⟨a,?_⟩
    clear ha
    induction h with
    | bounded hb => exact RrLevel.bounded hb
    | split hp n hn β C hs ht ih => exact RrLevel.split hp n (Or.inl rfl) β C hs ih

/- Theorem 4.1 combines unrestricted covers in (2.1) with the
   countable metric families used in the definition of the hierarchy. -/
def claim_24 : Prop :=
  ∀ (X : Type) [MetricSpace X],
    (grFAD (X:=X) dist ↔ ∃ n : ℕ, RrLevel false n {(Set.univ : Set X)}) ∧
    (grFAD (X:=X) dist → rrFDC false {(Set.univ : Set X)})

noncomputable def grAvg {X : Type} (f : X → ℝ) (x : GrPoint X) :=
  ∑ i ∈ x.w.support, x.w i * f i

lemma grAvgShift {X : Type} (f : X → ℝ) (x : GrPoint X)
    (U : Finset X) (h : x.w.support ⊆ U) (a : ℝ) :
    ∑ i ∈ U, x.w i * (f i - a) = grAvg f x - a := by
  have e : ∑ i ∈ x.w.support, x.w i * (f i - a) = ∑ i ∈ U, x.w i * (f i - a) := by
    apply Finset.sum_subset h
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi,zero_mul]
  rw [← e]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,x.total,one_mul,grAvg]

lemma grAvgConst {X : Type} (f : X → ℝ) (x : GrPoint X) {a : ℝ}
    (h : ∀ i ∈ x.w.support, f i = a) : grAvg f x = a := by
  unfold grAvg
  calc
    _ = ∑ i ∈ x.w.support, x.w i * a :=
      Finset.sum_congr rfl (fun i hi => by rw [h i hi])
    _ = a := by rw [← Finset.sum_mul,x.total,one_mul]

lemma grAvgLe {X : Type} (f : X → ℝ) (x : GrPoint X) {a : ℝ}
    (h : ∀ i ∈ x.w.support, f i ≤ a) : grAvg f x ≤ a := by
  unfold grAvg
  calc
    _ ≤ ∑ i ∈ x.w.support, x.w i * a :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (x.pos i))
    _ = a := by rw [← Finset.sum_mul,x.total,one_mul]

lemma grAvgV {X : Type} (f : X → ℝ) (x : X) : grAvg f (grRV x) = f x := by
  apply grAvgConst
  intro i hi
  rw [grRVSupport,Finset.mem_singleton] at hi
  rw [hi]

lemma grSegCoord {X : Type} (x y : GrPoint X) {i : X}
    (hi : i ∈ x.w.support ∪ y.w.support) :
    |y.w i - x.w i| ≤ 2*grEuclidSeg x y := by
  let s := ∑ j ∈ x.w.support ∪ y.w.support, (x.w j - y.w j)^2
  have h : (x.w i - y.w i)^2 ≤ s :=
    Finset.single_le_sum (f:=fun j => (x.w j - y.w j)^2) (fun j _ => sq_nonneg _) hi
  rw [abs_sub_comm]
  change _ ≤ 2*Real.sqrt (s/2)
  have hs : 0 ≤ s := (sq_nonneg _).trans h
  have e := Real.sq_sqrt (show 0 ≤ s/2 by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith

lemma grAvgSeg {X : Type} (x y : GrPoint X) (t : Finset X)
    (hx : x.w.support ⊆ t) (hy : y.w.support ⊆ t)
    (f : X → ℝ) {a c : ℝ} (ha : 0 ≤ a) {n : ℕ}
    (ht : t.card ≤ n+1) (hc : ∀ i ∈ t, |f i - c| ≤ a) :
    grAvg f y - grAvg f x ≤ a*(2*((n:ℝ)+1))*grEuclidSeg x y := by
  classical
  let U := x.w.support ∪ y.w.support
  have hu : U ⊆ t := Finset.union_subset hx hy
  have hcard : (U.card:ℝ) ≤ (n:ℝ)+1 := by
    exact_mod_cast (Finset.card_le_card hu).trans ht
  have hl : 0 ≤ grEuclidSeg x y := Real.sqrt_nonneg _
  calc
    _ = (grAvg f y - c) - (grAvg f x - c) := by ring
    _ = ∑ i ∈ U, (y.w i - x.w i) * (f i - c) := by
      rw [← grAvgShift f y U Finset.subset_union_right c,
        ← grAvgShift f x U Finset.subset_union_left c, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => (sub_mul _ _ _).symm)
    _ ≤ ∑ _i ∈ U, 2*grEuclidSeg x y*a := by
      apply Finset.sum_le_sum
      intro i hi
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul (grSegCoord x y hi) (hc i (hu hi)) (abs_nonneg _) (by positivity)
    _ = (U.card:ℝ)*(2*grEuclidSeg x y*a) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((n:ℝ)+1)*(2*grEuclidSeg x y*a) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

def grUnitDim {X : Type} (K : Set (Finset X)) (n : ℕ) : Prop :=
  ∀ t ∈ K, t.card ≤ n+1

lemma grAvgChain {X : Type} (K : Set (Finset X)) (f : X → ℝ) {a : ℝ}
    (ha : 0 ≤ a) {n : ℕ}
    (h : ∀ t ∈ K, (t.card ≤ n+1 ∧ ∃ c : ℝ, ∀ i ∈ t, |f i - c| ≤ a) ∨
                    ∃ c : ℝ, ∀ i ∈ t, f i = c)
    {x y : GrPoint X} {r : ℝ} (q : GrChain K x y r) :
    grAvg f y - grAvg f x ≤ a*(2*((n:ℝ)+1))*r := by
  induction q with
  | refl _ => simp
  | @step y z t r _ ht hy hz ih =>
    have hl : grAvg f z - grAvg f y ≤ a*(2*((n:ℝ)+1))*grEuclidSeg y z := by
      rcases h _ ht with ⟨hT,c,hc⟩ | ⟨c,hc⟩
      · exact grAvgSeg y z t hy hz f ha hT hc
      · rw [grAvgConst f z (fun i hi => hc i (hz hi)),grAvgConst f y (fun i hi => hc i (hy hi)),sub_self]
        have he : 0 ≤ grEuclidSeg y z := Real.sqrt_nonneg _
        positivity
    rw [mul_add]
    linarith

def grBoundedGeom (X : Type) [MetricSpace X] : Prop :=
   ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ x : X, ∀ s : Finset X,
      (∀ y ∈ s, dist x y ≤ r) → s.card ≤ N

def grDimRF {X : Type} [MetricSpace X] (a : ℝ) (n : ℕ) : Prop :=
  grUnitDim (grRF a (Set.univ : Set X)) n ∧
  ∀ k : ℕ, grUnitDim (grRF a (Set.univ : Set X)) k → n ≤ k

lemma grDimRFexists {X : Type} [MetricSpace X] (h : grBoundedGeom X) {a : ℝ} (ha : 1 ≤ a) :
    ∃ n, grDimRF (X:=X) a n := by
  classical
  have e : ∃ n, grUnitDim (grRF a (Set.univ : Set X)) n := by
    obtain ⟨N,hN⟩ := h a (zero_lt_one.trans_le ha)
    refine ⟨N,?_⟩
    intro t ht
    obtain ⟨x,hx⟩ := ht.1
    exact (hN x t (ht.2.2 _ hx)).trans (Nat.le_succ _)
  exact ⟨Nat.find e,Nat.find_spec e,fun _ hk => Nat.find_min' e hk⟩

def claim_65 : Prop :=
  ∃ α : ℕ → ℝ, (∀ n, 0 < α n) ∧
    ∀ (X : Type) [MetricSpace X], grRipsAdm X → grBoundedGeom X →
    ∀ a : ℝ, 1 ≤ a → ∀ n, grDimRF (X:=X) a n →
    ∀ x y : X, ∀ R : ℝ, grPathLe (grRF a Set.univ) (grRV x) (grRV y) R →
      dist x y ≤ a * α n * R

theorem prove_claim_65 : claim_65 := by
  refine ⟨fun n => 2*((n:ℝ)+1),fun n => by positivity,?_⟩
  intro X _ hx hX a ha n hn x y R h
  let L := a*(2*((n:ℝ)+1))
  have hL : 0 < L := by unfold L; have := zero_lt_one.trans_le ha; positivity
  have hh : ∀ r : ℝ, GrChain (grRF a Set.univ) (grRV x) (grRV y) r → dist x y ≤ L*r := by
    intro r hr
    have q := grAvgChain (grRF a Set.univ) (fun i : X => dist i x) (zero_le_one.trans ha)
      (n:=n) (fun t ht => by
        obtain ⟨z,hz⟩ := ht.1
        exact Or.inl ⟨hn.1 _ ht,dist z x,fun i hi => (abs_dist_sub_le _ _ _).trans (ht.2.2 _ hi _ hz)⟩) hr
    rw [grAvgV,grAvgV,dist_self,sub_zero,dist_comm] at q
    exact q
  change dist x y ≤ L*R
  rw [mul_comm,← div_le_iff₀ hL]
  by_contra! he
  obtain ⟨r,hr,hr'⟩ := h ((dist x y / L - R)/2) (by linarith)
  have ht : dist x y / L ≤ r := (div_le_iff₀ hL).mpr (by rw [mul_comm]; exact hh _ hr)
  linarith

def grComplexN {X : Type} (K D : Set (Finset X)) (ε : ℝ) : Set (GrPoint X) :=
  {x | x ∈ grRealize K ∧ ∀ δ : ℝ, 0 < δ → ∃ y ∈ grRealize D, ∃ r, GrChain K x y r ∧ r ≤ ε+δ}

def grSetN {X : Type} [MetricSpace X] (C : Set X) (r : ℝ) :=
  {z : X | ∃ c ∈ C, dist z c ≤ r}

def grRelOn {X : Type} [MetricSpace X] (a b : ℝ) (V C : Set X) :=
  grRF a V ∪ grRF b C

def claim_68 : Prop :=
  ∃ β : ℕ → ℝ, (∀ n, 1 ≤ β n) ∧
    ∀ (X : Type) [MetricSpace X], grRipsAdm X → grBoundedGeom X →
      ∀ a : ℝ, 1 ≤ a → ∀ n, grDimRF (X:=X) a n →
      ∀ C : Set X, ∀ ε : ℝ, 1 ≤ ε →
      grComplexN (grRF a Set.univ) (grRF a C) ε ⊆
        grRealize (grRF a (grSetN C (a*ε*β n))) ∧
      ∀ b : ℝ, a ≤ b →
        grComplexN (grRel a b C) (grRF b C) ε ⊆
        grRealize (grRelOn a b (grSetN C (a*ε*β n)) C)

lemma grCutDist {X : Type} [MetricSpace X] (z i j : X) (R : ℝ) :
    |min R (dist i z) - min R (dist j z)| ≤ dist i j := by
  have h := abs_le.mp (abs_dist_sub_le i j z)
  rcases le_total R (dist i z) with hi|hi <;> rcases le_total R (dist j z) with hj|hj
  · rw [min_eq_left hi,min_eq_left hj,sub_self,abs_zero]; exact dist_nonneg
  · rw [min_eq_left hi,min_eq_right hj]
    exact abs_le.mpr ⟨by linarith [dist_nonneg (x:=i) (y:=j)],by linarith [h.2]⟩
  · rw [min_eq_right hi,min_eq_left hj]
    exact abs_le.mpr ⟨by linarith [h.1],by linarith [dist_nonneg (x:=i) (y:=j)]⟩
  · rw [min_eq_right hi,min_eq_right hj]; exact abs_dist_sub_le _ _ _

lemma grRelNeighbor {X : Type} [MetricSpace X] {a ε : ℝ} {n : ℕ}
    (ha : 1 ≤ a) (hn : grDimRF (X:=X) a n) (C : Set X)
    (he : 1 ≤ ε) (b : ℝ) :
    grComplexN (grRel a b C) (grRF b C) ε ⊆
        grRealize (grRelOn a b (grSetN C (a*ε*(4*((n:ℝ)+1)+2))) C) := by
  rintro x ⟨⟨t,ht,hx⟩,h⟩
  rcases ht with ht|ht
  · refine ⟨t,Or.inl ⟨ht.1,?_,ht.2.2⟩,hx⟩
    intro z hz
    let R := a*ε*(4*((n:ℝ)+1)+2)
    let f := fun i : X => min R (dist i z)
    by_contra hc
    have hf : ∀ i ∈ C, f i = R := by
      intro i hi
      apply min_eq_left
      rw [dist_comm]
      exact le_of_not_ge (fun hle => hc ⟨i,hi,hle⟩)
    obtain ⟨y,⟨s,hs,hy⟩,r,hr,hr'⟩ := h 1 zero_lt_one
    have hu := grAvgChain (grRel a b C) f (zero_le_one.trans ha) (n:=n) (fun q hq => by
      rcases hq with hu|hu
      · obtain ⟨j,hj⟩ := hu.1
        exact Or.inl ⟨hn.1 _ hu,f j,fun i hi => (grCutDist z i j R).trans (hu.2.2 _ hi _ hj)⟩
      · exact Or.inr ⟨R,fun i hi => hf i (hu.2.1 i hi)⟩) hr
    have h1 := grAvgConst f y (fun i hi => hf i (hs.2.1 _ (hy hi)))
    have h2 : grAvg f x ≤ a := grAvgLe _ _
      (fun i hi => (min_le_right ..).trans (ht.2.2 _ (hx hi) _ hz))
    have h3 := mul_le_mul_of_nonneg_left (show r ≤ 2*ε by linarith)
      (show 0 ≤ a*(2*((n:ℝ)+1)) by have := zero_le_one.trans ha; positivity)
    have h4 : a ≤ a*ε := le_mul_of_one_le_right (zero_le_one.trans ha) he
    unfold R at h1
    linarith
  · exact ⟨t,Or.inr ht,hx⟩

theorem prove_claim_68 : claim_68 := by
  refine ⟨fun n => 4*((n:ℝ)+1)+2,fun n => by linarith [Nat.cast_nonneg (α:=ℝ) n],?_⟩
  intro X _ hx hX a ha n hn C ε he
  refine ⟨?_,fun b _ => grRelNeighbor ha hn C he b⟩
  have h := grRelNeighbor ha hn C he a
  have hR : 0 ≤ a*ε*(4*((n:ℝ)+1)+2) := by
    have := zero_le_one.trans ha
    have := zero_le_one.trans he
    positivity
  have sub : C ⊆ grSetN C (a*ε*(4*((n:ℝ)+1)+2)) :=
    fun z hz => ⟨z,hz,by rw [dist_self]; exact hR⟩
  rw [(prove_claim_98 X hx a ha C).1,grRelOn,Set.union_eq_self_of_subset_right (grRFMono sub a)] at h
  exact h

def grPartition {X : Type} [MetricSpace X] (W : Set X) {I : Type}
    (U : I → Set X) (R ε B : ℝ) : Prop :=
  (∀ i, U i ⊆ W) ∧ (∀ x ∈ W, ∃ i, x ∈ U i) ∧
  (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≤ B) ∧
  ∃ ψ : I → W → ℝ, (∀ i x, 0 ≤ ψ i x ∧ ψ i x ≤ 1 ∧ (x.val ∉ U i → ψ i x = 0)) ∧
    (∀ x : W, HasSum (fun i => ψ i x) 1) ∧
    ∀ x y : W, dist x.val y.val ≤ R → ∃ v : ℝ, v ≤ ε ∧
      HasSum (fun i => |ψ i x - ψ i y|) v

def grExact {X : Type} [MetricSpace X] (A : RrFam X) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ,
    ∀ W ∈ A, ∃ U : Set (Set X), U.Countable ∧
        grPartition W (fun i : U => i.val) R ε B

def grDGExact {X : Type} [MetricSpace X] (A : RrFam X) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ,
    ∀ W ∈ A, ∃ (I : Type) (U : I → Set X), grPartition W U R ε B

def grYu (X : Type) [MetricSpace X] : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ S : ℝ, 0 < S ∧
   ∃ A : X → Finset (X × ℕ), (∀ x, (A x).Nonempty) ∧
     (∀ x y, dist x y ≤ R →
       (((A x \ A y) ∪ (A y \ A x)).card:ℝ) < ε * (A x ∩ A y).card) ∧
     (∀ x t, t ∈ A x → dist x t.1 ≤ S)

/- §2 calls a metric family countable. §4 p.17 calls a cover a metric
   family. In Dadarlat–Guentner, math/0501495, Definition 2.8, the
   subscript j runs through an unrestricted index set Jᵢ for each i.
   No non-countability condition on an individual Jᵢ is imposed. -/
def claim_26 : Prop :=
  ∀ (X : Type) [MetricSpace X] (A : RrFam X), A.Countable →
    (grExact A ↔ ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ,
       ∀ W ∈ A, ∃ J : Type, ∃ U : J → Set X, grPartition W U R ε B)

def claim_27 : Prop :=
  ∀ (X : Type) [MetricSpace X],
    (grYu X → grExact {(Set.univ : Set X)}) ∧
    (grBoundedGeom X → grExact {(Set.univ : Set X)} → grYu X)

def claim_28 : Prop :=
  (∀ (X : Type) [MetricSpace X] (A : RrFam X), A.Countable →
    ∀ w, rrFDC w A → grExact A) ∧
  (∀ (X : Type) [MetricSpace X], grBoundedGeom X →
    grFDCat dist (Set.univ : Set X) → grYu X)

structure GrTall where
  lvl : ℕ
  label : ℝ

noncomputable def grHeight (x : GrTall) := (x.lvl:ℝ)+1
noncomputable def grTallDist (x y : GrTall) :=
  if x = y then 0 else max (grHeight x) (grHeight y)

noncomputable def grTallM : MetricSpace GrTall where
  dist := grTallDist
  dist_self x := by simp [grTallDist]
  dist_comm x y := by simp [grTallDist,eq_comm,max_comm]
  dist_triangle x y z := by
    have pos : ∀ x y, 0 ≤ grTallDist x y := by
      intro a b
      unfold grTallDist grHeight
      split <;> positivity
    by_cases he : x = z
    · rw [he,show grTallDist z z = 0 by simp [grTallDist]]
      exact add_nonneg (pos _ _) (pos _ _)
    by_cases h1 : x = y
    · subst y
      exact le_add_of_nonneg_left (pos _ _)
    by_cases h2 : y = z
    · subst y
      exact le_add_of_nonneg_right (pos _ _)
    rw [grTallDist,if_neg he]
    apply max_le
    · apply le_add_of_le_of_nonneg _ (pos _ _)
      rw [grTallDist,if_neg h1]
      exact le_max_left _ _
    · apply le_add_of_nonneg_of_le (pos _ _)
      rw [grTallDist,if_neg h2]
      exact le_max_right _ _
  eq_of_dist_eq_zero := by
    intro x y he
    by_contra h
    change grTallDist x y = 0 at he
    rw [grTallDist,if_neg h] at he
    have hp : 0 < grHeight x := by unfold grHeight; positivity
    exact (hp.trans_le (le_max_left _ (grHeight y))).ne he.symm

noncomputable def grSelect (R : ℝ) (x : GrTall) : GrTall :=
  if grHeight x ≤ R then ⟨0,0⟩ else x

lemma grSelectNear (R : ℝ) (hR : 0 < R) (x : GrTall) :
    grTallDist x (grSelect R x) ≤ R := by
  unfold grSelect
  split
  · next he =>
    rw [grTallDist]
    split
    · exact hR.le
    · apply max_le he
      simp [grHeight] at he ⊢
      linarith [Nat.cast_nonneg (α:=ℝ) x.lvl]
  · simp [grTallDist,hR.le]

lemma grSelectConst (R : ℝ) (x y : GrTall) (h : grTallDist x y ≤ R) :
    grSelect R x = grSelect R y := by
  by_cases he : x = y
  · rw [he]
  rw [grTallDist,if_neg he] at h
  simp [grSelect,(max_le_iff.mp h).1,(max_le_iff.mp h).2]

lemma grTallProperty : @grYu GrTall grTallM := by
  letI : MetricSpace GrTall := grTallM
  intro R hR ε he
  refine ⟨R,hR,fun x => {(grSelect R x,0)},fun _ => Finset.singleton_nonempty _,?_,?_⟩
  · intro x y h
    simp [grSelectConst R _ _ h,he]
  · intro x t ht
    rw [Finset.mem_singleton.mp ht]
    exact grSelectNear R hR x

lemma grTallDG : @grDGExact GrTall grTallM {(Set.univ : Set GrTall)} := by
  letI : MetricSpace GrTall := grTallM
  intro R hR ε he
  refine ⟨2*R,?_⟩
  intro W hw
  rw [Set.mem_singleton_iff.mp hw]
  refine ⟨GrTall,fun i => {x | dist x i ≤ R},fun _ => Set.subset_univ _,
     fun x _ => ⟨x,by simpa using hR.le⟩,?_,
     fun i x => if i = grSelect R x.val then 1 else 0,?_,?_,?_⟩
  · intro i x hx y hy
    change dist x i ≤ R at hx
    change dist y i ≤ R at hy
    linarith [dist_triangle x i y,dist_comm y i]
  · intro i x
    by_cases h : i = grSelect R x.val
    · subst i
      have hx : dist x.val (grSelect R x.val) ≤ R := grSelectNear R hR _
      simp [hx]
    · simp [h]
  · exact fun x => hasSum_ite_eq _ _
  · intro x y h
    refine ⟨0,he.le,?_⟩
    simp only [grSelectConst R _ _ h,sub_self,abs_zero]
    exact hasSum_zero

lemma grTallNot : ¬ @grExact GrTall grTallM {(Set.univ : Set GrTall)} := by
  letI : MetricSpace GrTall := grTallM
  intro h
  obtain ⟨B,hB⟩ := h 1 zero_lt_one 1 zero_lt_one
  obtain ⟨U,hU,_,hc,hd,_⟩ := hB _ rfl
  obtain ⟨n,hn⟩ := exists_nat_gt B
  choose c hmem using fun i : ℝ => hc ⟨n,i⟩ (Set.mem_univ _)
  have hi : Function.Injective c := by
    intro i j he
    by_contra hne
    have he' : (GrTall.mk n i) ≠ (GrTall.mk n j) := fun e => hne (congrArg GrTall.label e)
    have hx := hmem i
    rw [he] at hx
    have hh : grTallDist ⟨n,i⟩ ⟨n,j⟩ ≤ B := hd (c j) _ hx _ (hmem j)
    rw [grTallDist, if_neg he'] at hh
    simp [grHeight] at hh
    linarith
  letI : Countable U := hU.to_subtype
  letI : Countable ℝ := Function.Injective.countable hi
  exact Cardinal.not_countable_real (Set.to_countable _)

theorem refute_claim_26 : ¬ claim_26 := by
  intro h
  exact grTallNot ((@h GrTall grTallM _ (Set.countable_singleton _)).mpr grTallDG)

theorem refute_claim_27 : ¬ claim_27 := by
  intro h
  exact grTallNot ((@h GrTall grTallM).1 grTallProperty)

/- Dadarlat–Guentner, math/0501495, Def. 2.2 maps each Xᵢ to Hᵢ.
   The two control functions are shared. Def. 2.8 has uniform diameter
   bound over all i,j and Theorem 4.4 gives both conclusions. -/
def grDGEmbed {X : Type} [MetricSpace X] (A : RrFam X) : Prop :=
  ∃ ρ δ : ℝ → ℝ, rrCtrl ρ ∧ rrCtrl δ ∧ (∀ r, ∃ s, 0 ≤ s ∧ r < ρ s) ∧
    (∀ r, ∃ s, 0 ≤ s ∧ r < δ s) ∧
    ∀ W ∈ A, ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H),
      CompleteSpace H ∧ ∃ f : W → H, ∀ x y : W,
      δ (dist x.val y.val) ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ ρ (dist x.val y.val)

/- §4, Remark 4.7, p.18. The p.56 [DG] entry (2003) does not
   contain a matching Theorem 4.4. The following is the separately identified
   reading via Dadarlat–Guentner, Uniform embeddability of relatively
   hyperbolic groups (2007), pp.9–10, Theorem 4.4. Their separation condition
   is within each color. Distinct colors partition the collection of pieces.
   Both the equi-exact and the Hilbert conclusions occur in that theorem. -/
def grDGApproach {X : Type} [MetricSpace X] (A : RrFam X) (P : RrFam X → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∃ L : ℝ, 0 < L ∧ (k:ℝ)^2 + 1 ≤ L*δ ∧
    ∃ B : RrFam X, P B ∧ ∀ W ∈ A, ∃ U : Fin (k+1) → RrFam X,
       (∀ x, x ∈ W ↔ ∃ i, ∃ V ∈ U i, x ∈ V) ∧
       (∀ i, U i ⊆ B) ∧
       (∀ i, ∀ j, i ≠ j → Disjoint (U i) (U j)) ∧
       ∀ i, ∀ V ∈ U i, ∀ Z ∈ U i, V ≠ Z →
         ∃ s : ℝ, L < s ∧ ∀ x ∈ V, ∀ y ∈ Z, s ≤ dist x y

def claim_29 : Prop :=
  ∀ (X : Type) [MetricSpace X] (A : RrFam X), A.Countable →
    (grDGApproach A grDGExact → grDGExact A) ∧
    (grDGApproach A grDGEmbed → grDGEmbed A)

/- The application on pp.17–18 chooses two colors and rδ ≥ 2.
   Halving δ first leaves strict separation at L=r/2 despite ≥r in §2. -/
def rrTwoColorApplication {X : Type} [MetricSpace X] (A : RrFam X) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ 2 ≤ r*δ ∧
    ∃ B : RrFam X, B.Countable ∧ grDGExact B ∧ rrStep r 1 A B

theorem rrTwoColorIntoDG {X : Type} [MetricSpace X] {A : RrFam X}
    (h : rrTwoColorApplication A) : grDGApproach A grDGExact := by
  intro δ hδ
  obtain ⟨r,hr,h2,B,hB,he,hs⟩ := h (δ/2) (by positivity)
  refine ⟨1,r/2,by positivity,?_,B,he,?_⟩
  · norm_num
    linarith
  intro W hW
  obtain ⟨U,hu,hsub,hsep⟩ := hs W hW
  let V : Fin (1+1) → RrFam X := fun i =>
    {Z | Z ∈ U i ∧ ∀ j, j < i → Z ∉ U j}
  refine ⟨V,?_,fun i _ hz => hsub i hz.1,?_,?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨i,Z,hz,hxZ⟩ := (hu x).mp hx
      by_cases h0 : Z ∈ U 0
      · exact ⟨0,Z,⟨h0,fun j hj => False.elim ((not_lt_of_ge (Fin.zero_le j)) hj)⟩,hxZ⟩
      refine ⟨i,Z,⟨hz,fun j hj => ?_⟩,hxZ⟩
      have : j = 0 := by
        apply Fin.ext
        have hjv : j.val < i.val := hj
        have hiv : i.val < 2 := i.isLt
        change j.val = 0
        omega
      exact this.symm ▸ h0
    · rintro ⟨i,Z,hz,hx⟩
      exact (hu x).mpr ⟨i,Z,hz.1,hx⟩
  · intro i j hne
    refine Set.disjoint_left.mpr ?_
    intro Z hi hj
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact hj.2 i hlt hi.1
    · exact hi.2 j hlt hj.1
  · intro i W₁ h₁ W₂ h₂ hne
    exact ⟨r,by linarith,hsep i W₁ h₁.1 W₂ h₂.1 hne⟩

theorem rrDGApplication (h : claim_29) {X : Type} [MetricSpace X] (A : RrFam X)
    (hc : A.Countable) (hs : rrTwoColorApplication A) : grDGExact A :=
  (h X A hc).1 (rrTwoColorIntoDG hs)

def grBEq (M N : GrSpace) [TopologicalSpace M.X] [TopologicalSpace N.X]
    (f : M.X → N.X) : Prop :=
  grBound M N f ∧ ∃ g, grBound N M g ∧
    grBoundHom M M (g ∘ f) id ∧ grBoundHom N N (f ∘ g) id

def grManFive (M : Type) [TopologicalSpace M] : Prop :=
   ∃ n : ℕ, 5 ≤ n ∧ ∀ x : M, ∃ e : OpenPartialHomeomorph M (Fin n → ℝ), x ∈ e.source

def grLocalMan3588 (M : GrSpace) [TopologicalSpace M.X] : Prop :=
  T2Space M.X ∧ SecondCountableTopology M.X ∧
  (∀ x : M.X, ∃ n : ℕ, ∃ e : OpenPartialHomeomorph M.X (Fin n → ℝ), x ∈ e.source) ∧
  Continuous (fun z : M.X × M.X => M.d z.1 z.2) ∧
  ∀ x r, 0 < r → IsCompact (closure {y | M.d x y < r})

def grLocalManFive3588 (M : Type) [TopologicalSpace M] : Prop :=
  ∀ x : M, ∃ n : ℕ, 5 ≤ n ∧ ∃ e : OpenPartialHomeomorph M (Fin n → ℝ), x ∈ e.source

def claim_54 : Prop :=
  ∀ (M : GrSpace) [TopologicalSpace M.X], grLocalMan3588 M → grLocalManFive3588 M.X →
    grUnifContract M → grGeom M → grFDCat M.d Set.univ →
    ∀ (N : GrSpace) [TopologicalSpace N.X], grLocalMan3588 N →
      ∀ f, grBEq M N f → ∃ g, grBHomeo M N g ∧ grBoundHom M N f g

def grClosedMan (M : Type) [TopologicalSpace M] : Prop := grTopMan M ∧ CompactSpace M

def grUcover {G E M : Type} [AddGroup G] [TopologicalSpace E] [TopologicalSpace M]
    (a : G → E → E) (p : E → M) : Prop :=
  grDeck a ∧ Continuous p ∧ IsOpenMap p ∧ Function.Surjective p ∧
  ∀ x y : E, p x = p y ↔ ∃ g, a g x = y

def grHomot {M N : Type} [TopologicalSpace M] [TopologicalSpace N] (f g : M → N) : Prop :=
  ∃ F : M × unitInterval → N, Continuous F ∧
    (∀ x, F (x,0) = f x) ∧ (∀ x, F (x,1) = g x)

def grHEq {M N : Type} [TopologicalSpace M] [TopologicalSpace N] (f : M → N) : Prop :=
  Continuous f ∧ ∃ g, Continuous g ∧ grHomot (g ∘ f) id ∧ grHomot (f ∘ g) id

def grUAsph {G E M : Type} [AddGroup G] [TopologicalSpace E] [TopologicalSpace M]
    (a : G → E → E) (p : E → M) : Prop :=
  grClosedMan M ∧ grUcover a p ∧ (∃ x : E, grHomot id (fun _ : E => x)) ∧
    ∃ w : G → G → ℝ, grWord w ∧ grFDCat w Set.univ

def rrCover3336 {G E M : Type} [AddGroup G] [TopologicalSpace E] [TopologicalSpace M]
    (a : G → E → E) (p : E → M) : Prop :=
  IsCoveringMap p ∧ grUcover a p ∧
  (∀ h : E ≃ₜ E, (∀ x : E, p (h x) = p x) → ∃! g : G, ∀ x : E, a g x = h x) ∧
  ∃ x : E, ∃ φ : Path (p x) (p x) → G, Function.Surjective φ ∧
    (∀ u v, φ u = φ v ↔ u.Homotopic v) ∧
    (∀ u v, φ (u.trans v) = φ u + φ v) ∧
    (∀ u, ∃ l : Path x (a (φ u) x), ∀ t, p (l t) = u t)

def claim_55 : Prop :=
  ∀ (G : Type) [AddGroup G] (M : Type) [TopologicalSpace M] (E : GrSpace)
    [TopologicalSpace E.X] (a : G → E.X → E.X) (p : E.X → M),
    grClosedMan M → rrCover3336 a p → (∃ x : E.X, grHomot id (fun _ : E.X => x)) →
    (∃ w : G → G → ℝ, grWord w ∧ grFDCat w Set.univ) → grManFive M → grMan E →
    (∀ g x y, E.d (a g x) (a g y) = E.d x y) →
    ∀ (N : Type) [TopologicalSpace N], grClosedMan N →
    ∀ f : M → N, grHEq f →
    ∀ (H : Type) [AddGroup H] (D : GrSpace) [TopologicalSpace D.X]
      (b : H → D.X → D.X) (q : D.X → N),
      rrCover3336 b q → grMan D → (∀ g x y, D.d (b g x) (b g y) = D.d x y) →
      ∀ F : E.X → D.X, Continuous F → (∀ x, q (F x) = f (p x)) →
         grBEq E D F ∧ ∃ g, grBHomeo E D g ∧ grBoundHom E D F g

def grStableAt (M : Type) [TopologicalSpace M] (n : ℕ) : Prop :=
    ∀ (N : Type) [TopologicalSpace N], grClosedMan N →
      ∀ f : M → N, grHEq f →
        ∃ e : (M × (Fin n → ℝ)) ≃ₜ (N × (Fin n → ℝ)),
          grHomot (fun x : M × (Fin n → ℝ) => (f x.1,x.2)) (fun x => e x)

def claim_60 : Prop :=
  ∀ (G : Type) [AddGroup G] (M E : Type) [TopologicalSpace M] [TopologicalSpace E]
    (a : G → E → E) (p : E → M), grUAsph a p →
    (∃ n : ℕ, grStableAt M n) ∧ (grManFive M → grStableAt M 3)

def grConeAt {X : Type} (t : Finset X) (x u : GrPoint X) (r : ℝ) : Prop :=
  x.w.support ⊆ t ∧ u.w.support ⊆ t ∧ u.w.support ≠ t ∧ 0 ≤ r ∧ r ≤ 1 ∧
    ∀ i ∈ t, x.w i = (1-r) / (t.card:ℝ) + r * u.w i

noncomputable def grScaleM {X : Type} (m : ℕ → ℕ) (t : Finset X) : ℝ :=
  m (t.card-1)

/- A.1 scaled simplices. On one smooth piece, base curves are in one face.
   At r = 0 grConeAt is independent of the chosen base point.
   The speed squared is m_n^2 r'^2 + r^2 times the boundary speed squared. -/
open scoped ContDiff in
inductive RrSpeed3336 {X : Type} (K S : Set (Finset X)) (m : ℕ → ℕ) :
    Finset X → (ℝ → GrPoint X) → (ℝ → ℝ) → Prop
  | flat {t : Finset X} {u : ℝ → GrPoint X} :
      t ∈ K → t ∈ S → (∀ s ∈ Set.Icc (0 : ℝ) 1, (u s).w.support ⊆ t) →
      (∀ i ∈ t, ContDiffOn ℝ ∞ (fun s => (u s).w i) (Set.Icc (0 : ℝ) 1)) →
      RrSpeed3336 K S m t u
        (fun s => Real.sqrt ((∑ i ∈ t, (deriv (fun w => (u w).w i) s)^2) / 2))
  | cone {t q : Finset X} {u v : ℝ → GrPoint X} {r speed : ℝ → ℝ} :
      t ∈ K → t ∉ S → q ⊆ t → q ≠ t →
      ContDiffOn ℝ ∞ r (Set.Icc (0 : ℝ) 1) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, grConeAt t (v s) (u s) (r s)) →
      RrSpeed3336 K S m q u speed →
      RrSpeed3336 K S m t v
        (fun s => Real.sqrt ((grScaleM m t)^2 * (deriv r s)^2 + (r s)^2 * (speed s)^2))

inductive GrScaled {X : Type} (K S : Set (Finset X)) (m : ℕ → ℕ) :
    Set (Finset X) → GrPoint X → GrPoint X → ℝ → Prop
  | refl {D x} : x ∈ grRealize (K ∩ D) → GrScaled K S m D x x 0
  | join {D x y z a b} : GrScaled K S m D x y a → GrScaled K S m D y z b →
      GrScaled K S m D x z (a+b)
  | straight {D} {x y : GrPoint X} {t} : t ∈ K ∩ D → t ∈ S → x.w.support ⊆ t → y.w.support ⊆ t →
      GrScaled K S m D x y (grEuclidSeg x y)
  | radial {D x y t u r s} : t ∈ K ∩ D → t ∉ S →
      grConeAt t x u r → grConeAt t y u s →
      GrScaled K S m D x y (grScaleM m t * |r-s|)
  | apex {D x y t u v r s} : t ∈ K ∩ D → t ∉ S →
      grConeAt t x u r → grConeAt t y v s →
      GrScaled K S m D x y (grScaleM m t * (r+s))
  | smooth {D t} {v : ℝ → GrPoint X} {speed : ℝ → ℝ} :
      t ∈ K ∩ D → RrSpeed3336 K S m t v speed →
      IntervalIntegrable speed MeasureTheory.volume 0 1 →
      GrScaled K S m D (v 0) (v 1) (∫ s in (0:ℝ)..1, speed s)

def grScaleLarge (m : ℕ → ℕ) (M : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → 0 < m k ∧ M ≤ m k

def grSN {X : Type} [MetricSpace X] (b : ℝ) (S : Set (Finset X))
    (m : ℕ → ℕ) (D : Set (Finset X)) (ε : ℝ) : Set (GrPoint X) :=
  {x | x ∈ grRealize (grRF b Set.univ) ∧ ∀ δ : ℝ, 0 < δ →
   ∃ y ∈ grRealize D, ∃ r : ℝ, GrScaled (grRF b Set.univ) S m Set.univ x y r ∧ r ≤ ε+δ}

noncomputable def rrDistS3336 {X : Type} [MetricSpace X] (b : ℝ) (S : Set (Finset X))
    (m : ℕ → ℕ) (D : Set (Finset X)) (x : GrPoint X) : ENNReal :=
  sInf {t | ∃ y ∈ grRealize D, ∃ r : ℝ,
    GrScaled (grRF b Set.univ) S m Set.univ x y r ∧ t = ENNReal.ofReal r}

def claim_66 : Prop :=
  ∃ β : ℕ → ℝ, (∀ n, 1 ≤ β n) ∧
    ∀ (X : Type) [MetricSpace X], grRipsAdm X → grBoundedGeom X →
    ∀ a : ℝ, 1 ≤ a → ∀ n, grDimRF (X:=X) a n → ∀ C : Set X,
    ∀ b : ℝ, a ≤ b → ∃ M : ℝ, 0 < M ∧ ∀ m, grScaleLarge m M →
      ∀ x : X, sInf ((fun y => ENNReal.ofReal (dist x y)) '' C) ≤
        ENNReal.ofReal (a * β n) * rrDistS3336 b (grRel a b C) m (grRF b C) (grRV x)

def grNearThree (β : ℕ → ℝ) : Prop :=
   (∀ n, 1 ≤ β n) ∧
    ∀ (X : Type) [MetricSpace X], grRipsAdm X → grBoundedGeom X →
      ∃ M : ℝ → ℝ, (∀ b, 0 < M b) ∧
      ∀ a : ℝ, 1 ≤ a → ∀ n, grDimRF (X:=X) a n →
      ∀ C : Set X, ∀ ε : ℝ, 1 ≤ ε →
      (∀ x : X, grRV x ∈ grComplexN (grRF a Set.univ) (grRF a C) ε →
        x ∈ grSetN C (a*ε*β n)) ∧
      ∀ b : ℝ, a ≤ b →
        (∀ x : X, grRV x ∈ grComplexN (grRel a b C) (grRF b C) ε →
          x ∈ grSetN C (a*ε*β n)) ∧
        (∀ m, grScaleLarge m (M b) → ∀ x : X,
          grRV x ∈ grSN b (grRel a b C) m (grRF b C) ε →
          x ∈ grSetN C (a*ε*β n))

def claim_67 : Prop := ∃ β, grNearThree β

def grSep {X : Type} (C : Set (Set X)) (d : X → X → ℝ) (ε : ℝ) : Prop :=
  ∀ U ∈ C, ∀ V ∈ C, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, ε ≤ d x y

def grComplexSep {X : Type} [MetricSpace X] (C : Set (Set X)) (b : ℝ)
    (P : GrPoint X → GrPoint X → ℝ → Prop) (t : ℝ) : Prop :=
  ∀ U ∈ C, ∀ V ∈ C, U ≠ V →
   ∀ x ∈ grRealize (grRF b U), ∀ y ∈ grRealize (grRF b V),
    ∀ r, P x y r → t ≤ r

def claim_69 : Prop :=
  ∃ β : ℕ → ℝ, (∀ n, 1 ≤ β n) ∧
    ∀ (X : Type) [MetricSpace X], grRipsAdm X → grBoundedGeom X →
      ∃ M : ℝ → ℝ, (∀ b, 0 < M b) ∧
      ∀ a : ℝ, 1 ≤ a → ∀ n, grDimRF (X:=X) a n →
      ∀ C : Set (Set X), ∀ ε : ℝ, 1 ≤ ε → grSep C dist ε →
      grComplexSep C a (GrChain (grRF a Set.univ)) (ε/(a*β n)) ∧
      ∀ b : ℝ, a ≤ b →
        let S := grRel a b (⋃₀ C)
        grComplexSep C b (GrChain S) (ε/(a*β n)) ∧
        ∀ m, grScaleLarge m (M b) →
          grComplexSep C b (GrScaled (grRF b Set.univ) S m Set.univ) (ε/(a*β n))
/- A.2 pp.49–50: a family contributes its own b-simplices, but
   distances are induced from P_ab(Γ,Σ), Σ = ⋃₀ C unless specified.
   For two singleton members a single ambient b-edge suffices. -/
theorem refute_claim_69 : ¬ claim_69 := by
  classical
  rintro ⟨β,hβ,h⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (max (β 0) 1)
  have hb := (le_max_right (β 0) 1).trans_lt hk
  have hp := (le_max_left (β 0) 1).trans_lt hk
  let X := ↥({0,(k:ℤ)} : Set ℤ)
  let x : X := ⟨0,by simp⟩
  let y : X := ⟨k,by simp⟩
  have hxy : dist x y = k := by
    change dist (0:ℤ) (k:ℤ) = (k:ℝ)
    simp [Int.dist_eq]
  have ad : grRipsAdm X := by
    refine ⟨fun z r => Set.toFinite _,?_⟩
    intro u v h
    exact Int.pairwise_one_le_dist (fun e => h (Subtype.ext e))
  have eg : ∀ z : X, z = x ∨ z = y := by
    intro z
    have he : z.val = 0 ∨ z.val = (k:ℤ) := z.property
    exact he.imp (fun e => Subtype.ext e) (fun e => Subtype.ext e)
  have bg : grBoundedGeom X := by
    intro r hr
    refine ⟨2,fun z s _ => ?_⟩
    have hs : s ⊆ ({x,y} : Finset X) :=
      fun u _ => by simpa only [Finset.mem_insert,Finset.mem_singleton] using eg u
    exact (Finset.card_le_card hs).trans (by
       exact (Finset.card_insert_le ..).trans (by simp))
  have h0 : grDimRF (X:=X) 1 0 := by
    refine ⟨?_,fun k _ => Nat.zero_le _⟩
    intro t ht
    apply Finset.card_le_one.mpr
    intro u hu v hv
    have hd := ht.2.2 _ hu _ hv
    rcases eg u with e|e <;> rcases eg v with g|g <;> rw [e,g] at hd ⊢
    · exact False.elim (hb.not_ge (hxy ▸ hd))
    · rw [dist_comm] at hd
      exact False.elim (hb.not_ge (hxy ▸ hd))
  have hn : x ≠ y := by
    intro e
    rw [e,dist_self] at hxy
    linarith
  let C : Set (Set X) := {{x},{y}}
  have hs : grSep C dist k := by
    intro U hU V hV huv u hu v hv
    rcases (show U = {x} ∨ U = {y} from hU) with rfl|rfl <;>
      rcases (show V = {x} ∨ V = {y} from hV) with rfl|rfl
    · exact (huv rfl).elim
    · rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv, hxy]
    · rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv, dist_comm, hxy]
    · exact (huv rfl).elim
  have hb0 : 0 ≤ (k:ℝ) := by positivity
  obtain ⟨M, hM, z⟩ := h X ad bg
  have hsingle : ∀ w : X, grRV w ∈ grRealize (grRF k {w}) := by
    intro w
    exact ⟨{w},⟨⟨w,by simp⟩,by simp,by simpa using hb0⟩,by simp [grRVSupport]⟩
  have huv : ({x}:Set X) ≠ {y} := by simpa using hn
  have H := (z 1 le_rfl 0 h0 C k hb.le hs).2 k hb.le
  have hc := H.1 {x} (by simp [C]) {y} (by simp [C]) huv
     (grRV x) (hsingle x) (grRV y) (hsingle y)
  have hS : ({x,y}:Finset X) ∈ grRel 1 k (⋃₀ C) := by
    right
    refine ⟨⟨x,by simp⟩,?_,?_⟩
    · intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl <;> simp [C]
    · intro u hu v hv
      rcases eg u with e|e <;> rcases eg v with f|f <;> rw [e,f]
      · rwa [dist_self]
      · exact hxy.le
      · rw [dist_comm,hxy]
      · rwa [dist_self]
  have ht : grRV x ∈ grRealize (grRel 1 k (⋃₀ C)) :=
    ⟨{x,y},hS,by simp [grRVSupport]⟩
  have ht' := hc _ (GrChain.step (GrChain.refl ht) hS (by simp [grRVSupport]) (by simp [grRVSupport]))
  have h1 : grEuclidSeg (grRV x) (grRV y) = 1 := by
    unfold grEuclidSeg
    rw [grRVSupport,grRVSupport]
    simp [grRV,Finsupp.single_apply,hn,hn.symm]
  rw [h1,zero_add,one_mul] at ht'
  exact hp.not_ge (by simpa using (div_le_iff₀ (zero_lt_one.trans_le (hβ 0))).mp ht')
/- A.3.4's second inclusion, with its target and its dimension-only
   constant unchanged. The attempted scaled version now uses the same
   sufficiently-large scaling convention as A.3.2 and A.3.3. -/

def claim_100 : Prop :=
  ¬ ∃ β : ℕ → ℝ, (∀ n, 1 ≤ β n) ∧
    ∀ (X : Type) [MetricSpace X], grRipsAdm X → grBoundedGeom X →
      ∀ a : ℝ, 1 ≤ a → ∀ n, grDimRF (X:=X) a n →
      ∀ C : Set X, ∀ ε : ℝ, 1 ≤ ε → ∀ b : ℝ, a ≤ b →
        ∃ M : ℝ, 0 < M ∧ ∀ m : ℕ → ℕ, grScaleLarge m M →
          grSN b (grRel a b C) m (grRF b C) ε ⊆
            grRealize (grRelOn a b (grSetN C (a*ε*β n)) C)

lemma grEdgeFail {X : Type} [MetricSpace X] {x y : X} {b t : ℝ}
    (hxy : dist x y = b) (hb : 1 < b) (ht : t < b) {m : ℕ} (hm : 1 ≤ (m:ℝ)) :
    ¬ grSN b (grRel 1 b {x}) (fun _ => m) (grRF b {x}) 1 ⊆
        grRealize (grRF b (grSetN {x} t)) := by
  classical
  have hn : x ≠ y := fun e => by rw [e,dist_self] at hxy; linarith
  let q : ℝ := 1/(4*m)
  have hq : 0 < q := by unfold q; exact one_div_pos.mpr (by linarith)
  have hq' : q ≤ 1/2 := (div_le_iff₀ (by linarith : 0 < 4*(m:ℝ))).mpr (by linarith)
  let w : X →₀ ℝ := Finsupp.single x (1-q) + Finsupp.single y q
  have wx : w x = 1-q := by simp [w,Finsupp.single_apply,hn,hn.symm]
  have wy : w y = q := by simp [w,Finsupp.single_apply,hn,hn.symm]
  let T : Finset X := {x,y}
  have ws : w.support = T := by
    ext z
    rw [Finsupp.mem_support_iff]
    by_cases hx : z=x
    · subst z
      rw [wx]
      exact iff_of_true (by linarith) (by simp [T])
    by_cases hy : z=y
    · subst z
      rw [wy]
      exact iff_of_true hq.ne' (by simp [T])
    simp [w,T,Finsupp.single_apply,hx,hy,Ne.symm hx,Ne.symm hy]
  have hp : ∀ z, 0 ≤ w z := by
    intro z
    by_cases hx : z=x
    · rw [hx,wx]; linarith
    by_cases hy : z=y
    · rw [hy,wy]; exact hq.le
    simp [w,Finsupp.single_apply,Ne.symm hx,Ne.symm hy]
  have hw : ∑ i ∈ w.support, w i = 1 := by
    rw [ws]
    simp [T,hn,wx,wy]
  let p : GrPoint X := ⟨w,hp,hw⟩
  let u := grRV x
  have hs : u.w.support ⊆ T := by simp [u,grRVSupport,T]
  have he : u.w.support ≠ T := by
    intro e
    have h : y ∈ u.w.support := e.symm ▸ (show y ∈ T by simp [T])
    simpa [u,grRVSupport,hn.symm] using h
  have h1 : grConeAt T u u 1 := by
    exact ⟨hs,hs,he,zero_le_one,le_rfl,fun i _ => by simp⟩
  have h2 : grConeAt T p u (1-2*q) := by
    refine ⟨ws.le,hs,he,by linarith,by linarith,?_⟩
    intro i hi
    have hc : T.card = 2 := by simp [T,hn]
    rw [hc]
    rcases Finset.mem_insert.mp hi with h|h
    · rw [h,show p.w x = 1-q from wx]
      simp [u,grRV]
      <;> ring
    · rw [Finset.mem_singleton.mp h,show p.w y = q from wy]
      simp [u,grRV,Finsupp.single_apply,hn]
      <;> ring
  have hb0 : 0 ≤ b := by linarith
  have hK : T ∈ grRF b Set.univ := by
    refine ⟨⟨x,by simp [T]⟩,fun _ _ => Set.mem_univ _,?_⟩
    intro i hi j hj
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with hi|hi <;> rcases hj with hj|hj <;> rw [hi,hj]
    · rwa [dist_self]
    · exact hxy.le
    · rwa [dist_comm,hxy]
    · rwa [dist_self]
  have hS : T ∉ grRel 1 b {x} := by
    rintro (h|h)
    · exact hb.not_ge (hxy ▸ h.2.2 x (by simp [T]) y (by simp [T]))
    · exact hn.symm (Set.mem_singleton_iff.mp (h.2.1 y (by simp [T])))
  have hN : p ∈ grSN b (grRel 1 b {x}) (fun _ => m) (grRF b {x}) 1 := by
    refine ⟨⟨T,hK,ws.le⟩,?_⟩
    intro δ hδ
    have hu : u ∈ grRealize (grRF b {x}) := by
      refine ⟨{x},⟨⟨x,by simp⟩,by simp,by simpa using hb0⟩,by simp [u,grRVSupport]⟩
    refine ⟨u,hu,_,GrScaled.radial ⟨hK,Set.mem_univ _⟩ hS h2 h1,?_⟩
    change (m:ℝ) * |1-2*q-1| ≤ 1+δ
    rw [abs_of_nonpos (by linarith : 1-2*q-1 ≤ 0)]
    have hq0 : q*(4*(m:ℝ))=1 := div_mul_cancel₀ 1 (by linarith)
    linarith
  intro e
  obtain ⟨s,hs,hp⟩ := e hN
  have hy : y ∈ p.w.support := by change y ∈ w.support; rw [ws]; simp [T]
  obtain ⟨z,hz,h⟩ := hs.2.1 y (hp hy)
  rw [Set.mem_singleton_iff.mp hz,dist_comm,hxy] at h
  exact ht.not_ge h

/- At the two-point witness, the relative target sits in the
   larger plain b-complex, which already omits the edge point. -/
lemma rrRelativeIntoPlain {X : Type} [MetricSpace X] (C : Set X)
    {a b t : ℝ} (hab : a ≤ b) (ht : 0 ≤ t) :
    grRealize (grRelOn a b (grSetN C t) C) ⊆ grRealize (grRF b (grSetN C t)) := by
  apply grRInc
  rintro s (h | h)
  · exact ⟨h.1,h.2.1,fun x hx y hy => (h.2.2 x hx y hy).trans hab⟩
  · exact grRFMono (C:=C) (S:=grSetN C t) (fun x hx => ⟨x,hx,by rw [dist_self];exact ht⟩) b h
theorem prove_claim_100 : claim_100 := by
  classical
  rintro ⟨β,hβ,h⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (β 0)
  have hb := (hβ 0).trans_lt hk
  let X := ↥({0,(k:ℤ)} : Set ℤ)
  let x : X := ⟨0,by simp⟩
  let y : X := ⟨k,by simp⟩
  have hxy : dist x y = k := by
    change dist (0:ℤ) (k:ℤ) = (k:ℝ)
    simp [Int.dist_eq]
  have ad : grRipsAdm X := by
    refine ⟨fun z r => Set.toFinite _,?_⟩
    intro u v h
    exact Int.pairwise_one_le_dist (fun e => h (Subtype.ext e))
  have eg : ∀ z : X, z = x ∨ z = y := by
    intro z
    have he : z.val = 0 ∨ z.val = (k:ℤ) := z.property
    exact he.imp (fun e => Subtype.ext e) (fun e => Subtype.ext e)
  have bg : grBoundedGeom X := by
    intro r hr
    refine ⟨2,fun z s _ => ?_⟩
    have hs : s ⊆ ({x,y} : Finset X) :=
      fun u _ => by simpa only [Finset.mem_insert,Finset.mem_singleton] using eg u
    exact (Finset.card_le_card hs).trans (by
       exact (Finset.card_insert_le ..).trans (by simp))
  have h0 : grDimRF (X:=X) 1 0 := by
    refine ⟨?_,fun k _ => Nat.zero_le _⟩
    intro t ht
    apply Finset.card_le_one.mpr
    intro u hu v hv
    have hd := ht.2.2 _ hu _ hv
    rcases eg u with e|e <;> rcases eg v with g|g <;> rw [e,g] at hd ⊢
    · exact False.elim (hb.not_ge (hxy ▸ hd))
    · rw [dist_comm] at hd
      exact False.elim (hb.not_ge (hxy ▸ hd))
  obtain ⟨M,_,hM⟩ := h X ad bg 1 le_rfl 0 h0 {x} 1 le_rfl k hb.le
  obtain ⟨m,hm⟩ := exists_nat_gt (max M 1)
  have hm1 : 1 < (m:ℝ) := (le_max_right M 1).trans_lt hm
  have hm0 : (0:ℝ) < m := zero_lt_one.trans hm1
  have hscale : grScaleLarge (fun _ => m) M :=
    fun _ _ => ⟨by exact_mod_cast hm0, (le_max_left M 1).trans hm.le⟩
  have ht : 0 ≤ 1*1*β 0 := by simpa using (zero_le_one.trans (hβ 0))
  exact grEdgeFail hxy hb (show 1*1*β 0 < k by simpa using hk)
    hm1.le ((hM _ hscale).trans (rrRelativeIntoPlain {x} hb.le ht))
theorem rrScaledFailureLarge3336 (B M : ℝ) (hB : 1 ≤ B) :
    ∃ (X : Type) (_ : MetricSpace X), grRipsAdm X ∧ grBoundedGeom X ∧
      grDimRF (X := X) 1 0 ∧ ∃ (x : X) (b : ℝ), 1 ≤ b ∧ ∃ m : ℕ,
      grScaleLarge (fun _ => m) M ∧
      ¬ grSN b (grRel 1 b {x}) (fun _ => m) (grRF b {x}) 1 ⊆
         grRealize (grRelOn 1 b (grSetN {x} B) {x}) := by
  classical
  obtain ⟨k,hk⟩ := exists_nat_gt B
  have hb := hB.trans_lt hk
  let X := ↥({0,(k:ℤ)} : Set ℤ)
  let x : X := ⟨0,by simp⟩
  let y : X := ⟨k,by simp⟩
  have hxy : dist x y = k := by
    change dist (0:ℤ) (k:ℤ) = (k:ℝ)
    simp [Int.dist_eq]
  have ad : grRipsAdm X := by
    refine ⟨fun z r => Set.toFinite _,?_⟩
    intro u v h
    exact Int.pairwise_one_le_dist (fun e => h (Subtype.ext e))
  have eg : ∀ z : X, z = x ∨ z = y := by
    intro z
    have he : z.val = 0 ∨ z.val = (k:ℤ) := z.property
    exact he.imp (fun e => Subtype.ext e) (fun e => Subtype.ext e)
  have bg : grBoundedGeom X := by
    intro r hr
    refine ⟨2,fun z s _ => ?_⟩
    have hs : s ⊆ ({x,y} : Finset X) :=
      fun u _ => by simpa only [Finset.mem_insert,Finset.mem_singleton] using eg u
    exact (Finset.card_le_card hs).trans (by
       exact (Finset.card_insert_le ..).trans (by simp))
  have h0 : grDimRF (X:=X) 1 0 := by
    refine ⟨?_,fun k _ => Nat.zero_le _⟩
    intro t ht
    apply Finset.card_le_one.mpr
    intro u hu v hv
    have hd := ht.2.2 _ hu _ hv
    rcases eg u with e|e <;> rcases eg v with g|g <;> rw [e,g] at hd ⊢
    · exact False.elim (hb.not_ge (hxy ▸ hd))
    · rw [dist_comm] at hd
      exact False.elim (hb.not_ge (hxy ▸ hd))
  obtain ⟨m,hm⟩ := exists_nat_gt (max M 1)
  have hm1 : 1 < (m:ℝ) := (le_max_right M 1).trans_lt hm
  have hm0 : (0:ℝ) < m := zero_lt_one.trans hm1
  refine ⟨X,inferInstance,ad,bg,h0,x,k,hb.le,m,
    fun _ _ => ⟨by exact_mod_cast hm0, (le_max_left M 1).trans hm.le⟩,?_⟩
  intro h
  exact grEdgeFail hxy hb hk hm1.le
     (h.trans (rrRelativeIntoPlain {x} hb.le (zero_le_one.trans hB)))
abbrev GrDisk (k : ℕ) := {x : Fin k → ℝ // ‖x‖ ≤ 1}
abbrev GrOpenDisk (k : ℕ) := {x : GrDisk k // ‖x.val‖ < 1}

def grFiniteCW (X : Type) [TopologicalSpace X] (d : X → X → ℝ) : Prop :=
  T2Space X ∧ ∃ n : ℕ, ∃ I : Type, ∃ k : I → ℕ, (∀ i, k i ≤ n) ∧
    ∃ f : ∀ i, GrDisk (k i) → X,
     let shell := fun i (x : GrOpenDisk (k i)) => f i x.val
     (∀ i, Continuous (f i)) ∧
     (∃ D : ℝ, 0 ≤ D ∧ ∀ i, ∀ u v : GrOpenDisk (k i), d (shell i u) (shell i v) ≤ D) ∧
     (∀ i, Topology.IsEmbedding (shell i)) ∧
     (∀ i j, i ≠ j → Disjoint (Set.range (shell i)) (Set.range (shell j))) ∧
     (∀ x, ∃ i, x ∈ Set.range (shell i)) ∧
     (∀ i, ∃ J : Finset I, (∀ j ∈ J, k j < k i) ∧
        ∀ x : GrDisk (k i), ‖x.val‖ = 1 → ∃ j ∈ J, f i x ∈ Set.range (shell j)) ∧
     (∀ V : Set X, IsClosed V ↔ ∀ i, IsClosed (f i ⁻¹' V))

def grCoarseCW (M : GrSpace) [TopologicalSpace M.X] : Prop :=
  grFiniteCW M.X M.d ∧ Continuous (fun z : M.X × M.X => M.d z.1 z.2) ∧
    ∀ x r, 0 < r → IsCompact (closure {y | M.d x y < r})

abbrev GrRSpace (X : Type) [MetricSpace X] (d : ℝ) :=
  ↥(grRealize (grRF d (Set.univ : Set X)))

/- Infimum in the extended nonnegative reals, including infimum empty = infinity. -/
noncomputable def rrPathD3336 {X : Type} [MetricSpace X] {d : ℝ} (x y : GrRSpace X d) : ENNReal :=
  sInf {t | ∃ l : ℝ, GrChain (grRF d Set.univ) x.val y.val l ∧ t = ENNReal.ofReal l}
def grRipsMetric (X : Type) [MetricSpace X] (d : ℝ) [EMetricSpace (GrRSpace X d)] : Prop :=
  ∀ x y : GrRSpace X d, edist x y = rrPathD3336 x y

noncomputable def rrECtrl3336 (u : ℝ → ℝ) (t : ENNReal) : ENNReal :=
  if t = ⊤ then ⊤ else ENNReal.ofReal (u t.toReal)
def rrEEmb3336 {X Y : Type} (d : X → X → ENNReal) (e : Y → Y → ENNReal)
    (A : GrCtrl) (f : X → Y) : Prop :=
  ∀ x y, rrECtrl3336 A.l (d x y) ≤ e (f x) (f y) ∧
    e (f x) (f y) ≤ rrECtrl3336 A.u (d x y)
def rrECoarse3336 {X Y : Type} (d : X → X → ENNReal) (e : Y → Y → ENNReal)
    (f : X → Y) : Prop :=
  ∃ A B : GrCtrl, ∃ c : ℝ, 0 < c ∧ ∃ g : Y → X,
    rrEEmb3336 d e A f ∧ rrEEmb3336 e d B g ∧
    (∀ x, d x (g (f x)) ≤ ENNReal.ofReal c) ∧ (∀ y, e y (f (g y)) ≤ ENNReal.ofReal c)
def rrEBound3336 {X Y : Type} [EMetricSpace X] [EMetricSpace Y] (f g : X → Y) : Prop :=
  ∃ F : X × unitInterval → Y, Continuous F ∧
    (∀ x, F (x,0) = f x) ∧ (∀ x, F (x,1) = g x) ∧
    (∃ p : Y → X, rrECoarse3336 edist edist p ∧ ∃ K : ℝ, 0 < K ∧
       ∀ x t, edist x (p (F (x,t))) ≤ ENNReal.ofReal K)

def grMm (Y : Type) [MetricSpace Y] : GrSpace :=
  ⟨Y,dist,fun _ _ => dist_nonneg,dist_self,dist_comm,dist_triangle⟩

def grRipsI {X : Type} [MetricSpace X] {d e : ℝ}
    (h : d < e) (x : GrRSpace X d) : GrRSpace X e :=
  ⟨x.val,by
    obtain ⟨t,ht,hx⟩ := x.property
    exact ⟨t,⟨ht.1,ht.2.1,fun a ha b hb => (ht.2.2 _ ha _ hb).trans h.le⟩,hx⟩⟩

def grRipsHomotopy (M : GrSpace) [TopologicalSpace M.X]
    (X : Type) [MetricSpace X] (d : ℝ) [EMetricSpace (GrRSpace X d)] : Prop :=
  ∃ (f : M.X → GrRSpace X d) (g : GrRSpace X d → M.X),
    Continuous f ∧ Continuous g ∧
    rrECoarse3336 (fun x y => ENNReal.ofReal (M.d x y)) edist f ∧
    rrECoarse3336 edist (fun x y => ENNReal.ofReal (M.d x y)) g ∧
    grBoundHom M M (g ∘ f) id ∧

    ∃ D : ℝ, d < D ∧ ∀ e : ℝ, ∀ he : D ≤ e,
      ∃ _ : EMetricSpace (GrRSpace X e), grRipsMetric X e ∧
       ∀ h : d < e,
         rrEBound3336 (X := GrRSpace X d) (Y := GrRSpace X e)

           (fun x => grRipsI h (f (g x))) (fun x => grRipsI (X:=X) h x)

def claim_58 : Prop :=
  ∀ M : GrSpace, ∀ _ : TopologicalSpace M.X, grCoarseCW M → grUnifContract M →
    ∀ (X : Type) [MetricSpace X] (j : X → M.X), Function.Injective j →
      (∀ x y, M.d (j x) (j y) = dist x y) → grNet M (Set.range j) → grBoundedGeom X →
    ∃ D : ℝ, 0 < D ∧ ∀ d : ℝ, D ≤ d →
      ∃ _ : EMetricSpace (GrRSpace X d), grRipsMetric X d ∧ grRipsHomotopy M X d

abbrev GrLabel := ℕ × ℝ
abbrev GrCluster := GrLabel × ℕ

noncomputable def grTag (p : GrLabel) : ℝ :=
  (2*(p.1:ℝ)+3+(orderIsoIooNegOneOne ℝ p.2).val)⁻¹

lemma grTagRange (p : GrLabel) : 0 < grTag p ∧ grTag p < 1 := by
  have h := (orderIsoIooNegOneOne ℝ p.2).property.1
  have h1 : 1 < 2*(p.1:ℝ)+3+(orderIsoIooNegOneOne ℝ p.2).val := by
    linarith [Nat.cast_nonneg (α:=ℝ) p.1]
  exact ⟨inv_pos.mpr (zero_lt_one.trans h1),inv_lt_one_of_one_lt₀ h1⟩

lemma grTagInj : Function.Injective grTag := by
  intro p q he
  unfold grTag at he
  have h := inv_injective he
  have e : p.1 = q.1 := by
    have hp := (orderIsoIooNegOneOne ℝ p.2).property
    have hq := (orderIsoIooNegOneOne ℝ q.2).property
    rcases lt_trichotomy p.1 q.1 with l|l|l
    · have g : (p.1:ℝ)+1 ≤ q.1 := by exact_mod_cast l
      linarith [hp.2,hq.1]
    · exact l
    · have g : (q.1:ℝ)+1 ≤ p.1 := by exact_mod_cast l
      linarith [hp.1,hq.2]
  refine Prod.ext e ((orderIsoIooNegOneOne ℝ).injective (Subtype.ext ?_))
  rw [e] at h
  linarith

noncomputable def grGap (x : GrCluster) : ℝ := (x.1.1:ℝ)+3
noncomputable def grUD (x y : GrCluster) : ℝ :=
  if x = y then 0 else if x.1 = y.1 then grTag x.1 else max (grGap x) (grGap y)

lemma grGapHigh (x : GrCluster) : 1 < grGap x := by
  unfold grGap
  linarith [Nat.cast_nonneg (α:=ℝ) x.1.1]

lemma grUDcomm (x y : GrCluster) : grUD x y = grUD y x := by
  by_cases he : x=y
  · rw [he]
  by_cases hn : x.1=y.1
  · simp [grUD,he,Ne.symm he,hn]
  · simp [grUD,he,Ne.symm he,hn,Ne.symm hn,max_comm]

lemma grUDpos (x y : GrCluster) (he : x ≠ y) : 0 < grUD x y := by
  rw [grUD,if_neg he]
  split
  · exact (grTagRange _).1
  · exact (zero_lt_one.trans (grGapHigh _)).trans_le (le_max_left ..)

lemma grUDle (x y z : GrCluster) : grUD x z ≤ max (grUD x y) (grUD y z) := by
  by_cases hx : x = y
  · subst y; exact le_max_right .. 
  by_cases hy : y = z
  · subst y; exact le_max_left ..
  by_cases hz : x = z
  · subst z
    simpa [grUD] using ((grUDpos x y hx).le.trans (le_max_left (grUD x y) (grUD y x)))
  rw [grUD,if_neg hz,grUD,if_neg hx,grUD,if_neg hy]
  by_cases ha : x.1=y.1
  · rw [if_pos ha]
    by_cases hb : y.1=z.1
    · rw [if_pos (ha.trans hb)]
      exact le_max_left ..
    · rw [if_neg hb,if_neg (fun h => hb (ha.symm.trans h))]
      have eq : grGap x = grGap y := by simp only [grGap,ha]
      rw [eq]
      exact le_max_right ..
  · rw [if_neg ha]
    by_cases hb : y.1=z.1
    · rw [if_pos hb,if_neg (fun h => ha (h.trans hb.symm))]
      have eq : grGap y = grGap z := by simp only [grGap,hb]
      rw [eq]
      exact le_max_left ..
    · rw [if_neg hb]
      split
      · exact (((grTagRange _).2.le.trans (grGapHigh x).le).trans (le_max_left ..)).trans (le_max_left ..)
      · exact max_le ((le_max_left ..).trans (le_max_left ..)) ((le_max_right ..).trans (le_max_right ..))

lemma grUDnn (x y : GrCluster) : 0 ≤ grUD x y := by
  by_cases he : x=y
  · simp [grUD,he]
  · exact (grUDpos _ _ he).le

noncomputable def grUDmetric : MetricSpace GrCluster where
  dist := grUD
  dist_self x := by simp [grUD]
  dist_comm := grUDcomm
  dist_triangle x y z := (grUDle x y z).trans
    (max_le (le_add_of_nonneg_right (grUDnn _ _)) (le_add_of_nonneg_left (grUDnn _ _)))
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra hne
    exact (grUDpos x y hne).ne h.symm

def grAllTags (F : Set (Set GrCluster)) : Prop :=
  ∀ p : GrLabel, ∃ A ∈ F, ∃ f : ℕ → GrCluster,
    (∀ i, f i ∈ A) ∧ ∀ i j, i ≠ j → grUD (f i) (f j) = grTag p

lemma grSameTag {x y : GrCluster} {p : GrLabel} (h : grUD x y = grTag p) :
    x.1 = p := by
  unfold grUD at h
  split at h
  · exact False.elim ((grTagRange p).1.ne h)
  split at h
  · exact grTagInj h
  · exact False.elim ((grTagRange p).2.not_ge
      (h ▸ ((grGapHigh x).le.trans (le_max_left (grGap x) (grGap y)))))

lemma grBadBound {F : Set (Set GrCluster)} (hc : F.Countable) {B : ℝ}
    (hB : ∀ W ∈ F, ∀ x ∈ W, ∀ y ∈ W, grUD x y ≤ B) : ¬ grAllTags F := by
  intro h
  obtain ⟨n,hn⟩ := exists_nat_gt B
  choose W hw f hf ht using fun t : ℝ => h (n,t)
  have he : ∀ t, (f t 0).1 = (n,t) := fun t => grSameTag (ht t 0 1 (by decide))
  have hi : Function.Injective (fun t : ℝ => (⟨W t,hw t⟩ : F)) := by
    intro s t hst
    have e : W s = W t := congrArg Subtype.val hst
    have hd := hB (W t) (hw t) (f s 0) (e ▸ hf s 0) (f t 0) (hf t 0)
    by_contra hne
    have hne' : (f s 0).1 ≠ (f t 0).1 := by simp [he,hne]
    rw [grUD,if_neg (fun g => hne' (congrArg Prod.fst g)),if_neg hne'] at hd
    have hg := (max_le_iff.mp hd).1
    unfold grGap at hg
    rw [he] at hg
    simp only at hg
    linarith
  letI : Countable F := hc.to_subtype
  letI : Countable ℝ := Function.Injective.countable hi
  exact Cardinal.not_countable_real (Set.to_countable _)

lemma grBadStep {F H : Set (Set GrCluster)} (hs : grStep grUD 1 F H)
    (h : grAllTags F) : grAllTags H := by
  intro p
  obtain ⟨A,ha,f,hf,ht⟩ := h p
  obtain ⟨C,hc,hu,hsep⟩ := hs _ ha
  let Z := fun i : Bool => {n : ℕ | ∃ U ∈ C i, f n ∈ U}
  have hz : ∃ i, (Z i).Infinite := by
    by_contra ne
    have hh : ∀ i, (Z i).Finite := fun i => by
      by_contra hf'
      exact ne ⟨i,hf'⟩
    apply Set.infinite_univ (α:=ℕ)
    apply ((hh false).union (hh true)).subset
    intro n _
    obtain ⟨i,hi⟩ := (hc _).mp (hf n)
    cases i with
    | false => exact Or.inl hi
    | true => exact Or.inr hi
  obtain ⟨i,hi⟩ := hz
  obtain ⟨m,U,hU,hm⟩ := hi.nonempty
  have h1 : ∀ k ∈ Z i, f k ∈ U := by
    rintro k ⟨V,hV,hk⟩
    by_cases e : m = k
    · rwa [← e]
    have eq : U = V := by
      by_contra ne
      have h2 := hsep i U hU V hV ne _ hm _ hk
      rw [ht m k e] at h2
      exact (grTagRange _).2.not_ge h2
    rwa [eq]
  obtain ⟨B,hB,e,he⟩ := hu i U hU
  let g : ℕ ↪ Z i := hi.natEmbedding _
  let v := fun j => (⟨f (g j).val, h1 _ (g j).property⟩ : U)
  refine ⟨B,hB,fun j => (e (v j)).val,fun j => (e (v j)).property,?_⟩
  intro j k hne
  rw [← he]
  exact ht _ _ (fun eq => hne (g.injective (Subtype.ext eq)))

lemma grBadLevel {F : Set (Set GrCluster)} {a : Ordinal.{0}} (h : GrLevel grUD a F) :
    ¬ grAllTags F := by
  induction h with
  | bounded hc hb =>
    obtain ⟨B,hB⟩ := hb
    exact grBadBound hc hB
  | decompose _ _ _ _ hs _ ih =>
    exact fun h => ih 1 zero_lt_one (grBadStep (hs 1 zero_lt_one).2 h)

lemma grBadFDC : ¬ grFDCat grUD Set.univ := by
  rintro ⟨a,ha⟩
  apply grBadLevel ha
  intro p
  exact ⟨Set.univ,rfl,fun i => (p,i),fun _ => Set.mem_univ _,fun i j h => by simp [grUD,h]⟩

lemma grBadDim : grFAD grUD := by
  refine ⟨0,?_⟩
  intro r hr
  let C := fun x : GrCluster => {y | grUD x y < r}
  refine ⟨r,fun _ => Set.range C,?_,?_,?_⟩
  · intro x
    exact ⟨0,C x,⟨x,rfl⟩,by simp [C,grUD,hr]⟩
  · rintro i _ ⟨z,rfl⟩ x hx y hy
    exact (grUDle x z y).trans (max_le (by rw [grUDcomm]; exact le_of_lt hx) (le_of_lt hy))
  · have hm : ∀ x y z, grUD x y < r → grUD y z < r → grUD x z < r :=
      fun x y z h k => (grUDle x y z).trans_lt (max_lt h k)
    rintro i _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h x hx y hy
    by_contra! e
    have h1 : grUD a b < r := hm _ _ _ (hm _ _ _ hx e) (by rw [grUDcomm]; exact hy)
    apply h
    ext z
    exact ⟨fun hz => hm _ _ _ (by rw [grUDcomm]; exact h1) hz,fun hz => hm _ _ _ h1 hz⟩

lemma grFourLE {a b x y p q : ℝ} (h : b ≤ a)
    (ha : a ≤ max x y) (ha' : a ≤ max p q) (hb : b ≤ max x p) (hb' : b ≤ max y q) :
    a + b ≤ x + q ∨ a + b ≤ y + p := by
  rcases le_max_iff.mp ha with e|e <;> rcases le_max_iff.mp ha' with f|f
  · rcases le_max_iff.mp hb' with g|g
    · right; linarith
    · left; linarith
  · left; linarith
  · right; linarith
  · rcases le_max_iff.mp hb with g|g
    · left; linarith
    · right; linarith

lemma grFourUltra {X : GrSpace} (h : ∀ x y z, X.d x z ≤ max (X.d x y) (X.d y z))
    (o : X.X) : grHyper X o := by
  intro x y z
  have h1 := h x y z
  have h2 := h x o z
  rw [X.comm o z] at h2
  have h3 := h y x o
  rw [X.comm y x] at h3
  have h4 := h y z o
  unfold grProd
  apply min_le_iff.mpr
  rcases le_total (X.d y o) (X.d x z) with e|e
  · rcases grFourLE e h1 h2 h3 h4 with p|p
    · left; linarith
    · right; linarith
  · rcases grFourLE e h3 h4 h1 h2 with p|p
    · left; linarith
    · right; linarith

theorem refute_claim_83 : ¬ claim_83 := by
  intro h
  let X := @grMm GrCluster grUDmetric
  let o : X.X := ((0,0),0)
  exact grBadFDC (h X o (grFourUltra (X:=X) grUDle o)).2

def grAncestor {V : Type} (T : SimpleGraph V) (o a x : V) : Prop :=
  T.dist x o = T.dist x a + T.dist a o

lemma grPred {V : Type} {T : SimpleGraph V} (h : T.IsTree) {x o : V} (hne : x ≠ o) :
    ∃ y : V, T.Adj x y ∧ T.dist x o = T.dist y o + 1 := by
  obtain ⟨w,hw⟩ := h.connected.exists_walk_length_eq_dist x o
  cases w with
  | nil => exact False.elim (hne rfl)
  | @cons _ y _ e w =>
    refine ⟨y,e,?_⟩
    have h1 := SimpleGraph.dist_le w
    have h2 := h.connected.dist_triangle (u:=x) (v:=y) (w:=o)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr e] at h2
    rw [SimpleGraph.Walk.length_cons] at hw
    omega

lemma grPredUnique {V : Type} {T : SimpleGraph V} (h : T.IsTree) {x y z o : V}
    (e : T.Adj x y) (f : T.Adj x z) (hy : T.dist x o = T.dist y o + 1)
    (hz : T.dist x o = T.dist z o + 1) : y = z := by
  obtain ⟨u,hu⟩ := h.connected.exists_walk_length_eq_dist y o
  obtain ⟨v,hv⟩ := h.connected.exists_walk_length_eq_dist z o
  have h1 := (u.cons e).isPath_of_length_eq_dist (by rw [SimpleGraph.Walk.length_cons,hu,hy])
  have h2 := (v.cons f).isPath_of_length_eq_dist (by rw [SimpleGraph.Walk.length_cons,hv,hz])
  have eq := Subtype.mk.inj (h.isAcyclic.path_unique ⟨_,h1⟩ ⟨_,h2⟩)
  simpa using congrArg SimpleGraph.Walk.snd eq

lemma grAncStep {V : Type} {T : SimpleGraph V} (h : T.IsTree) {o a x y : V}
    (hx : grAncestor T o a x) (e : T.Adj x y) (hy : T.dist a o ≤ T.dist y o) :
    grAncestor T o a y := by
  unfold grAncestor at *
  have h1 := h.dist_eq_dist_add_one_of_adj o e
  rw [SimpleGraph.dist_comm (u:=o) (v:=x),SimpleGraph.dist_comm (u:=o) (v:=y)] at h1
  rcases h1 with h1|h1
  · have ne : x ≠ a := by
      intro he
      subst x
      omega
    obtain ⟨w,hw,hh⟩ := grPred h ne
    have he := h.connected.dist_triangle (u:=w) (v:=a) (w:=o)
    have ht := h.connected.dist_triangle (u:=x) (v:=w) (w:=o)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hw] at ht
    have hg := grPredUnique h e hw h1 (by omega)
    subst w
    omega
  · have e1 := h.connected.dist_triangle (u:=y) (v:=a) (w:=o)
    have e2 := h.connected.dist_triangle (u:=y) (v:=x) (w:=a)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr e.symm] at e2
    omega

lemma grAncExists {V : Type} {T : SimpleGraph V} (h : T.IsTree) {o x : V}
    {k : ℕ} (hk : k ≤ T.dist x o) : ∃ a, T.dist a o = k ∧ grAncestor T o a x := by
  by_cases he : k = T.dist x o
  · exact ⟨x,he.symm,by simp [grAncestor]⟩
  have hx : x ≠ o := fun eq => by subst x; simp at hk he; omega
  obtain ⟨y,e,hy⟩ := grPred h hx
  obtain ⟨a,ha,g⟩ := grAncExists (x:=y) (o:=o) (k:=k) h (by omega)
  exact ⟨a,ha,grAncStep h g e.symm (by omega)⟩
termination_by T.dist x o
decreasing_by omega

lemma grAncUnique {V : Type} {T : SimpleGraph V} (h : T.IsTree) {o a b x : V}
    (ha : grAncestor T o a x) (hb : grAncestor T o b x)
    (he : T.dist a o = T.dist b o) : a = b := by
  by_cases eh : T.dist x o = T.dist a o
  · unfold grAncestor at *
    have e1 : x = a := h.connected.dist_eq_zero_iff.mp (by omega)
    have e2 : x = b := h.connected.dist_eq_zero_iff.mp (by omega)
    exact e1.symm.trans e2
  have hx : x ≠ o := by
    intro eq
    subst x
    unfold grAncestor at ha
    rw [SimpleGraph.dist_self] at ha eh
    omega
  obtain ⟨y,e,hy⟩ := grPred h hx
  have hl : T.dist a o ≤ T.dist y o := by unfold grAncestor at ha; omega
  exact grAncUnique h (grAncStep h ha e hl) (grAncStep h hb e (by omega)) he
termination_by T.dist x o
decreasing_by omega

lemma grAncWalk {V : Type} {T : SimpleGraph V} (h : T.IsTree) {o a x y : V}
    (w : T.Walk x y) (hx : grAncestor T o a x)
    (hw : ∀ z ∈ w.support, T.dist a o ≤ T.dist z o) : grAncestor T o a y := by
  induction w with
  | nil => exact hx
  | @cons x y z e w ih =>
    exact ih (grAncStep h hx e (hw _ (by simp)))
      (fun v hv => hw _ (by simp [hv]))

lemma grDepthWalk {V : Type} {T : SimpleGraph V} (h : T.IsTree) (o : V) {x y : V}
    (w : T.Walk x y) : ∀ z ∈ w.support, T.dist x o ≤ w.length + T.dist z o := by
  induction w with
  | nil =>
    intro z hz
    simp at hz
    simp [hz]
  | @cons x y z e w ih =>
    intro t ht
    rw [SimpleGraph.Walk.support_cons,List.mem_cons] at ht
    rcases ht with rfl|ht
    · omega
    have ht' := ih t ht
    have h1 := h.connected.dist_triangle (u:=x) (v:=y) (w:=o)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr e] at h1
    rw [SimpleGraph.Walk.length_cons]
    omega

lemma grLevelCount {X : Type} {d : X → X → ℝ} {a : Ordinal.{0}} {F : Set (Set X)}
    (h : GrLevel d a F) : F.Countable := by
  cases h with
  | bounded hc => exact hc
  | decompose hc => exact hc

lemma grLevelGrow {X : Type} {d : X → X → ℝ} {a b : Ordinal.{0}} {F : Set (Set X)}
    (hab : a ≤ b) (h : GrLevel d a F) : GrLevel d b F := by
  rcases hab.eq_or_lt with rfl|hl
  · exact h
  · exact grRaise (grLevelCount h) hl h

lemma grLevelMerge {X : Type} {d : X → X → ℝ} (α : Ordinal.{0}) :
    ∀ A B : Set (Set X), GrLevel d α A → GrLevel d α B → GrLevel d α (A ∪ B) := by
  induction α using WellFoundedLT.induction with
  | ind a ih =>
    intro A B ha hb
    cases ha with
    | bounded ca hA =>
      cases hb with
      | bounded cb hB =>
        obtain ⟨R,hR⟩ := hA
        obtain ⟨S,hS⟩ := hB
        refine GrLevel.bounded (ca.union cb) ⟨max R S,?_⟩
        rintro U (hu|hu) x hx y hy
        · exact (hR _ hu x hx y hy).trans (le_max_left ..)
        · exact (hS _ hu x hx y hy).trans (le_max_right ..)
      | decompose _ hh => exact (lt_irrefl _ hh).elim
    | decompose ca hp β C hc lc =>
      cases hb with
      | bounded => exact (lt_irrefl _ hp).elim
      | decompose cb _ γ D hd ld =>
        apply grDecomp (ca.union cb) hp
        intro r hr
        obtain ⟨hβ,h1⟩ := hc r hr
        obtain ⟨hγ,h2⟩ := hd r hr
        have hlt := max_lt hβ hγ
        have ht := ih _ hlt (C r) (D r)
          (grLevelGrow (le_max_left ..) (lc r hr)) (grLevelGrow (le_max_right ..) (ld r hr))
        refine ⟨_,hlt,_,?_,ht⟩
        rintro W (hW|hW)
        · obtain ⟨F,hF,hS,hs⟩ := h1 W hW
          refine ⟨F,hF,?_,hs⟩
          intro i U hu
          obtain ⟨U',hU,h⟩ := hS i U hu
          exact ⟨U',Or.inl hU,h⟩
        · obtain ⟨F,hF,hS,hs⟩ := h2 W hW
          refine ⟨F,hF,?_,hs⟩
          intro i U hu
          obtain ⟨U',hU,h⟩ := hS i U hu
          exact ⟨U',Or.inr hU,h⟩

def grUniform {X : Type} (d : X → X → ℝ) (P : Set X → Prop) : Prop :=
  ∃ a, ∀ A : Set (Set X), A.Countable → (∀ W ∈ A, P W) → GrLevel d a A

lemma grUniformMerge {X : Type} {d : X → X → ℝ} {P Q : Set X → Prop}
    (hp : grUniform d P) (hq : grUniform d Q) : grUniform d (fun W => P W ∨ Q W) := by
  obtain ⟨a,h⟩ := hp
  obtain ⟨b,g⟩ := hq
  refine ⟨max a b,?_⟩
  intro A ha hA
  have e : A = {W ∈ A | P W} ∪ {W ∈ A | Q W} := by
    ext W
    exact ⟨fun hw => (hA W hw).imp (fun hv => ⟨hw,hv⟩) (fun hv => ⟨hw,hv⟩),
      fun h => h.elim (fun e => e.1) (fun e => e.1)⟩
  rw [e]
  exact grLevelMerge _ _ _ (grLevelGrow (le_max_left ..)
     (h _ (ha.mono (fun _ hw => hw.1)) (fun _ hw => hw.2)))
    (grLevelGrow (le_max_right ..) (g _ (ha.mono (fun _ hw => hw.1)) (fun _ hw => hw.2)))

lemma grUniformSplit {X : Type} [Countable X] {d : X → X → ℝ} (hd : ∀ x, d x x = 0)
    {P : Set X → Prop} (h : ∀ r : ℝ, 0 < r → ∃ Q, grUniform d Q ∧
      ∀ W, P W → ∃ C, grLocal d r W Q C) : grUniform d P := by
  classical
  choose! Q a ha hs using (show ∀ r : ℝ, 0 < r → ∃ Q, ∃ a,
        (∀ A : Set (Set X), A.Countable → (∀ W ∈ A, Q W) → GrLevel d a A) ∧
        ∀ W, P W → ∃ C, grLocal d r W Q C from by
    intro r hr
    obtain ⟨Q,⟨a,ha⟩,hs⟩ := h r hr
    exact ⟨Q,a,ha,hs⟩)
  let b := (⨆ r, a r) + 1
  refine ⟨b,?_⟩
  intro A hc hA
  apply grDecomp hc (zero_le.trans_lt (lt_add_of_pos_right _ one_pos))
  intro r hr
  obtain ⟨B,hB,hg,_,hQ⟩ := grJoinLocal (P:=Q r) (Q:=fun _ => True) hd hr hc
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) (fun W hw => hs r hr W (hA W hw))
  exact ⟨a r,(Ordinal.le_iSup a r).trans_lt (lt_add_of_pos_right _ one_pos),
    B,hg,ha r hr B hB hQ⟩

lemma grUniformCut {X : Type} [Countable X] {d : X → X → ℝ} (hd : ∀ x, d x x = 0)
    {P Q R : Set X → Prop} (hp : grUniform d P) (hq : grUniform d Q)
    (h : ∀ W, R W → ∃ A B, P A ∧ Q B ∧ W = A ∪ B) : grUniform d R := by
  apply grUniformSplit hd
  intro r hr
  refine ⟨_,grUniformMerge hp hq,?_⟩
  intro W hw
  obtain ⟨A,B,hA,hB,rfl⟩ := h W hw
  let U := fun i : Bool => if i then A else B
  refine ⟨fun i => {V | V = U i ∧ V.Nonempty},?_,?_,?_⟩
  · intro x
    constructor
    · rintro (hx|hx)
      · exact ⟨true,A,⟨rfl,x,hx⟩,hx⟩
      · exact ⟨false,B,⟨rfl,x,hx⟩,hx⟩
    · rintro ⟨i,_,⟨rfl,_⟩,hx⟩
      cases i
      · exact Or.inr hx
      · exact Or.inl hx
  · rintro i _ ⟨rfl,hne⟩
    cases i
    · exact ⟨hne,Set.subset_union_right,Or.inr hB⟩
    · exact ⟨hne,Set.subset_union_left,Or.inl hA⟩
  · rintro i _ ⟨rfl,_⟩ _ ⟨rfl,_⟩ he
    exact (he rfl).elim

def grBallPart {G V : Type} (T : SimpleGraph V) (a : G → V → V) (x : V)
    (n : ℕ) (W : Set G) : Prop :=
  ∃ o : V, ∀ g ∈ W, T.dist (a g x) o ≤ n

lemma grFiniteCentres {G V : Type} [Countable G] {d : G → G → ℝ}
    (hd : ∀ g, d g g = 0) {T : SimpleGraph V} {a : G → V → V} {n : ℕ}
    (h : ∀ x, grUniform d (grBallPart T a x n)) {F : Set V} (hf : F.Finite)
    (x : V) :
    grUniform d (fun W => ∃ o : V, ∀ g ∈ W, ∃ y ∈ F, T.dist (a g y) o ≤ n) := by
  classical
  induction F, hf using Set.Finite.induction_on with
  | empty =>
    obtain ⟨b,hb⟩ := h x
    refine ⟨b, fun A hA hA' => hb A hA ?_⟩
    intro W hw
    obtain ⟨o,ho⟩ := hA' W hw
    refine ⟨o,fun g hg => ?_⟩
    obtain ⟨_,he,_⟩ := ho g hg
    exact he.elim
  | @insert y F hy hF ih =>
    apply grUniformCut hd (h y) ih
    intro W hw
    obtain ⟨o,ho⟩ := hw
    let U := {g | g ∈ W ∧ T.dist (a g y) o ≤ n}
    refine ⟨U,W \ U,⟨o,fun _ hg => hg.2⟩,⟨o,?_⟩,?_⟩
    · intro g hg
      obtain ⟨z,hz,hdz⟩ := ho g hg.1
      rcases Set.mem_insert_iff.mp hz with rfl|hz
      · exact (hg.2 ⟨hg.1,hdz⟩).elim
      · exact ⟨z,hz,hdz⟩
    · ext g
      change g ∈ W ↔ g ∈ U ∨ g ∈ W ∧ g ∉ U
      by_cases hu : g ∈ U
      · exact ⟨fun _ => .inl hu,fun _ => hu.1⟩
      · simp [hu]

lemma grZeroFibre {G V : Type} [Group G] [Countable G] {l : G → ℝ}
    (hl : grLength l) {T : SimpleGraph V} (ht : T.IsTree)
    {a : G → V → V} (one : ∀ x, a 1 x = x)
    (mul : ∀ g h x, a (g*h) x = a g (a h x))
    (stab : ∀ x, ∃ H : Subgroup G, (∀ g, g ∈ H ↔ a g x = x) ∧ grGFDC H)
    (x : V) : grUniform (grLD l) (grBallPart T a x 0) := by
  classical
  obtain ⟨H,he,hH⟩ := stab x
  have hd : ∀ g, grLD l g g = 0 := (grDistOfL l hl.1).self
  have h : grFDCat (grLD l) (H : Set G) :=
    grNear hl H hH _ ⟨0,le_rfl,fun g hg => ⟨⟨g,hg⟩,(hd g).le⟩⟩
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun A hc ha => grSame hd hb hc ?_⟩
  intro W hw
  obtain ⟨o,ho⟩ := ha W hw
  have h0 : ∀ g ∈ W, a g x = o := fun g hg =>
    ht.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (ho g hg))
  by_cases hn : W.Nonempty
  · obtain ⟨g,hg⟩ := hn
    let q : W → (H : Set G) := fun y => ⟨g⁻¹*y.val,by
      change g⁻¹*y.val ∈ H
      rw [he,mul,h0 _ y.property,← h0 g hg,← mul,inv_mul_cancel,one]⟩
    exact ⟨_,Set.mem_singleton _,q,fun i j => (grLDinv l g⁻¹ i.val j.val).symm⟩
  · exact ⟨_,Set.mem_singleton _,fun i => (hn ⟨i,i.property⟩).elim,fun i _ => (hn ⟨i,i.property⟩).elim⟩

lemma grFiniteTrace {G V : Type} [Group G] {l : G → ℝ} (hl : grLength l)
    {T : SimpleGraph V} (ht : T.IsTree)
    {a : G → V → V} (mul : ∀ g h x, a (g*h) x = a g (a h x))
    (adj : ∀ g x y, T.Adj x y ↔ T.Adj (a g x) (a g y))
    (x : V) (r : ℝ) :
    ∃ F : Set V, F.Finite ∧ x ∈ F ∧ ∀ g k : G, grLD l g k < r →
      ∃ w : T.Walk (a g x) (a k x), ∀ v ∈ w.support, ∃ y ∈ F, a g y = v := by
  classical
  choose w hw using fun t : G => ht.connected.exists_walk_length_eq_dist x (a t x)
  let F := ⋃ t ∈ {t | l t ≤ r}, {v | v ∈ (w t).support}
  have hF : F.Finite := (hl.2.2 r).biUnion fun t _ => (w t).support.finite_toSet
  refine ⟨insert x F,hF.insert x,Set.mem_insert x F,?_⟩
  intro g k h
  let t := g⁻¹*k
  let f : T →g T := ⟨a g,fun {u v} e => (adj g u v).mp e⟩
  have hlast : a k x = f (a t x) := by
    change a k x = a g (a (g⁻¹*k) x)
    rw [← mul,mul_inv_cancel_left]
  rw [hlast]
  refine ⟨(w t).map f,?_⟩
  intro v hv
  rw [SimpleGraph.Walk.support_map,List.mem_map] at hv
  obtain ⟨u,hu,rfl⟩ := hv
  exact ⟨u,Set.mem_insert_of_mem _ (Set.mem_biUnion (show t ∈ {t | l t ≤ r} from h.le) hu),rfl⟩

lemma grBallFibre {G V : Type} [Group G] [Countable G] {l : G → ℝ}
    (hl : grLength l) {T : SimpleGraph V} (ht : T.IsTree)
    {a : G → V → V} (one : ∀ x, a 1 x = x)
    (mul : ∀ g h x, a (g*h) x = a g (a h x))
    (adj : ∀ g x y, T.Adj x y ↔ T.Adj (a g x) (a g y))
    (stab : ∀ x, ∃ H : Subgroup G, (∀ g, g ∈ H ↔ a g x = x) ∧ grGFDC H)
    (n : ℕ) (x : V) : grUniform (grLD l) (grBallPart T a x n) := by
  classical
  have hd : ∀ g, grLD l g g = 0 := (grDistOfL l hl.1).self
  have hz := grZeroFibre hl ht one mul stab x
  induction n generalizing x with
  | zero => exact hz
  | succ n ih =>
    apply grUniformSplit hd
    intro r hr
    obtain ⟨F,hF,hx,hpath⟩ := grFiniteTrace hl ht mul adj x r
    have hu := grFiniteCentres hd (fun v => ih v (grZeroFibre hl ht one mul stab v)) hF x
    refine ⟨_,grUniformMerge hu hz,?_⟩
    rintro W ⟨o,ho⟩
    let U := {g | g ∈ W ∧ ∃ y ∈ F, T.dist (a g y) o ≤ n}
    let L := fun v => {g | g ∈ W ∧ g ∉ U ∧ a g x = v}
    let C := fun i : Bool => if i then {S | S = U ∧ S.Nonempty} else
      {S | (∃ v, S = L v) ∧ S.Nonempty}
    refine ⟨C,?_,?_,?_⟩
    · intro g
      constructor
      · intro hg
        by_cases hi : g ∈ U
        · exact ⟨true,U,⟨rfl,g,hi⟩,hi⟩
        · exact ⟨false,L (a g x),⟨⟨a g x,rfl⟩,g,hg,hi,rfl⟩,hg,hi,rfl⟩
      · rintro ⟨i,S,hs,hg⟩
        cases i
        · obtain ⟨⟨v,rfl⟩,_⟩ := (show (∃ v, S = L v) ∧ S.Nonempty from hs)
          exact hg.1
        · obtain ⟨rfl,_⟩ := (show S = U ∧ S.Nonempty from hs)
          exact hg.1
    · intro i S hs
      cases i
      · obtain ⟨⟨v,rfl⟩,hne⟩ := (show (∃ v, S = L v) ∧ S.Nonempty from hs)
        refine ⟨hne,fun _ h => h.1,.inr ⟨v,?_⟩⟩
        intro g hg
        rw [hg.2.2,SimpleGraph.dist_self]
      · obtain ⟨rfl,hne⟩ := (show S = U ∧ S.Nonempty from hs)
        exact ⟨hne,fun _ h => h.1,.inl ⟨o,fun _ h => h.2⟩⟩
    · intro i S hs R hR ne g hg k hk
      cases i
      · obtain ⟨⟨v,rfl⟩,_⟩ := (show (∃ v, S = L v) ∧ S.Nonempty from hs)
        obtain ⟨⟨u,rfl⟩,_⟩ := (show (∃ u, R = L u) ∧ R.Nonempty from hR)
        by_contra! hlt
        obtain ⟨w,hw⟩ := hpath g k hlt
        have h1 : n < T.dist (a g x) o := lt_of_not_ge fun he => hg.2.1 ⟨hg.1,x,hx,he⟩
        have h2 := ho g hg.1
        have h3 := ho k hk.1
        have h4 : grAncestor T o (a g x) (a g x) := by simp [grAncestor]
        have h5 := grAncWalk ht w h4 (by
          intro z hz'
          obtain ⟨y,hy,rfl⟩ := hw z hz'
          have hy' : n < T.dist (a g y) o := lt_of_not_ge fun he => hg.2.1 ⟨hg.1,y,hy,he⟩
          omega)
        unfold grAncestor at h5
        have hh : a k x = a g x := ht.connected.dist_eq_zero_iff.mp (by omega)
        exact ne (congrArg L (hg.2.2.symm.trans (hh.symm.trans hk.2.2)))
      · exact (ne ((show S = U ∧ S.Nonempty from hs).1.trans
          (show R = U ∧ R.Nonempty from hR).1.symm)).elim

lemma grBandCover {V : Type} {T : SimpleGraph V} (ht : T.IsTree)
    (o : V) (k : ℕ) (hk : 0 < k) :
    ∃ (colour : V → Bool) (centre : V → V),
    (∀ x, T.dist x (centre x) ≤ 2*k) ∧
    (∀ x y, colour x = colour y → T.dist x y ≤ k → centre x = centre y) := by
  classical
  let band := fun x => T.dist x o / k
  let cut := fun x => band x * k - k
  have lb : ∀ x, band x * k ≤ T.dist x o := fun _ => Nat.div_mul_le_self _ _
  have ub : ∀ x, T.dist x o < band x * k + k := by
    intro x
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  have ha : ∀ x, ∃ b, T.dist b o = cut x ∧ grAncestor T o b x :=
    fun x => grAncExists ht ((Nat.sub_le ..).trans (lb x))
  choose centre dep an using ha
  let colour := fun v => decide (band v % 2 = 0)
  refine ⟨colour,centre,?_,?_⟩
  · intro x
    have h := an x
    unfold grAncestor at h
    have h' := dep x
    unfold cut at h'
    have := ub x
    omega
  intro x y hc hd
  have hc' : band x % 2 = 0 ↔ band y % 2 = 0 := by
    simpa [colour] using hc
  have bound : ∀ u v, T.dist u v ≤ k → band u < band v + 2 := by
    intro u v huv
    by_contra! hle
    have hmul := Nat.mul_le_mul_right k hle
    rw [Nat.add_mul,Nat.two_mul] at hmul
    have ht' := ht.connected.dist_triangle (u:=u) (v:=v) (w:=o)
    have hl := lb u
    have hu := ub v
    omega
  have hx := bound x y hd
  have hy := bound y x (by rwa [SimpleGraph.dist_comm])
  have he : band x = band y := by omega
  obtain ⟨w,hw⟩ := ht.connected.exists_walk_length_eq_dist x y
  have hwalk := grAncWalk ht w (an x) (by
    intro t ht'
    have hw' := grDepthWalk ht o w t ht'
    rw [dep]
    unfold cut
    have := lb x
    omega)
  exact grAncUnique ht hwalk (an y) (by rw [dep,dep]; unfold cut; rw [he])

lemma grOrbitScale {G V : Type} [Group G] {l : G → ℝ} (hl : grLength l)
    {T : SimpleGraph V} (ht : T.IsTree)
    {a : G → V → V} (mul : ∀ g h x, a (g*h) x = a g (a h x))
    (adj : ∀ g x y, T.Adj x y ↔ T.Adj (a g x) (a g y))
    (x : V) (r : ℝ) :
    ∃ k : ℕ, 0 < k ∧ ∀ g h : G, grLD l g h < r → T.dist (a g x) (a h x) ≤ k := by
  classical
  obtain ⟨b,hb⟩ := ((hl.2.2 r).image (fun g => T.dist x (a g x))).bddAbove
  refine ⟨b+1,by omega,?_⟩
  intro g h he
  let f : T →g T := ⟨a g,fun {u v} e => (adj g u v).mp e⟩
  obtain ⟨w,hw⟩ := ht.connected.exists_walk_length_eq_dist x (a (g⁻¹*h) x)
  have hp := SimpleGraph.dist_le (w.map f)
  rw [SimpleGraph.Walk.length_map,hw] at hp
  have ht' : f (a (g⁻¹*h) x) = a h x := by
    change a g (a (g⁻¹*h) x) = a h x
    rw [← mul,mul_inv_cancel_left]
  rw [ht'] at hp
  exact hp.trans ((hb ⟨g⁻¹*h,he.le,rfl⟩).trans (Nat.le_succ b))

theorem prove_claim_23 : claim_23 := by
  classical
  intro G V _ _ T ht a one mul adj _noinv stab
  obtain ⟨o⟩ := ht.connected.nonempty
  obtain ⟨l,hl⟩ := grGetLength G
  have hd : ∀ g, grLD l g g = 0 := (grDistOfL l hl.1).self
  have hu : grUniform (grLD l) (fun _ => True) := by
    apply grUniformSplit hd
    intro r hr
    obtain ⟨k,hk,move⟩ := grOrbitScale hl ht mul adj o r
    obtain ⟨c,f,hf,hsep⟩ := grBandCover ht o k hk
    refine ⟨_,grBallFibre hl ht one mul adj stab (2*k) o,?_⟩
    intro W _
    let piece := fun (i : Bool) (x : V) => {g : G | g ∈ W ∧ c (a g o) = i ∧ f (a g o) = x}
    let C := fun i => {U : Set G | (∃ x, U = piece i x) ∧ U.Nonempty}
    refine ⟨C,?_,?_,?_⟩
    · intro g
      constructor
      · intro hg
        exact ⟨c (a g o),piece (c (a g o)) (f (a g o)),
          ⟨⟨_,rfl⟩,g,hg,rfl,rfl⟩,hg,rfl,rfl⟩
      · rintro ⟨i,_,⟨⟨x,rfl⟩,_⟩,hg⟩
        exact hg.1
    · rintro i _ ⟨⟨x,rfl⟩,hne⟩
      refine ⟨hne,fun _ h => h.1,x,?_⟩
      intro g hg
      rw [← hg.2.2]
      exact hf _
    · rintro i _ ⟨⟨x,rfl⟩,_⟩ _ ⟨⟨y,rfl⟩,_⟩ hne g hg h hh
      by_contra! he
      have he' := hsep _ _ (hg.2.1.trans hh.2.1.symm) (move g h he)
      exact hne (congrArg (piece i) (hg.2.2.symm.trans (he'.trans hh.2.2)))
  obtain ⟨b,hb⟩ := hu
  exact ⟨l,hl,b,hb _ (Set.countable_singleton _) (fun _ _ => trivial)⟩

def claim_77 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (A : RrFam X) (B : RrFam Y),
    A.Countable → B.Countable → ∀ F, rrMaps A B F →
    ∀ C : RrFam Y, C.Countable → rrSub C B →
    rrSub (rrPull F C) A ∧ (F.Countable → (rrPull F C).Countable)

theorem prove_claim_77 : claim_77 := by
  intro X Y _ _ A B ha hb F h C hc hC
  refine ⟨rrMembers77Proof X Y A B ha hb F h C hc hC,?_⟩
  intro hf
  apply ((hf.prod hc).image (fun p => rrPre p.1 p.2)).mono
  rintro W ⟨f,hf',v,hv,rfl⟩
  exact ⟨(f,v),⟨hf',hv⟩,rfl⟩

noncomputable def rrMapsAt (t : ℝ) : RrMap ℝ ℝ := by
  classical
  exact ⟨Set.univ,Set.univ,fun x =>
    ⟨if x.val ∈ ({0,t} : Set ℝ) then 1 else 0,Set.mem_univ _⟩⟩

theorem rrPullSizeTest :
    let A : RrFam ℝ := {Set.univ}
    let C : RrFam ℝ := {{1}}
    let F := Set.range rrMapsAt
    A.Countable ∧ C.Countable ∧ rrMaps A A F ∧ rrSub C A ∧
      rrSub (rrPull F C) A ∧ ¬ (rrPull F C).Countable := by
  classical
  intro A C F
  have hm : rrMaps A A F := by
    constructor
    · rintro _ ⟨t,rfl⟩
      exact ⟨rfl,rfl⟩
    · rintro _ rfl
      exact ⟨_,Set.mem_range_self (0:ℝ),rfl⟩
  have hs : rrSub C A := fun _ _ => ⟨Set.univ,rfl,Set.subset_univ _⟩
  have hA : A.Countable := Set.countable_singleton _
  have hC : C.Countable := Set.countable_singleton _
  refine ⟨hA,hC,hm,hs,(prove_claim_77 ℝ ℝ A A hA hA F hm C hC hs).1,?_⟩
  intro h
  have hpre : ∀ t : ℝ, ({0,t} : Set ℝ) ∈ rrPull F C := by
    intro t
    refine ⟨rrMapsAt t,Set.mem_range_self t,{1},rfl,?_⟩
    ext x
    by_cases he : x = 0 ∨ x = t <;> simp [rrPre,rrMapsAt,he] <;> tauto
  let S := ⋃ t ∈ rrPull F C, if t.Finite then t else ∅
  have hs' : S.Countable := h.biUnion fun t _ => by
    split
    · exact Set.Finite.countable (by assumption)
    · exact Set.countable_empty
  apply Cardinal.not_countable_real
  apply hs'.mono
  intro t _
  refine Set.mem_biUnion (hpre t) ?_
  have hf : ({0,t} : Set ℝ).Finite := (Set.finite_singleton t).insert 0
  simp [hf]

def grFiniteDimWithCountableCovers {X : Type} (d : X → X → ℝ) : Prop :=
  ∃ n : ℕ, ∀ r : ℝ, 0 < r → ∃ B : ℝ, ∃ U : Fin (n+1) → Set (Set X),
    (∀ i, (U i).Countable) ∧
    (∀ x, ∃ i, ∃ A ∈ U i, x ∈ A) ∧
    (∀ i, ∀ A ∈ U i, ∀ x ∈ A, ∀ y ∈ A, d x y ≤ B) ∧
    (∀ i, ∀ A ∈ U i, ∀ C ∈ U i, A ≠ C → ∀ x ∈ A, ∀ y ∈ C, r ≤ d x y)

def grCountableReading24 : Prop :=
  ∀ (X : Type) [MetricSpace X],
    (grFiniteDimWithCountableCovers (X:=X) dist ↔ ∃ n : ℕ, grClassAt dist (Set.univ : Set X) n) ∧
    (grFiniteDimWithCountableCovers (X:=X) dist → grFDCat dist (Set.univ : Set X))

def grSingleVariable39 : Prop :=
  ∀ (K : Type) [Field K] [Countable K], grSDE K → grSDE (FractionRing (Polynomial K))

def grExactAllCovers {X : Type} [MetricSpace X] (A : RrFam X) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ,
    ∀ W ∈ A, ∃ U : Set (Set X), grPartition W (fun i : U => i.val) R ε B

def grFreeCover26 : Prop :=
  ∀ (X : Type) [MetricSpace X] (A : RrFam X), A.Countable →
    (grExactAllCovers A ↔ grDGExact A)
def grFreeCover27 : Prop :=
  ∀ (X : Type) [MetricSpace X],
    (grYu X → grExactAllCovers {(Set.univ : Set X)}) ∧
    (grBoundedGeom X → grExactAllCovers {(Set.univ : Set X)} → grYu X)

/- A direct proof for countable families. We select all coarse covers first.
   For a given color and scale, add the pieces at increasing levels to a
   protected set S. Each x in S has a bounded neighborhood I inside S,
   stable under jumps of size < 8r. This avoids any separability assumption. -/
variable {Z24 : Type} [MetricSpace Z24]
def q24near (r : ℝ) (S : Set Z24) (x : Z24) := ∃ y ∈ S, dist x y < r
def q24diam (D : ℝ) (S : Set Z24) := ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D
def q24gap (r : ℝ) (F : RrFam Z24) :=
  ∀ U ∈ F, ∀ V ∈ F, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, r ≤ dist x y
def q24isle (r D : ℝ) (S I : Set Z24) :=
  I ⊆ S ∧ q24diam D I ∧ ∀ x ∈ I, ∀ y ∈ S, dist x y < 8*r → y ∈ I
def q24reg (r D : ℝ) (S : Set Z24) :=
  ∀ x ∈ S, ∃ I : Set Z24, x ∈ I ∧ q24isle r D S I
def q24add (r D t : ℝ) (S V : Set Z24) : Set Z24 :=
  {x | ∃ I : Set Z24, x ∈ I ∧ q24isle r D S I ∧ ∃ z ∈ I, q24near t V z}
def q24fan (r D : ℝ) (S W : Set Z24) : Set Z24 :=
  W ∪ {x | q24near (2*r) (q24add r D r S W) x}
def q24bank (r D : ℝ) (S W : Set Z24) : Set Z24 :=
  q24fan r D S W ∪ q24add r D (8*r) S (q24fan r D S W)
def q24next (r D : ℝ) (S : Set Z24) (F : RrFam Z24) :=
  S ∪ ⋃ W ∈ F, q24fan r D S W

lemma q24close {x y z : Z24} {a b : ℝ} (h : dist x y < a) (g : dist y z < b) :
    dist x z < a+b := (dist_triangle x y z).trans_lt (add_lt_add h g)
lemma q24size {r D t : ℝ} {S V : Set Z24} {x : Z24} (h : x ∈ q24add r D t S V) :
    q24near (D+t) V x := by
  obtain ⟨I,hx,hi,z,hz,y,hy,hzy⟩ := h
  exact ⟨y,hy,(dist_triangle x z y).trans_lt (add_lt_add_of_le_of_lt (hi.2.1 _ hx _ hz) hzy)⟩

lemma q24buffer {r D : ℝ} {S W : Set Z24} (hr : 0 < r) (hs : q24reg r D S) {x y : Z24}
    (hx : x ∈ q24fan r D S W) (h : q24near r S x) (hy : dist x y < r) :
    y ∈ q24fan r D S W := by
  obtain ⟨z,hz,hxz⟩ := h
  have hz' : z ∈ q24add r D r S W := by
    rcases hx with hw|⟨u,⟨I,hu,hi,hb⟩,hxu⟩
    · obtain ⟨I,hzI,hi⟩ := hs z hz
      exact ⟨I,hzI,hi,z,hzI,x,hw,(dist_comm _ _).trans_lt hxz⟩
    · have hux := (dist_comm u x).trans_lt hxu
      exact ⟨I,hi.2.2 _ hu z hz ((q24close hux hxz).trans (by linarith)),hi,hb⟩
  exact Or.inr ⟨z,hz',(q24close ((dist_comm y x).trans_lt hy) hxz).trans_eq (by ring)⟩

lemma q24bankSize {r D : ℝ} (hr : 0 < r) (hd : 0 ≤ D)
    {S W : Set Z24} {x : Z24} (h : x ∈ q24bank r D S W) :
    q24near (2*D+11*r) W x := by
  have fan {z : Z24} (hz : z ∈ q24fan r D S W) : q24near (D+3*r) W z := by
    rcases hz with hw|⟨u,hu,hzu⟩
    · exact ⟨z,hw,by rw [dist_self];linarith⟩
    obtain ⟨v,hv,huv⟩ := q24size hu
    exact ⟨v,hv,(q24close hzu huv).trans_eq (by ring)⟩
  rcases h with hf|ha
  · obtain ⟨v,hv,hxv⟩ := fan hf
    exact ⟨v,hv,by linarith⟩
  obtain ⟨v,hv,hxv⟩ := q24size ha
  obtain ⟨w,hw,hvw⟩ := fan hv
  exact ⟨w,hw,(q24close hxv hvw).trans_eq (by ring)⟩

lemma q24bankDiam {r D B : ℝ} (hr : 0 < r) (hd : 0 ≤ D)
    {S W : Set Z24} (hb : q24diam B W) :
    q24diam (B+4*D+22*r) (q24bank r D S W) := by
  intro x hx y hy
  obtain ⟨u,hu,hxu⟩ := q24bankSize hr hd hx
  obtain ⟨v,hv,hyv⟩ := q24bankSize hr hd hy
  have huv := hb _ hu _ hv
  linarith [dist_triangle x u y,dist_triangle u v y,dist_comm v y]

lemma q24diff {r D : ℝ} (hr : 0 < r) (hd : 0 ≤ D)
    {S : Set Z24} {F : RrFam Z24} (hf : q24gap (4*D+30*r) F)
    {W V : Set Z24} (hw : W ∈ F) (hv : V ∈ F) {x y : Z24}
    (hx : x ∈ q24bank r D S W) (hy : y ∈ q24bank r D S V) (h : dist x y < 8*r) :
    W = V := by
  by_contra hne
  obtain ⟨u,hu,hxu⟩ := q24bankSize hr hd hx
  obtain ⟨v,hv',hyv⟩ := q24bankSize hr hd hy
  have huv := hf _ hw _ hv hne _ hu _ hv'
  linarith [dist_triangle u x v,dist_triangle x y v,dist_comm u x]

lemma q24regStep {r D B : ℝ} (hr : 0 < r) (hd : 0 ≤ D) (hb : 0 ≤ B)
    {S : Set Z24} (hs : q24reg r D S) {F : RrFam Z24} (hf : q24gap (4*D+30*r) F)
    (hB : ∀ W ∈ F, q24diam B W) :
    q24reg r (B+4*D+22*r) (q24next r D S F) := by
  intro x hx
  by_cases hx' : ∃ W ∈ F, x ∈ q24bank r D S W
  · obtain ⟨W,hw,hxw⟩ := hx'
    refine ⟨q24bank r D S W,hxw,?_,q24bankDiam hr hd (hB _ hw),?_⟩
    · rintro z (hz | ⟨I,hi,hI,_⟩)
      · exact Or.inr (Set.mem_biUnion hw hz)
      · exact Or.inl (hI.1 hi)
    intro z hz y hy hzy
    rcases hy with hy|hy
    · right
      rcases hz with hz|⟨I,hi,hI,hf'⟩
      · obtain ⟨I,hi,hI⟩ := hs _ hy
        exact ⟨I,hi,hI,y,hi,z,hz,(dist_comm y z).trans_lt hzy⟩
      exact ⟨I,hI.2.2 _ hi _ hy hzy,hI,hf'⟩
    obtain ⟨V,hv,hvy⟩ := Set.mem_iUnion₂.mp hy
    have hWV := q24diff hr hd hf hw hv hz (Or.inl hvy) hzy
    exact Or.inl (hWV.symm ▸ hvy)
  · have hxS : x ∈ S := by
      rcases hx with h|h
      · exact h
      obtain ⟨W,hw,hxw⟩ := Set.mem_iUnion₂.mp h
      exact (hx' ⟨W,hw,Or.inl hxw⟩).elim
    obtain ⟨I,hi,hI⟩ := hs x hxS
    refine ⟨I,hi,fun z hz => Or.inl (hI.1 hz),?_,?_⟩
    · exact fun z hz y hy => (hI.2.1 _ hz _ hy).trans (by linarith)
    intro z hz y hy hzy
    rcases hy with hy|hy
    · exact hI.2.2 z hz y hy hzy
    obtain ⟨W,hw,hyW⟩ := Set.mem_iUnion₂.mp hy
    exact (hx' ⟨W,hw,Or.inr ⟨I,hi,hI,z,hz,y,hyW,hzy⟩⟩).elim

def q24stage (r : ℝ) (D : ℕ → ℝ) (F : ℕ → RrFam Z24) : ℕ → Set Z24
  | 0 => ∅
  | n+1 => q24next r (D n) (q24stage r D F n) (F n)

def q24slice (r D : ℝ) (S : Set Z24) (i : Fin 2) (W : Set Z24) : Set Z24 :=
  {x | x ∈ q24fan r D S W ∧ x ∉ S ∧ (i = 0 ↔ q24near r S x)}

def q24cut (F : ℕ → RrFam Z24) (r : ℝ) (N : ℕ) : Prop :=
  ∃ U : Fin 2 → RrFam Z24, (∀ i, (U i).Countable) ∧
    (∀ x, ∃ i, ∃ V ∈ U i, x ∈ V) ∧ (∀ i, q24gap r (U i)) ∧
    ∀ n : ℕ, N ≤ n → ∃ B : ℝ, ∀ i, ∀ V ∈ U i, ∀ x ∈ V,
      (∃ W ∈ F n, x ∈ W) → ∀ y ∈ V, dist x y ≤ B

set_option maxHeartbeats 2500000 in
lemma q24one {r : ℝ} (hr : 0 < r) (D B : ℕ → ℝ) (F : ℕ → RrFam Z24)
    (hd : ∀ n, 0 ≤ D n) (hb : ∀ n, 0 ≤ B n)
    (hnext : ∀ n, B n + 4*D n + 22*r ≤ D (n+1))
    (hf : ∀ n, q24gap (4*D n + 30*r) (F n))
    (hB : ∀ n, ∀ W ∈ F n, q24diam (B n) W)
    (hc : ∀ n, (F n).Countable) :
    q24cut F r 0 := by
  let S := q24stage r D F
  have ss (n : ℕ) : S (n+1) = q24next r (D n) (S n) (F n) := rfl
  have sm : Monotone S := monotone_nat_of_le_succ fun n _ h => Or.inl h
  have dm : Monotone D := monotone_nat_of_le_succ fun n => by linarith [hnext n,hd n,hb n]
  have reg (n : ℕ) : q24reg r (D n) (S n) := by
    induction n with
    | zero => exact fun _ h => False.elim h
    | succ n ih =>
      intro x hx
      obtain ⟨I,hi,hiS,hiD,hiC⟩ := q24regStep hr (hd n) (hb n) ih (hf n) (hB n) _ hx
      exact ⟨I,hi,hiS,fun y hy z hz => (hiD _ hy _ hz).trans (hnext n),hiC⟩
  let V := fun (i : Fin 2) (n : ℕ) => q24slice r (D n) (S n) i
  let E : Set Z24 := {x | ∀ n, x ∉ S n}
  let U := fun (i : Fin 2) => {W : Set Z24 | i = 0 ∧ W = E} ∪
    ⋃ n : ℕ, V i n '' (F n)
  have decomp (i : Fin 2) (A : Set Z24) (ha : A ∈ U i) :
      i = 0 ∧ A = E ∨ ∃ n, ∃ W ∈ F n, V i n W = A :=
    ha.imp_right Set.mem_iUnion.mp
  have inc (i : Fin 2) {n : ℕ} {W : Set Z24} (hw : W ∈ F n)
      {x : Z24} (hx : x ∈ V i n W) : x ∈ S (n+1) :=
    Or.inr (Set.mem_biUnion hw hx.1)
  have later {i : Fin 2} {n : ℕ} {W : Set Z24} (hw : W ∈ F n)
      {x y : Z24} (hx : x ∈ V i n W) (hxy : dist x y < r) (hi : i = 0) :
      y ∈ S (n+1) :=
    Or.inr (Set.mem_biUnion hw (q24buffer hr (reg n) hx.1 (hx.2.2.mp hi) hxy))
  have gap {i : Fin 2} {n m : ℕ} (hnm : n < m) {W T : Set Z24} (hw : W ∈ F n)
      {x y : Z24} (hx : x ∈ V i n W) (hy : y ∈ V i m T) (hxy : dist x y < r) :
      False := by
    have hi := hy.2.2.mpr ⟨x,sm hnm (inc i hw hx),(dist_comm _ _).trans_lt hxy⟩
    exact hy.2.1 (sm hnm (later hw hx hxy hi))
  refine ⟨U,?_,?_,?_,?_⟩
  · intro i
    have one : {W : Set Z24 | i = 0 ∧ W = E}.Countable :=
      (Set.countable_singleton E).mono (fun _ h => h.2)
    exact one.union
      (Set.countable_iUnion fun n => (hc n).image (V i n))
  · intro x
    by_cases h : x ∈ E
    · exact ⟨0,E,Or.inl ⟨rfl,rfl⟩,h⟩
    have ex : ∃ n, x ∈ S n := by simpa [E] using h
    have start : ∃ n, x ∈ S (n+1) ∧ x ∉ S n := by
      have h0 : x ∉ S 0 := fun h => h
      have h1 := Nat.find_spec ex
      match he : Nat.find ex with
      | 0 => rw [he] at h1; exact (h0 h1).elim
      | n+1 =>
        rw [he] at h1
        exact ⟨n,h1,fun hp => by have hl := Nat.find_min' ex hp;omega⟩
    obtain ⟨n,hx,h0⟩ := start
    rw [ss] at hx
    obtain ⟨W,hw,hf'⟩ := Set.mem_iUnion₂.mp (hx.resolve_left h0)
    let i : Fin 2 := if q24near r (S n) x then 0 else 1
    refine ⟨i,V i n W,Or.inr (Set.mem_iUnion.mpr ⟨n,W,hw,rfl⟩),hf',h0,?_⟩
    by_cases z : q24near r (S n) x <;> simp [i,z]
  · intro i A ha C hc' hne x hx y hy
    by_contra! hxy
    rcases decomp i A ha with ⟨hi,rfl⟩|⟨n,W,hw,rfl⟩ <;>
      rcases decomp i C hc' with ⟨hi',rfl⟩|⟨m,T,ht,rfl⟩
    · exact hne rfl
    · exact hx _ (later ht hy ((dist_comm _ _).trans_lt hxy) hi)
    · exact hy _ (later hw hx hxy hi')
    rcases lt_trichotomy n m with he|he|he
    · exact gap he hw hx hy hxy
    · subst m
      have eq := q24diff hr (hd n) (hf n) hw ht
        (S:=S n) (Or.inl hx.1) (Or.inl hy.1) (show dist x y < 8*r by linarith)
      exact hne (congrArg (V i n) eq)
    exact gap he ht hy hx ((dist_comm _ _).trans_lt hxy)
  · intro n _
    refine ⟨D (n+1),?_⟩
    rintro i A ha x hx ⟨W,hw,hxW⟩ y hy
    have hxS : x ∈ S (n+1) := Or.inr (Set.mem_biUnion hw (Or.inl hxW))
    rcases decomp i A ha with ⟨_,rfl⟩|⟨m,T,ht,rfl⟩
    · exact (hx _ hxS).elim
    have hmn : m ≤ n := le_of_not_gt fun e => hx.2.1 (sm e hxS)
    exact (q24bankDiam hr (hd m) (S:=S m) (hB _ _ ht) x (Or.inl hx.1) y (Or.inl hy.1)).trans
      ((hnext m).trans (dm (Nat.succ_le_succ hmn)))

def q24small {ι : Type} (C : ι → ℕ → RrFam Z24) (s : Finset ι) (A : RrFam Z24) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ B : ℝ, ∀ W ∈ A, ∀ x ∈ W, ∀ y ∈ W,
    (∀ i ∈ s, ∀ V ∈ C i n, x ∉ V) → dist x y ≤ B

lemma q24depth {ι : Type} (C : ι → ℕ → RrFam Z24)
    (hC : ∀ i r, 0 < r → ∃ N, q24cut (C i) r N)
    (s : Finset ι) (A : RrFam Z24) (ha : A.Countable) (hs : q24small C s A) :
    rrDepth s.card A := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    obtain ⟨N,h⟩ := hs
    obtain ⟨B,hB⟩ := h N le_rfl
    exact ⟨B,fun W hw x hx y hy => hB W hw x hx y hy (by simp)⟩
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,rrDepth]
    right
    intro r hr
    obtain ⟨N,U,hU,hu,hg,hb⟩ := hC i r hr
    let V : Set Z24 → Fin 2 → RrFam Z24 := fun W j => (fun T => W ∩ T) '' U j
    let G : RrFam Z24 := ⋃ W ∈ A, ⋃ j, V W j
    have hg' : G.Countable :=
      ha.biUnion fun W _ => Set.countable_iUnion fun j => (hU j).image _
    refine ⟨G,hg',?_,ih G hg' ?_⟩
    · intro W hw
      refine ⟨V W,?_,?_,?_⟩
      · intro x
        constructor
        · intro hx
          obtain ⟨j,T,ht,hx'⟩ := hu x
          exact ⟨j,W ∩ T,⟨T,ht,rfl⟩,hx,hx'⟩
        rintro ⟨_,_,⟨_,_,rfl⟩,h⟩
        exact h.1
      · intro j T ht
        exact Set.mem_biUnion hw (Set.mem_iUnion.mpr ⟨j,ht⟩)
      · rintro j _ ⟨T,ht,rfl⟩ _ ⟨R,hR,rfl⟩ hne x hx y hy
        exact hg j _ ht _ hR (fun he => hne (he ▸ rfl)) _ hx.2 _ hy.2
    obtain ⟨M,hm⟩ := hs
    refine ⟨max M N,?_⟩
    intro n hn
    obtain ⟨B,hB⟩ := hb n ((le_max_right ..).trans hn)
    obtain ⟨D,hD⟩ := hm n ((le_max_left ..).trans hn)
    refine ⟨max B D,?_⟩
    intro P hp
    obtain ⟨W,hw,hp⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨j,T,ht,rfl⟩ := Set.mem_iUnion.mp hp
    intro x hx y hy hno
    by_cases h : ∃ R ∈ C i n, x ∈ R
    · exact (hB j _ ht x hx.2 h y hy.2).trans (le_max_left ..)
    refine (hD _ hw x hx.1 y hy.1 ?_).trans (le_max_right ..)
    intro k hk R hR hxR
    rcases Finset.mem_insert.mp hk with rfl|hk'
    · exact h ⟨R,hR,hxR⟩
    exact hno k hk' R hR hxR

lemma q24forward {d : ℕ} (h : rrDim {(Set.univ : Set Z24)} d) :
    rrDepth (d+1) {(Set.univ : Set Z24)} := by
  have hall (t : ℝ) (ht : 0 < t) :
      ∃ B : ℝ, ∃ F : Fin (d+1) → RrFam Z24, 0 ≤ B ∧
        (∀ x, ∃ i, ∃ V ∈ F i, x ∈ V) ∧ (∀ i, (F i).Countable) ∧
        (∀ i, ∀ W ∈ F i, q24diam B W) ∧ (∀ i, q24gap t (F i)) := by
    obtain ⟨T,hT,hs,R,hR⟩ := h t ht
    obtain ⟨F,hx,hf,hg⟩ := hs Set.univ rfl
    exact ⟨max 0 R,F,le_max_left ..,fun x => (hx x).mp trivial,fun i => hT.mono (hf i),
      fun i W hw a ha b hb => (hR _ (hf i hw) _ ha _ hb).trans (le_max_right ..),hg⟩
  choose! B F hp hc hf hb hg using hall
  let D : ℕ → ℝ := Nat.rec 0 fun n a =>
    B (4*a+30*((n:ℝ)+1)) + 4*a + 22*((n:ℝ)+1)
  let t := fun n : ℕ => 4*D n+30*((n:ℝ)+1)
  have he (n : ℕ) : D (n+1) = B (t n) + 4*D n + 22*((n:ℝ)+1) := rfl
  have hd (n : ℕ) : 0 ≤ D n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [he]
      have hb' := hp (t n) (by unfold t; positivity)
      positivity
  have ht (n : ℕ) : 0 < t n := by have := hd n; unfold t; positivity
  let C := fun (i : Fin (d+1)) (n : ℕ) => F (t n) i
  have hC (i : Fin (d+1)) (r : ℝ) (hr : 0 < r) : ∃ N, q24cut (C i) r N := by
    obtain ⟨N,hN⟩ := exists_nat_gt r
    have hlo (j : ℕ) : r ≤ ((N+j:ℕ):ℝ)+1 := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j]
    have hn (j : ℕ) : B (t (N+j)) + 4*D (N+j) + 22*r ≤ D (N+j+1) := by
      rw [he];linarith [hlo j]
    have hs (j : ℕ) : q24gap (4*D (N+j)+30*r) (C i (N+j)) := by
      intro W hw V hv hne x hx y hy
      exact (show 4*D (N+j)+30*r ≤ t (N+j) by unfold t;linarith [hlo j]).trans
        (hg _ (ht _) i W hw V hv hne x hx y hy)
    obtain ⟨U,hU,hu,hg',hd'⟩ := q24one hr (fun j => D (N+j)) (fun j => B (t (N+j)))
      (fun j => C i (N+j)) (fun j => hd _) (fun j => hp _ (ht _)) hn hs
      (fun j => hb _ (ht _) i) (fun j => hf _ (ht _) i)
    refine ⟨N,U,hU,hu,hg',?_⟩
    intro n hnn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hnn
    exact hd' j (Nat.zero_le _)
  have hs : q24small C Finset.univ {(Set.univ : Set Z24)} := by
    refine ⟨0,fun n _ => ⟨0,?_⟩⟩
    intro W _ x _ y _ hno
    obtain ⟨i,V,hv,hx⟩ := hc _ (ht n) x
    exact (hno i (Finset.mem_univ _) _ hv hx).elim
  simpa only [Finset.card_univ,Fintype.card_fin] using
    (q24depth C hC Finset.univ _ (Set.countable_singleton _) hs)

lemma q24initial (A : RrFam Z24) (ha : A.Countable) (hb : rrBound A) (n : ℕ) :
    rrDim A n := by
  intro r hr
  refine ⟨A,ha,?_,hb⟩
  intro W hw
  refine ⟨fun _ => {W},?_,fun _ => Set.singleton_subset_iff.mpr hw,?_⟩
  · intro x
    constructor
    · exact fun h => ⟨0,W,rfl,h⟩
    · rintro ⟨_,U,h,hx⟩
      exact (show U = W from h) ▸ hx
  intro _ U hu V hv hne
  exact (hne ((show U = W from hu).trans (show V = W from hv).symm)).elim

lemma q24reverse (Z : Type) [MetricSpace Z] (n : ℕ) :
    ∃ d : ℕ, ∀ A : RrFam Z, A.Countable → rrDepth n A → rrDim A d := by
  induction n with
  | zero => exact ⟨0,fun A ha hb => q24initial A ha hb 0⟩
  | succ n ih =>
    obtain ⟨d,ih⟩ := ih
    let I := Fin 2 × Fin (d+1)
    let m := Fintype.card I
    let e := Fintype.equivFin I
    let u : Fin (m+1) → I := fun k =>
      if h : k.val < m then e.symm ⟨k.val,h⟩ else (0,0)
    have surj : Function.Surjective u := by
      intro i
      refine ⟨(e i).castSucc,?_⟩
      have hi : (e i).castSucc.val < m := (e i).isLt
      dsimp only [u]
      rw [dif_pos hi]
      exact e.symm_apply_apply i
    refine ⟨m,?_⟩
    intro A ha h
    rw [rrDepth] at h
    rcases h with hb|hs
    · exact q24initial A ha hb m
    intro r hr
    obtain ⟨B,hb,hS,hD⟩ := hs r hr
    obtain ⟨T,ht,hT,hB⟩ := ih B hb hD r hr
    choose! L hL hsub hgap using hT
    refine ⟨T,ht,?_,hB⟩
    intro W hw
    obtain ⟨C,hC,hU,hg⟩ := hS W hw
    let G : Fin (m+1) → RrFam Z :=
      fun k => ⋃ V ∈ C (u k).1, L V (u k).2
    refine ⟨G,?_,?_,?_⟩
    · intro x
      constructor
      · intro hx
        obtain ⟨i,V,hv,hxv⟩ := (hC x).mp hx
        obtain ⟨j,P,hp,hxp⟩ := (hL _ (hU i hv) x).mp hxv
        obtain ⟨k,hk⟩ := surj (i,j)
        refine ⟨k,P,?_,hxp⟩
        unfold G
        rw [hk]
        exact Set.mem_biUnion hv hp
      rintro ⟨k,P,hp,hxp⟩
      obtain ⟨V,hv,hvP⟩ := Set.mem_iUnion₂.mp hp
      exact (hC x).mpr ⟨_,V,hv,(hL _ (hU _ hv) x).mpr ⟨_,P,hvP,hxp⟩⟩
    · intro k P hp
      obtain ⟨V,hv,hvP⟩ := Set.mem_iUnion₂.mp hp
      exact hsub _ (hU _ hv) _ hvP
    · intro k P hp Q hq hne x hx y hy
      obtain ⟨V,hv,hvP⟩ := Set.mem_iUnion₂.mp hp
      obtain ⟨U,hu,huQ⟩ := Set.mem_iUnion₂.mp hq
      by_cases hVU : V = U
      · subst U
        exact hgap _ (hU _ hv) _ _ hvP _ huQ hne x hx y hy
      apply hg _ _ hv _ hu hVU x _ y _
      · exact (hL _ (hU _ hv) x).mpr ⟨_,P,hvP,hx⟩
      · exact (hL _ (hU _ hu) y).mpr ⟨_,Q,huQ,hy⟩

theorem rrCountableDimFDC {X : Type} [MetricSpace X] :
    ((∃ d : ℕ, rrDim {(Set.univ : Set X)} d) ↔
      ∃ n : ℕ, RrLevel false n {(Set.univ : Set X)}) ∧
    ((∃ d : ℕ, rrDim {(Set.univ : Set X)} d) → rrFDC false {(Set.univ : Set X)}) := by
  let A : RrFam X := {Set.univ}
  have ha : A.Countable := Set.countable_singleton _
  have forward : (∃ d : ℕ, rrDim A d) → ∃ n : ℕ, RrLevel false n A := by
    rintro ⟨d,hd⟩
    exact ⟨d+1,(prove_claim_14.1 X A ha _).mpr (q24forward hd)⟩
  refine ⟨⟨forward,?_⟩,?_⟩
  · rintro ⟨n,h⟩
    obtain ⟨d,hd⟩ := q24reverse X n
    exact ⟨d,hd A ha ((prove_claim_14.1 X A ha n).mp h)⟩
  · intro h
    obtain ⟨n,hn⟩ := forward h
    exact ⟨n,hn⟩

lemma grTallFad3588 : @grFAD GrTall grTallDist := by
  classical
  letI : MetricSpace GrTall := grTallM
  refine ⟨0,?_⟩
  intro r hr
  let U : GrTall → Set GrTall := fun z => {x | grSelect r x = z}
  refine ⟨2*r,fun _ => Set.range U,?_,?_,?_⟩
  · intro x
    exact ⟨0,U (grSelect r x),Set.mem_range_self _,rfl⟩
  · intro _ A hA x hx y hy
    obtain ⟨z,rfl⟩ := hA
    change grSelect r x = z at hx
    change grSelect r y = z at hy
    have hx' := grSelectNear r hr x
    have hy' := grSelectNear r hr y
    rw [hx] at hx'
    rw [hy] at hy'
    change dist x z ≤ r at hx'
    change dist y z ≤ r at hy'
    change dist x y ≤ 2*r
    linarith [dist_triangle x z y, dist_comm z y]
  · intro _ A hA B hB hne x hx y hy
    obtain ⟨z,rfl⟩ := hA
    obtain ⟨w,rfl⟩ := hB
    by_contra! hlt
    change grSelect r x = z at hx
    change grSelect r y = w at hy
    exact hne (congrArg U (hx.symm.trans ((grSelectConst r x y hlt.le).trans hy)))

theorem refute_claim_24 : ¬ claim_24 := by
  classical
  letI : MetricSpace GrTall := grTallM
  intro h
  have hLevels := ((h GrTall).1.mp grTallFad3588)
  obtain ⟨k,hk⟩ := rrCountableDimFDC.1.mpr hLevels
  obtain ⟨A,hA,hs,R,hR⟩ := hk 1 zero_lt_one
  obtain ⟨C,hC,hsub,_⟩ := hs Set.univ rfl
  obtain ⟨n,hn⟩ := exists_nat_gt R
  have p (t : ℝ) : ∃ V : A, GrTall.mk n t ∈ V.val := by
    obtain ⟨i,V,hV,hx⟩ := (hC (GrTall.mk n t)).mp (Set.mem_univ _)
    exact ⟨⟨V,hsub i hV⟩,hx⟩
  choose V hV using p
  have hi : Function.Injective V := by
    intro i j he
    by_contra hne
    have hne' : (GrTall.mk n i) ≠ (GrTall.mk n j) := fun e => hne (congrArg GrTall.label e)
    have hx := hV i
    rw [he] at hx
    have hd : grTallDist ⟨n,i⟩ ⟨n,j⟩ ≤ R :=
      hR (V j).val (V j).property _ hx _ (hV j)
    rw [grTallDist,if_neg hne'] at hd
    simp [grHeight] at hd
    linarith
  letI : Countable A := hA.to_subtype
  letI : Countable ℝ := Function.Injective.countable hi
  exact Cardinal.not_countable_real (Set.to_countable _)

/- Remark 2.0.4 spans pp. 5–6. In a proper metric space a family
   of nonempty r-separated pieces is countable, so even the unindexed
   cover convention reduces to the countable reading of Theorem 4.1. -/
lemma rrSeparatedCount3 {X : Type} [MetricSpace X] [ProperSpace X] {r : ℝ}
    (hr : 0 < r) (U : RrFam X) (hu : q24gap r U) :
    {W ∈ U | W.Nonempty}.Countable := by
  let T := {W ∈ U | W.Nonempty}
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense X
  letI : Countable D := hD.to_subtype
  choose x hx using fun A : T => A.property.2
  have nearD (A : T) : ∃ z : D, dist (x A) z.val < r / 2 := by
    obtain ⟨z,hz,hz'⟩ := hd.exists_dist_lt (x A) (half_pos hr)
    exact ⟨⟨z,hz⟩,hz'⟩
  choose z hz using nearD
  have hi : Function.Injective z := by
    intro A B he
    by_contra hne
    have hh := hu _ A.property.1 _ B.property.1 (fun e => hne (Subtype.ext e)) _ (hx A) _ (hx B)
    have ha := hz A
    rw [he] at ha
    linarith [hz B,dist_triangle (x A) (z B).val (x B),dist_comm (x B) (z B).val]
  exact Set.countable_coe_iff.mp (Function.Injective.countable hi)

lemma rrProperDim3 {X : Type} [MetricSpace X] [ProperSpace X] (h : grFAD (X:=X) dist) :
    ∃ d, rrDim {(Set.univ : Set X)} d := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro r hr
  obtain ⟨B,U,hx,hB,hg⟩ := h r hr
  let C := fun i => {W ∈ U i | W.Nonempty}
  refine ⟨⋃ i, C i,Set.countable_iUnion (fun i => rrSeparatedCount3 hr (U i) (hg i)),?_,B,?_⟩
  · intro W hw
    have he : W = Set.univ := hw
    subst W
    refine ⟨C,?_,fun i _ h => Set.mem_iUnion.mpr ⟨i,h⟩,?_⟩
    · intro x
      obtain ⟨i,V,hv,hxv⟩ := hx x
      exact ⟨fun _ => ⟨i,V,⟨hv,x,hxv⟩,hxv⟩,fun _ => trivial⟩
    exact fun i A ha V hv => hg i A ha.1 V hv.1
  intro W hw
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hw
  exact hB i W hi.1

lemma rrFamilyLevel3 {X : Type} [MetricSpace X] {A : RrFam X} {a : Ordinal.{0}}
    (ha : A.Countable) (h : RrLevel false a A) : GrLevel dist a A := by
  induction h with
  | bounded hb => exact .bounded ha hb
  | split hp n hn β H hs ht ih =>
    have he : n = 1 := hn.resolve_left (by decide)
    subst n
    refine .decompose ha hp β H ?_ (fun r hr => ih r hr (hs r hr).2.1)
    intro r hr
    refine ⟨(hs r hr).1,?_⟩
    intro W hw
    obtain ⟨C,hC,hsub,hgap⟩ := (hs r hr).2.2 W hw
    let i : Bool → Fin 2 := fun b => if b then 1 else 0
    refine ⟨fun b => C (i b),?_,?_,fun b => hgap (i b)⟩
    · intro x
      rw [hC]
      constructor
      · rintro ⟨j,hj⟩
        by_cases he : j = 0
        · subst j
          exact ⟨false,hj⟩
        · have he' : j = 1 := by
            have hj' : j.val < 2 := j.isLt
            have h0 : j.val ≠ 0 := fun e => he (Fin.ext e)
            apply Fin.ext
            change j.val = 1
            omega
          subst j
          exact ⟨true,hj⟩
      exact fun ⟨b,hb⟩ => ⟨i b,hb⟩
    intro b V hv
    exact ⟨V,hsub _ hv,Equiv.refl _,fun _ _ => rfl⟩

theorem prove_claim_3 : claim_3 := by
  refine ⟨fun _ _ A ha => rrWeakConsequences A ha,?_⟩
  intro X _ _ h
  obtain ⟨a,ha⟩ := (rrCountableDimFDC (X:=X)).2 (rrProperDim3 h)
  exact ⟨a,rrFamilyLevel3 (Set.countable_singleton _) ha⟩

def auxThreshold100 : Prop :=
  ¬ ∃ β : ℕ → ℝ, (∀ n, 1 ≤ β n) ∧
    ∀ (X : Type) [MetricSpace X], grRipsAdm X → grBoundedGeom X →
      ∀ a : ℝ, 1 ≤ a → ∀ n, grDimRF (X:=X) a n →
      ∀ C : Set X, ∀ ε : ℝ, 1 ≤ ε → ∀ b : ℝ, a ≤ b →
        ∃ M : ℝ, 0 < M ∧ ∀ m, grScaleLarge m M →
          grSN b (grRel a b C) m (grRF b C) ε ⊆
            grRealize (grRelOn a b (grSetN C (a*ε*β n)) C)
theorem prove_auxThreshold100 : auxThreshold100 := by
  classical
  rintro ⟨β,hβ,h⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (β 0)
  have hb := (hβ 0).trans_lt hk
  let X := ↥({0,(k:ℤ)} : Set ℤ)
  let x : X := ⟨0,by simp⟩
  let y : X := ⟨k,by simp⟩
  have hxy : dist x y = k := by
    change dist (0:ℤ) (k:ℤ) = (k:ℝ)
    simp [Int.dist_eq]
  have ad : grRipsAdm X := by
    refine ⟨fun z r => Set.toFinite _,?_⟩
    intro u v h
    exact Int.pairwise_one_le_dist (fun e => h (Subtype.ext e))
  have eg : ∀ z : X, z = x ∨ z = y := by
    intro z
    have he : z.val = 0 ∨ z.val = (k:ℤ) := z.property
    exact he.imp (fun e => Subtype.ext e) (fun e => Subtype.ext e)
  have bg : grBoundedGeom X := by
    intro r hr
    refine ⟨2,fun z s _ => ?_⟩
    have hs : s ⊆ ({x,y} : Finset X) :=
      fun u _ => by simpa only [Finset.mem_insert,Finset.mem_singleton] using eg u
    exact (Finset.card_le_card hs).trans (by
       exact (Finset.card_insert_le ..).trans (by simp))
  have h0 : grDimRF (X:=X) 1 0 := by
    refine ⟨?_,fun k _ => Nat.zero_le _⟩
    intro t ht
    apply Finset.card_le_one.mpr
    intro u hu v hv
    have hd := ht.2.2 _ hu _ hv
    rcases eg u with e|e <;> rcases eg v with g|g <;> rw [e,g] at hd ⊢
    · exact False.elim (hb.not_ge (hxy ▸ hd))
    · rw [dist_comm] at hd
      exact False.elim (hb.not_ge (hxy ▸ hd))
  obtain ⟨M,hM,hp⟩ := h X ad bg 1 le_rfl 0 h0 {x} 1 le_rfl k hb.le
  obtain ⟨m,hm⟩ := exists_nat_gt (max M 1)
  have hs : grScaleLarge (fun _ => m) M := by
    intro i hi
    have hz := hM.trans ((le_max_left ..).trans_lt hm)
    exact ⟨by exact_mod_cast hz,((le_max_left ..).trans hm.le)⟩
  have ht : 0 ≤ 1*1*β 0 := by simpa using (zero_le_one.trans (hβ 0))
  exact grEdgeFail hxy hb (show 1*1*β 0 < k by simpa using hk)
    ((le_max_right M 1).trans hm.le) ((hp _ hs).trans (rrRelativeIntoPlain {x} hb.le ht))

end Audit.A3637
