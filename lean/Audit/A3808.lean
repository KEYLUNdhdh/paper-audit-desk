import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Matrix.Spectrum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3808

open scoped BigOperators

abbrev GrMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

structure GrGraph (n : ℕ) where
  weight : GrMatrix n
  symmetric : ∀ u v, weight u v = weight v u
  zeroLoop : ∀ u, weight u u = 0
  nonnegative : ∀ u v, 0 ≤ weight u v

def grGraphConnected {n : ℕ} (G : GrGraph n) : Prop :=
  0 < n ∧ ∀ u v, Relation.ReflTransGen (fun a b => 0 < G.weight a b) u v

def grMaxConductance {n : ℕ} (G : GrGraph n) (wmax : ℝ) : Prop :=
  0 < wmax ∧ (∀ u v, G.weight u v ≤ wmax) ∧ ∃ u v, G.weight u v = wmax

def grMinConductance {n : ℕ} (G : GrGraph n) (wmin : ℝ) : Prop :=
  0 < wmin ∧ (∀ u v, 0 < G.weight u v → wmin ≤ G.weight u v) ∧
    ∃ u v, G.weight u v = wmin

noncomputable def grLaplacian {n : ℕ} (G : GrGraph n) : GrMatrix n :=
  fun i j => if i = j then ∑ v, G.weight i v else -G.weight i j

noncomputable def grQuadratic {n : ℕ} (L : GrMatrix n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * L i j * x j

def grMoorePenrose {n : ℕ} (L P : GrMatrix n) : Prop :=
  L * P * L = L ∧ P * L * P = P ∧
    (L * P).transpose = L * P ∧ (P * L).transpose = P * L

noncomputable def grVertexDifference {n : ℕ} (u v : Fin n) (i : Fin n) : ℝ :=
  (if i = u then 1 else 0) - (if i = v then 1 else 0)

noncomputable def grResistance {n : ℕ} (P : GrMatrix n) (u v : Fin n) : ℝ :=
  grQuadratic P (grVertexDifference u v)

theorem grResistance_self {n : ℕ} (P : GrMatrix n) (u : Fin n) : grResistance P u u = 0 := by
  simp [grResistance, grQuadratic, grVertexDifference]

noncomputable def grUnitEdge : GrGraph 2 where
  weight u v := if u = v then 0 else 1
  symmetric u v := by
    by_cases h : u = v
    · simp [h]
    · simp [h, Ne.symm h]
  zeroLoop u := by simp
  nonnegative u v := by split <;> norm_num

theorem grUnitEdgeConnected : grGraphConnected grUnitEdge := by
  refine ⟨by decide, ?_⟩
  intro u v
  by_cases h : u = v
  · subst v
    exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (by simp [grUnitEdge, h])

theorem grUnitEdgeMaximum : grMaxConductance grUnitEdge 1 := by
  refine ⟨by norm_num, ?_, 0, 1, by norm_num [grUnitEdge]⟩
  intro u v
  change (if u = v then (0 : ℝ) else 1) ≤ 1
  split <;> norm_num

noncomputable def grUnitEdgePinv : GrMatrix 2 :=
  fun u v => if u = v then (1/4 : ℝ) else -(1/4)

theorem grUnitEdgePinvCorrect : grMoorePenrose (grLaplacian grUnitEdge) grUnitEdgePinv := by
  unfold grMoorePenrose
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [grLaplacian, grUnitEdge, grUnitEdgePinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]

def grPrintedResistanceLower : Prop :=
  ∀ (n : ℕ) (G : GrGraph n) (P : GrMatrix n) (wmax : ℝ),
    grGraphConnected G → grMaxConductance G wmax → grMoorePenrose (grLaplacian G) P →
    ∀ u v : Fin n, 2 / ((n : ℝ) * wmax) ≤ grResistance P u v

theorem grRefutePrintedResistanceLower : ¬ grPrintedResistanceLower := by
  intro H
  have h := H 2 grUnitEdge grUnitEdgePinv 1 grUnitEdgeConnected
    grUnitEdgeMaximum grUnitEdgePinvCorrect 0 0
  rw [grResistance_self] at h
  norm_num at h


abbrev GrEdge (n : ℕ) := Fin n × Fin n

noncomputable def grEdges {n : ℕ} (G : GrGraph n) : Finset (GrEdge n) :=
  open Classical in Finset.univ.filter (fun e => e.1 < e.2 ∧ 0 < G.weight e.1 e.2)

abbrev GrActualEdge {n : ℕ} (G : GrGraph n) := ↥(grEdges G)

noncomputable instance grActualEdgeFintype {n : ℕ} (G : GrGraph n) : Fintype (GrActualEdge G) :=
  Fintype.ofFinset (grEdges G) fun _ => Iff.rfl

def grIncidence {n : ℕ} (v : Fin n) (e : GrEdge n) : Prop := e.1 = v ∨ e.2 = v

noncomputable def grDegree {n : ℕ} (G : GrGraph n) (v : Fin n) : ℕ :=
  open Classical in (Finset.univ.filter (fun u => 0 < G.weight v u)).card

noncomputable def grDensity {n : ℕ} (G : GrGraph n) (Z : GrEdge n → ℝ) (e : GrEdge n) : ℝ :=
  G.weight e.1 e.2 * Z e / (∑ f ∈ grEdges G, G.weight f.1 f.2 * Z f)

noncomputable def grMixture {n : ℕ} (G : GrGraph n) (Z : GrEdge n → ℝ) (e : GrEdge n) : ℝ :=
  (grDensity G Z e + 1 / ((n : ℝ) * min (grDegree G e.1 : ℝ) (grDegree G e.2 : ℝ))) / 2

def grSamplingDistribution {n : ℕ} (G : GrGraph n) (p : GrEdge n → ℝ) : Prop :=
  (∀ e ∈ grEdges G, 0 < p e) ∧ ∑ e ∈ grEdges G, p e = 1

noncomputable def grSamplingProbability {n q : ℕ} (G : GrGraph n) (p : GrEdge n → ℝ)
    (A : (Fin q → GrActualEdge G) → Prop) : ℝ :=
  open Classical in ∑ draws, if A draws then (∏ i, p (draws i).val) else 0

noncomputable def grReweight {n q : ℕ} (G : GrGraph n) (p : GrEdge n → ℝ)
    (draws : Fin q → GrActualEdge G) (e : GrEdge n) : ℝ :=
  open Classical in ∑ i, if (draws i).val = e then G.weight e.1 e.2 / ((q : ℝ) * p e) else 0

noncomputable def grEdgeEnergy {n : ℕ} (G : GrGraph n) (w : GrEdge n → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ e ∈ grEdges G, w e * (x e.1 - x e.2)^2

noncomputable def grTrueWeight {n : ℕ} (G : GrGraph n) (e : GrEdge n) : ℝ := G.weight e.1 e.2

def grApproxResistance {n : ℕ} (G : GrGraph n) (P : GrMatrix n)
    (Z : GrEdge n → ℝ) (α : ℝ) : Prop :=
  (∀ e ∈ grEdges G, grResistance P e.1 e.2 / α ≤ Z e) ∧
    (∑ e ∈ grEdges G, grTrueWeight G e * Z e) ≤
      α * (∑ e ∈ grEdges G, grTrueWeight G e * grResistance P e.1 e.2)

def grRescaledDegreeBound {n : ℕ} (G : GrGraph n) (w : GrEdge n → ℝ) : Prop :=
  open Classical in ∀ v,
    (∑ e ∈ (grEdges G).filter (grIncidence v), w e / grTrueWeight G e) ≤ 2 * (grDegree G v : ℝ)

def grInverseSpectral {n : ℕ} (G : GrGraph n) (w : GrEdge n → ℝ) (ε : ℝ) : Prop :=
  ∀ x, (1-ε) * grEdgeEnergy G w x ≤ grEdgeEnergy G (grTrueWeight G) x ∧
    grEdgeEnergy G (grTrueWeight G) x ≤ (1+ε) * grEdgeEnergy G w x

def grDirectSpectral {n : ℕ} (G : GrGraph n) (w : GrEdge n → ℝ) (ε : ℝ) : Prop :=
  ∀ x, (1-ε) * grEdgeEnergy G (grTrueWeight G) x ≤ grEdgeEnergy G w x ∧
    grEdgeEnergy G w x ≤ (1+ε) * grEdgeEnergy G (grTrueWeight G) x

def grPrintedCorollarySix (C : ℝ) : Prop :=
  ∃ N : ℕ, ∀ (n : ℕ) (G : GrGraph n) (P : GrMatrix n) (Z : GrEdge n → ℝ)
    (ε α : ℝ) (q : ℕ),
    N ≤ n → grGraphConnected G → grMoorePenrose (grLaplacian G) P →
    0 < q → 1 / Real.sqrt (n : ℝ) < ε → ε ≤ 1 → 1 ≤ α →
    (q : ℝ) = 9 * C^2 * n * Real.log n / ε^2 →
    grApproxResistance G P Z α →
    (1/2 : ℝ) ≤ grSamplingProbability G (q := q) (grDensity G Z)
      (fun draws => grInverseSpectral G (grReweight G (grDensity G Z) draws) (ε * α))

def grPrintedDegreeLemma : Prop :=
  ∀ (n : ℕ) (G : GrGraph n) (q : ℕ) (p : GrEdge n → ℝ) (β : ℝ),
    grGraphConnected G → grSamplingDistribution G p →
    0 < β → β < 1 → 4 * (n : ℝ) * Real.log n / β < q →
    (∀ e ∈ grEdges G, β / ((n : ℝ) * min (grDegree G e.1 : ℝ) (grDegree G e.2 : ℝ)) ≤ p e) →
    1 - 1 / (n : ℝ) ≤ grSamplingProbability G (q := q) p
      (fun draws => grRescaledDegreeBound G (grReweight G p draws))

def grPrintedMixtureValid : Prop :=
  ∀ (n : ℕ) (G : GrGraph n) (P : GrMatrix n) (Z : GrEdge n → ℝ),
    grGraphConnected G → grMoorePenrose (grLaplacian G) P →
    grApproxResistance G P Z 2 →
    grSamplingDistribution G (grMixture G Z) ∧
      (∀ e ∈ grEdges G, (1/2 : ℝ) /
        ((n : ℝ) * min (grDegree G e.1 : ℝ) (grDegree G e.2 : ℝ)) ≤ grMixture G Z e) ∧
      ∃ W : GrEdge n → ℝ, grApproxResistance G P W 2 ∧
        ∀ e ∈ grEdges G, grMixture G Z e = grDensity G W e

theorem grUnitEdgeSet : grEdges grUnitEdge = {(0,1)} := by
  classical
  ext e
  rcases e with ⟨u,v⟩
  simp only [grEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  fin_cases u <;> fin_cases v <;> norm_num [grUnitEdge]

theorem grUnitDegree (v : Fin 2) : grDegree grUnitEdge v = 1 := by
  classical
  have hs : (Finset.univ.filter (fun u => 0 < grUnitEdge.weight v u)) =
      (Finset.univ.erase v) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases h : u = v
    · subst u
      simp [grUnitEdge]
    · simp [grUnitEdge, h, Ne.symm h]
  unfold grDegree
  rw [hs, Finset.card_erase_of_mem (Finset.mem_univ v)]
  simp

theorem grUnitResistance : grResistance grUnitEdgePinv 0 1 = 1 := by
  norm_num [grResistance, grUnitEdgePinv, grVertexDifference, grQuadratic, Fin.sum_univ_two]

theorem grRefutePrintedMixtureValid : ¬ grPrintedMixtureValid := by
  intro H
  let Z : GrEdge 2 → ℝ := fun _ => 1
  have hZ : grApproxResistance grUnitEdge grUnitEdgePinv Z 2 := by
    constructor
    · rw [grUnitEdgeSet]
      intro e he
      have heq := Finset.mem_singleton.mp he
      subst e
      norm_num [Z, grUnitResistance]
    · rw [grUnitEdgeSet]
      norm_num [Z, grUnitResistance, grTrueWeight, grUnitEdge]
  have h := (H 2 grUnitEdge grUnitEdgePinv Z grUnitEdgeConnected grUnitEdgePinvCorrect hZ).1.2
  rw [grUnitEdgeSet, Finset.sum_singleton] at h
  unfold grMixture grDensity at h
  rw [grUnitEdgeSet, Finset.sum_singleton] at h
  simp only [grUnitDegree] at h
  norm_num [grUnitEdge, Z] at h




noncomputable def grComplete (n : ℕ) : GrGraph n where
  weight u v := if u = v then 0 else (n : ℝ)⁻¹
  symmetric u v := by
    by_cases h : u = v
    · simp [h]
    · simp [h, Ne.symm h]
  zeroLoop u := by simp
  nonnegative u v := by
    split
    · exact le_rfl
    · positivity

theorem grCompleteConnected {n : ℕ} (hn : 0 < n) : grGraphConnected (grComplete n) := by
  refine ⟨hn, ?_⟩
  intro u v
  by_cases h : u = v
  · subst v; exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    have hR : 0 < (n : ℝ) := by exact_mod_cast hn
    simpa [grComplete, h] using inv_pos.mpr hR

noncomputable def grOnes (n : ℕ) : GrMatrix n := fun _ _ => 1

theorem grOnes_mul (n : ℕ) : grOnes n * grOnes n = (n : ℝ) • grOnes n := by
  ext i j
  simp [grOnes, Matrix.mul_apply]

theorem grCompleteLaplacian {n : ℕ} (hn : 0 < n) :
    grLaplacian (grComplete n) = 1 - (n : ℝ)⁻¹ • grOnes n := by
  classical
  have hR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  ext i j
  by_cases h : i = j
  · subst j
    have he : (∑ u : Fin n, if i = u then (0 : ℝ) else (n : ℝ)⁻¹) =
        (n : ℝ) * (n : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
      have H (u : Fin n) : (if i = u then (0 : ℝ) else (n : ℝ)⁻¹) =
          (n : ℝ)⁻¹ - if i = u then (n : ℝ)⁻¹ else 0 := by split <;> simp
      simp only [H, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp [grLaplacian, grComplete, grOnes, he, hR]
  · simp [grLaplacian, grComplete, grOnes, Matrix.one_apply, h]

theorem grCompleteIdempotent {n : ℕ} (hn : 0 < n) :
    grLaplacian (grComplete n) * grLaplacian (grComplete n) = grLaplacian (grComplete n) := by
  have hR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [grCompleteLaplacian hn]
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, grOnes_mul, one_mul, mul_one]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, grOnes, mul_one]
  field_simp
  <;> ring

theorem grCompletePinv {n : ℕ} (hn : 0 < n) :
    grMoorePenrose (grLaplacian (grComplete n)) (grLaplacian (grComplete n)) := by
  unfold grMoorePenrose
  simp only [grCompleteIdempotent hn]
  have hs : (grLaplacian (grComplete n)).transpose = grLaplacian (grComplete n) := by
    rw [grCompleteLaplacian hn]
    ext i j
    simp [grOnes, Matrix.transpose_apply, Matrix.one_apply, eq_comm]
  exact ⟨trivial, trivial, hs, hs⟩

theorem grResistanceCoordinates {n : ℕ} (P : GrMatrix n) (u v : Fin n) :
    grResistance P u v = P u u - P u v - P v u + P v v := by
  classical
  let x := grVertexDifference u v
  have he (f : Fin n → ℝ) : ∑ i, x i * f i = f u - f v := by
    simp only [x, grVertexDifference, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hi (i : Fin n) : (∑ j, x i * P i j * x j) = x i * (P i u - P i v) := by
    calc
      _ = x i * (∑ j, x j * P i j) := by
        rw [Finset.mul_sum]
        congr 1
        ext j
        ring
      _ = _ := by rw [he]
  unfold grResistance grQuadratic
  change (∑ i, ∑ j, x i * P i j * x j) = _
  simp_rw [hi, he]
  ring

theorem grCompleteResistance {n : ℕ} (hn : 0 < n) (u v : Fin n) (huv : u ≠ v) :
    grResistance (grLaplacian (grComplete n)) u v = 2 := by
  rw [grResistanceCoordinates, grCompleteLaplacian hn]
  simp [Matrix.one_apply, grOnes, huv, Ne.symm huv]
  ring

theorem grCompleteWeightOfEdge {n : ℕ} {e : GrEdge n} (he : e ∈ grEdges (grComplete n)) :
    grTrueWeight (grComplete n) e = (n : ℝ)⁻¹ := by
  have he' := (Finset.mem_filter.mp he).2.1
  simp [grTrueWeight, grComplete, he'.ne]

noncomputable def grCutEstimates {n : ℕ} (v : Fin n) (α : ℝ) (e : GrEdge n) : ℝ :=
  open Classical in if grIncidence v e then 2 / α else 2

theorem grCutApproximation {n : ℕ} (hn : 0 < n) (v : Fin n) (α : ℝ) (ha : 1 ≤ α) :
    grApproxResistance (grComplete n) (grLaplacian (grComplete n)) (grCutEstimates v α) α := by
  classical
  have ha0 : 0 < α := by linarith
  have hhalf : 2/α ≤ (2:ℝ) := by exact (div_le_iff₀ ha0).2 (by linarith)
  have hR (e : GrEdge n) (he : e ∈ grEdges (grComplete n)) :
      grResistance (grLaplacian (grComplete n)) e.1 e.2 = 2 :=
    grCompleteResistance hn e.1 e.2 (Finset.mem_filter.mp he).2.1.ne
  constructor
  · intro e he
    rw [hR e he]
    unfold grCutEstimates
    split
    · exact le_rfl
    · exact hhalf
  · let A := ∑ e ∈ grEdges (grComplete n), grTrueWeight (grComplete n) e *
        grResistance (grLaplacian (grComplete n)) e.1 e.2
    have hA : 0 ≤ A := Finset.sum_nonneg fun e he => by
      rw [hR e he]
      exact mul_nonneg ((grComplete n).nonnegative _ _) (by norm_num)
    calc
      _ ≤ A := Finset.sum_le_sum fun e he => by
        rw [hR e he]
        apply mul_le_mul_of_nonneg_left _ ((grComplete n).nonnegative _ _)
        unfold grCutEstimates
        split
        · exact hhalf
        · exact le_rfl
      _ ≤ α*A := le_mul_of_one_le_left hA ha



theorem grProductMass {A : Type} [Fintype A] (q : ℕ) (p : A → ℝ) :
    (∑ s : Fin q → A, ∏ i, p (s i)) = (∑ a, p a)^q := by
  classical
  have h := Finset.sum_prod_piFinset (ι := Fin q) Finset.univ (fun _ a => p a)
  simpa only [Fintype.piFinset_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

theorem grProductWithNoHit {A : Type} [Fintype A] (q : ℕ) (p : A → ℝ) (hit : A → Prop) :
    (open Classical in ∑ s : Fin q → A, if ∀ i, ¬ hit (s i) then (∏ i, p (s i)) else 0) =
      (open Classical in (∑ a, if hit a then 0 else p a)^q) := by
  classical
  rw [← grProductMass q (fun a => if hit a then 0 else p a)]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : ∀ i, ¬ hit (s i)
  · simp [hs]
  · rw [if_neg hs]
    push_neg at hs
    obtain ⟨i, hi⟩ := hs
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem grSuccessNeedsHit {A : Type} [Fintype A] (q : ℕ) (p : A → ℝ)
    (hit : A → Prop) (success : (Fin q → A) → Prop)
    (hnon : ∀ a, 0 ≤ p a) (hmass : ∑ a, p a = 1)
    (himp : ∀ s, success s → ∃ i, hit (s i)) :
    (open Classical in ∑ s, if success s then (∏ i, p (s i)) else 0) ≤
      (q : ℝ) * (open Classical in ∑ a, if hit a then p a else 0) := by
  classical
  let μ := ∑ a, if hit a then p a else 0
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun a _ => by split <;> simp [hnon a]
  have hpart : (∑ a, if hit a then 0 else p a) = 1-μ := by
    have h : (∑ a, if hit a then 0 else p a) + μ = 1 := by
      rw [← hmass]
      unfold μ
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : hit a <;> simp [ha]
    linarith
  have hμ1 : μ ≤ 1 := by
    have h : 0 ≤ (∑ a, if hit a then 0 else p a) :=
      Finset.sum_nonneg fun a _ => by split <;> simp [hnon a]
    linarith
  have hsum : (∑ s : Fin q → A, ∏ i, p (s i)) = 1 := by rw [grProductMass, hmass, one_pow]
  have hsplit :
      (∑ s : Fin q → A, ((if ∀ i, ¬ hit (s i) then (∏ i, p (s i)) else 0)
        + (if ∃ i, hit (s i) then (∏ i, p (s i)) else 0))) = 1 := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases he : ∃ i, hit (s i)
    · simp [he, not_forall_not.mpr he]
    · have hn : ∀ i, ¬ hit (s i) := not_exists.mp he
      simp [he, hn]
  have hhit : (∑ s : Fin q → A, if ∃ i, hit (s i) then (∏ i, p (s i)) else 0) = 1-(1-μ)^q := by
    rw [Finset.sum_add_distrib, grProductWithNoHit, hpart] at hsplit
    linarith
  calc
    _ ≤ (∑ s : Fin q → A, if ∃ i, hit (s i) then (∏ i, p (s i)) else 0) := by
      apply Finset.sum_le_sum
      intro s _
      by_cases h : success s
      · simp [h, himp s h]
      · by_cases h' : ∃ i, hit (s i)
        · simp [h, h', Finset.prod_nonneg (fun i _ => hnon (s i))]
        · simp [h, h']
    _ = 1-(1-μ)^q := hhit
    _ ≤ _ := by
      have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -μ by linarith) q
      simp only [← sub_eq_add_neg, mul_neg] at h
      dsimp [μ] at h ⊢
      linarith

theorem grDensityTotal {n : ℕ} (G : GrGraph n) (Z : GrEdge n → ℝ)
    (hden : 0 < ∑ e ∈ grEdges G, G.weight e.1 e.2*Z e) :
    ∑ e : GrActualEdge G, grDensity G Z e.val = 1 := by
  classical
  change (∑ e ∈ (grEdges G).attach, grDensity G Z e.val) = 1
  rw [Finset.sum_attach]
  unfold grDensity
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, div_self hden.ne']

theorem grSpectralNeedsCutEdge {n q : ℕ} (G : GrGraph n) (p : GrEdge n → ℝ) (ε : ℝ)
    (v : Fin n) (w : Fin n) (hv : v < w) (hpos : 0 < G.weight v w)
    (s : Fin q → GrActualEdge G)
    (hs : grInverseSpectral G (grReweight G p s) ε) :
    ∃ i, grIncidence v (s i).val := by
  classical
  by_contra hh
  push_neg at hh
  let x : Fin n → ℝ := fun j => if j = v then 1 else 0
  have hR (e : GrEdge n) (he : grIncidence v e) : grReweight G p s e = 0 := by
    unfold grReweight
    apply Finset.sum_eq_zero
    intro i _
    have hne : (s i).val ≠ e := fun heq => hh i (heq ▸ he)
    simp [hne]
  have hZ : grEdgeEnergy G (grReweight G p s) x = 0 := by
    unfold grEdgeEnergy
    apply Finset.sum_eq_zero
    rintro ⟨i,j⟩ _
    by_cases adj : grIncidence v (i,j)
    · rw [hR (i,j) adj, zero_mul]
    · have hi : i ≠ v := fun h => adj (Or.inl h)
      have hj : j ≠ v := fun h => adj (Or.inr h)
      simp [x, hi, hj]
  have hT : 0 < grEdgeEnergy G (grTrueWeight G) x := by
    have he : (v,w) ∈ grEdges G := by
      simp [grEdges, hv, hpos]
    unfold grEdgeEnergy
    apply Finset.sum_pos' (fun e _ => mul_nonneg (G.nonnegative _ _) (sq_nonneg _))
    refine ⟨(v,w), he, ?_⟩
    simpa [x, hv.ne', grTrueWeight] using hpos
  have hu := (hs x).2
  rw [hZ, mul_zero] at hu
  linarith

theorem grCompleteCutFailure {n q : ℕ} (hn : 3 ≤ n) (hq : 0 < q) (ε : ℝ) :
    ∃ Z : GrEdge n → ℝ, ∃ α : ℝ, 1 ≤ α ∧
      grApproxResistance (grComplete n) (grLaplacian (grComplete n)) Z α ∧
      grSamplingProbability (grComplete n) (q:=q) (grDensity (grComplete n) Z)
        (fun draws => grInverseSpectral (grComplete n)
          (grReweight (grComplete n) (grDensity (grComplete n) Z) draws) (ε*α)) < 1/2 := by
  classical
  let G := grComplete n
  let v : Fin n := ⟨0, by omega⟩
  let w : Fin n := ⟨1, by omega⟩
  let t : Fin n := ⟨2, by omega⟩
  let e₀ : GrEdge n := (w,t)
  have hvw : v < w := by change (0:ℕ) < 1; decide
  have hwt : w < t := by change (1:ℕ) < 2; decide
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hwe : 0 < G.weight v w := by
    simpa [G, grComplete, hvw.ne] using inv_pos.mpr hnR
  have hwo : 0 < G.weight w t := by
    simpa [G, grComplete, hwt.ne] using inv_pos.mpr hnR
  have he₀ : e₀ ∈ grEdges G := by simp [grEdges, e₀, hwt, hwo]
  have hnI : ¬ grIncidence v e₀ := by
    intro h
    rcases h with h | h
    · exact hvw.ne' h
    · exact (lt_trans hvw hwt).ne' h
  let α : ℝ := 4 * (q : ℝ) * (grEdges G).card
  have hcard : 1 ≤ (grEdges G).card := Finset.card_pos.mpr ⟨e₀, he₀⟩
  have hcardR : (1:ℝ) ≤ (grEdges G).card := by exact_mod_cast hcard
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have ha : 1 ≤ α := by
    unfold α
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hcardR)]
  have ha0 : 0 < α := by linarith
  let Z := grCutEstimates v α
  have hz (f : GrEdge n) : 0 ≤ Z f := by
    unfold Z grCutEstimates
    split <;> positivity
  let den := ∑ e ∈ grEdges G, G.weight e.1 e.2 * Z e
  have hdenLow : (n : ℝ)⁻¹ * 2 ≤ den := by
    have eq₀ : (n : ℝ)⁻¹*2 = G.weight e₀.1 e₀.2 * Z e₀ := by
      rw [show G.weight e₀.1 e₀.2 = (n : ℝ)⁻¹ from grCompleteWeightOfEdge he₀]
      simp [Z, grCutEstimates, hnI]
    rw [eq₀]
    exact Finset.single_le_sum (fun e _ => mul_nonneg (G.nonnegative _ _) (hz e)) he₀
  have hd : 0 < den := lt_of_lt_of_le (by positivity) hdenLow
  let p := grDensity G Z
  have hp (e : GrEdge n) : 0 ≤ p e := div_nonneg (mul_nonneg (G.nonnegative _ _) (hz e)) hd.le
  have hpSmall (e : GrActualEdge G) (hi : grIncidence v e.val) : p e.val ≤ 1/α := by
    have hW := grCompleteWeightOfEdge e.property
    unfold p grDensity
    rw [show G.weight e.val.1 e.val.2 = (n : ℝ)⁻¹ from hW]
    change ((n : ℝ)⁻¹ * Z e.val) / den ≤ _
    rw [show Z e.val = 2/α by simp [Z, grCutEstimates, hi]]
    calc
      _ = ((n : ℝ)⁻¹ * 2 / den) / α := by ring
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_one hd).2 hdenLow) ha0.le
  refine ⟨Z,α,ha,grCutApproximation hn0 v α ha,?_⟩
  have hmain := grSuccessNeedsHit q (fun e : GrActualEdge G => p e.val)
    (fun e => grIncidence v e.val) (fun s => grInverseSpectral G (grReweight G p s) (ε*α))
    (fun e => hp e.val) (grDensityTotal G Z hd)
    (fun s h => grSpectralNeedsCutEdge G p (ε*α) v w hvw hwe s h)
  have hlow : (∑ e : GrActualEdge G, if grIncidence v e.val then p e.val else 0) ≤
      ((grEdges G).card : ℝ)/α := by
    calc
      _ ≤ ∑ _e : GrActualEdge G, 1/α := Finset.sum_le_sum fun e _ => by
        by_cases h : grIncidence v e.val
        · simpa [h] using hpSmall e h
        · simp [h, ha0.le]
      _ = _ := by simp [GrActualEdge, nsmul_eq_mul, div_eq_mul_inv]
  have hscale : (q : ℝ) * ((grEdges G).card : ℝ) / α = 1/4 := by
    unfold α
    have hc0 : 0 < ((grEdges G).card : ℝ) := by linarith
    field_simp
    <;> ring
  have hbound : grSamplingProbability G (q:=q) p
      (fun s => grInverseSpectral G (grReweight G p s) (ε*α)) ≤ 1/4 := by
    refine hmain.trans ?_
    calc
      _ ≤ (q : ℝ) * (((grEdges G).card : ℝ)/α) := mul_le_mul_of_nonneg_left hlow hqR.le
      _ = _ := by rw [← mul_div_assoc, hscale]
  linarith




theorem grChooseSamplingSize (C : ℝ) (hC : 0 < C) (N : ℕ) :
    ∃ n q : ℕ, ∃ ε : ℝ, N ≤ n ∧ 3 ≤ n ∧ 0 < q ∧
      1/Real.sqrt (n : ℝ) < ε ∧ ε ≤ 1 ∧ (q : ℝ) = 9*C^2*n*Real.log n/ε^2 := by
  let B := 9*C^2 * Real.log 3
  have hB : 0 < B := by
    have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
    unfold B
    positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (1/B)
  let n : ℕ := N+k+3
  have hn3 : 3 ≤ n := by dsimp [n]; omega
  have hkn : k ≤ n := by dsimp [n]; omega
  have hnN : N ≤ n := by dsimp [n]; omega
  have hnR : (3:ℝ) ≤ n := by exact_mod_cast hn3
  have hn0 : 0 < (n : ℝ) := by linarith
  have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
  let A := 9*C^2*n*Real.log n
  have hA : 1 < A := by
    have ha1 : 1 < (k:ℝ)*B := (div_lt_iff₀ hB).mp hk
    have ha2 : (k:ℝ)*B ≤ (n:ℝ)*B := mul_le_mul_of_nonneg_right hknR hB.le
    have hl := Real.log_le_log (show (0:ℝ) < 3 by norm_num) hnR
    have ha3 : (n:ℝ)*B ≤ A := by
      unfold A B
      have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ 9*C^2*(n:ℝ) by positivity)
      linarith only [hm]
    exact (ha1.trans_le ha2).trans_le ha3
  let q : ℕ := ⌈A⌉₊
  have hq1 : A ≤ (q:ℝ) := Nat.le_ceil A
  have hq2 : (q:ℝ) < A+1 := Nat.ceil_lt_add_one (by linarith)
  have hqR : (0:ℝ) < q := by linarith
  have hq0 : 0 < q := by exact_mod_cast hqR
  let ε := Real.sqrt (A/q)
  have hεsq : ε^2 = A/q := Real.sq_sqrt (div_nonneg (by linarith) hqR.le)
  have hεlo : 1 / Real.sqrt (n:ℝ) < ε := by
    have hratio : (1:ℝ)/(n:ℝ) < A/q := by
      have hsmall : (1:ℝ)/(n:ℝ) < 1/2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
      have hlarge : (1/2:ℝ) ≤ A/q := (le_div_iff₀ hqR).2 (by linarith)
      exact hsmall.trans_le hlarge
    have hs := Real.sqrt_lt_sqrt (by positivity : 0 ≤ (1:ℝ)/n) hratio
    simpa [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), ε] using hs
  have hεhi : ε ≤ 1 := by
    have hs := Real.sqrt_le_sqrt ((div_le_one hqR).2 hq1)
    simpa [ε] using hs
  refine ⟨n,q,ε,hnN,hn3,hq0,hεlo,hεhi,?_⟩
  rw [hεsq]
  change (q:ℝ) = A / (A/(q:ℝ))
  field_simp [hqR.ne', show A ≠ 0 by linarith]

theorem grRefutePrintedCorollarySix (C : ℝ) (hC : 0 < C) : ¬ grPrintedCorollarySix C := by
  rintro ⟨N, hypothesis⟩
  obtain ⟨n, q, ε, hN, hn, hq, hlo, hhi, eq⟩ := grChooseSamplingSize C hC N
  obtain ⟨Z, α, ha, hz, bad⟩ := grCompleteCutFailure hn hq ε
  have hn0 : 0 < n := by omega
  have good := hypothesis n (grComplete n) (grLaplacian (grComplete n)) Z ε α q hN
    (grCompleteConnected hn0) (grCompletePinv hn0) hq hlo hhi ha eq hz
  linarith



noncomputable def grOccMask {A : Type} {q : ℕ} (B : A → Prop) (s : Fin q → A) : Finset (Fin q) :=
  open Classical in Finset.univ.filter (fun i => B (s i))

noncomputable def grOccCount {A : Type} {q : ℕ} (B : A → Prop) (s : Fin q → A) : ℕ :=
  (grOccMask B s).card

theorem grOccProduct {A : Type} [Fintype A] (q : ℕ) (p : Fin q → A → ℝ) :
    (∑ s : Fin q → A, ∏ i, p i (s i)) = ∏ i, ∑ a, p i a := by
  classical
  simpa only [Fintype.piFinset_univ] using
    (Finset.sum_prod_piFinset (ι := Fin q) (κ := A) Finset.univ p)

theorem grOccPatternMass {A : Type} [Fintype A] {q : ℕ}
    (p : A → ℝ) (B : A → Prop) (b : ℝ)
    (total : ∑ a, p a = 1)
    (target : (open Classical in ∑ a, if B a then p a else 0) = b)
    (S : Finset (Fin q)) :
    (open Classical in ∑ s : Fin q → A, if grOccMask B s = S then (∏ i, p (s i)) else 0) =
      b^S.card * (1-b)^(q-S.card) := by
  classical
  let g (i : Fin q) (a : A) := if (B a ↔ i ∈ S) then p a else 0
  have hprod (s : Fin q → A) :
      (if grOccMask B s = S then (∏ i, p (s i)) else 0) = ∏ i, g i (s i) := by
    by_cases h : grOccMask B s = S
    · rw [if_pos h]
      apply Finset.prod_congr rfl
      intro i _
      have hh : B (s i) ↔ i ∈ S := by simp [← h, grOccMask]
      simp [g, hh]
    · rw [if_neg h]
      have hex : ∃ i, ¬ (B (s i) ↔ i ∈ S) := by
        by_contra hh
        apply h
        ext i
        simpa [grOccMask] using (not_not.mp (not_exists.mp hh i))
      obtain ⟨i, hi⟩ := hex
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hi])
  have hOther : (∑ a, if ¬ B a then p a else 0) = 1-b := by
    have hh : (∑ a, if ¬ B a then p a else 0) + b = 1 := by
      rw [← target, ← total, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : B a <;> simp [ha]
    linarith
  have hsingle (i : Fin q) : (∑ a, g i a) = if i ∈ S then b else 1-b := by
    by_cases hi : i ∈ S
    · simpa [g,hi] using target
    · simpa [g,hi] using hOther
  simp_rw [hprod]
  rw [grOccProduct]
  simp_rw [hsingle]
  rw [Finset.prod_ite]
  have hF : (Finset.univ.filter (fun i => i ∈ S)) = S := by ext; simp
  have hC : (Finset.univ.filter (fun i => i ∉ S)) = Sᶜ := by ext; simp
  rw [hF,hC]
  simp [Finset.card_compl]

theorem grOccBinomial {A : Type} [Fintype A] {q : ℕ}
    (p : A → ℝ) (B : A → Prop) (b : ℝ)
    (total : ∑ a, p a = 1)
    (target : (open Classical in ∑ a, if B a then p a else 0) = b)
    (k : ℕ) :
    (open Classical in ∑ s : Fin q → A, if grOccCount B s = k then (∏ i, p (s i)) else 0) =
      (Nat.choose q k : ℝ) * b^k * (1-b)^(q-k) := by
  classical
  let T := (Finset.univ : Finset (Fin q)).powersetCard k
  have ht s : (if grOccCount B s = k then (∏ i, p (s i)) else 0) =
      ∑ S ∈ T, if grOccMask B s = S then (∏ i, p (s i)) else 0 := by
    by_cases hs : grOccCount B s = k
    · rw [if_pos hs]
      symm
      rw [Finset.sum_eq_single (grOccMask B s)]
      · simp
      · intro S _ hS
        simp [Ne.symm hS]
      · intro hT
        exfalso
        apply hT
        simp [T, grOccCount] at hs ⊢
        exact hs
    · rw [if_neg hs]
      symm
      apply Finset.sum_eq_zero
      intro S hS
      have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hne : grOccMask B s ≠ S := fun hEq => hs (by simpa [grOccCount, hEq] using hSk)
      simp [hne]
  simp_rw [ht]
  rw [Finset.sum_comm]
  have h T' (hT' : T' ∈ T) :
      (∑ s : Fin q → A, if grOccMask B s = T' then (∏ i, p (s i)) else 0) =
        b^k * (1-b)^(q-k) := by
    rw [grOccPatternMass p B b total target]
    rw [(Finset.mem_powersetCard.mp hT').2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  simp only [T, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  ring

theorem grOccTailMGF {A : Type} [Fintype A] {q : ℕ}
    (p : A → ℝ) (B : A → Prop) (b : ℝ)
    (nonnegative : ∀ a, 0 ≤ p a) (total : ∑ a, p a = 1)
    (target : (open Classical in ∑ a, if B a then p a else 0) = b)
    (k : ℕ) :
    (open Classical in ∑ s : Fin q → A, if k ≤ grOccCount B s then (∏ i, p (s i)) else 0) ≤
      (1+b)^q / (2:ℝ)^k := by
  classical
  let h (i : Fin q) (a : A) := (if B a then 2 else 1) * p a
  have hmass : (∑ s : Fin q → A, ∏ i, h i (s i)) = (1+b)^q := by
    rw [grOccProduct]
    have hsingle (i : Fin q) : (∑ a, h i a) = 1+b := by
      rw [← total, ← target, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : B a <;> simp [h, ha] <;> ring
    simp_rw [hsingle]
    simp
  have hprod (s : Fin q → A) : (∏ i, h i (s i)) =
      (2:ℝ)^(grOccCount B s) * (∏ i, p (s i)) := by
    unfold h grOccCount grOccMask
    rw [Finset.prod_mul_distrib, Finset.prod_ite]
    simp
  apply (le_div_iff₀ (pow_pos (by norm_num : (0:ℝ) < 2) _)).2
  rw [Finset.sum_mul, ← hmass]
  apply Finset.sum_le_sum
  intro s _
  rw [hprod]
  have hnon : 0 ≤ ∏ i, p (s i) := Finset.prod_nonneg fun i _ => nonnegative (s i)
  by_cases hs : k ≤ grOccCount B s
  · rw [if_pos hs, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) hnon
  · simp [hs, mul_nonneg (by positivity : (0:ℝ) ≤ 2^grOccCount B s) hnon]



noncomputable def grEventMass {Ω : Type} [Fintype Ω] (mass : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  open Classical in ∑ ω, if E ω then mass ω else 0

theorem grEventMass_monotone {Ω : Type} [Fintype Ω] (mass : Ω → ℝ)
    (hm : ∀ ω, 0 ≤ mass ω) {E F : Ω → Prop} (sub : ∀ ω, E ω → F ω) :
    grEventMass mass E ≤ grEventMass mass F := by
  classical
  unfold grEventMass
  apply Finset.sum_le_sum
  intro ω _
  by_cases hF : F ω
  · by_cases hE : E ω <;> simp [hF,hE,hm]
  · have hn : ¬ E ω := fun he => hF (sub ω he)
    simp [hn,hF]

theorem grEventMass_BonferroniOrdered {Ω I : Type} [Fintype Ω] [Fintype I]
    (mass : Ω → ℝ) (hm : ∀ ω, 0 ≤ mass ω) (E : I → Ω → Prop) :
    (∑ i, grEventMass mass (E i)) -
      (∑ i, ∑ j, grEventMass mass (fun ω => i ≠ j ∧ E i ω ∧ E j ω)) ≤
      grEventMass mass (fun ω => ∃ i, E i ω) := by
  classical
  let f (i : I) (ω : Ω) : ℝ := if E i ω then 1 else 0
  let g (i j : I) (ω : Ω) : ℝ := if i ≠ j ∧ E i ω ∧ E j ω then 1 else 0
  have hpair (i : I) (ω : Ω) :
      (∑ j, g i j ω) = f i ω * (∑ j, f j ω) - f i ω := by
    rw [Finset.mul_sum]
    have hg : (∑ j, g i j ω) = ∑ j ∈ Finset.univ.erase i, g i j ω := by
      have hg0 : g i i ω=0 := by simp [g]
      simpa only [hg0,add_zero] using
        (Finset.sum_erase_add (Finset.univ : Finset I) (fun j => g i j ω) (Finset.mem_univ i)).symm
    have hϕ : (∑ j, f i ω*f j ω) =
        (∑ j ∈ Finset.univ.erase i, f i ω*f j ω) + f i ω := by
      have hh : f i ω * f i ω = f i ω := by unfold f; split <;> norm_num
      simpa only [hh] using
        (Finset.sum_erase_add (Finset.univ : Finset I) (fun j => f i ω*f j ω) (Finset.mem_univ i)).symm
    rw [hg,hϕ,add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro j hj
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    by_cases hi : E i ω <;> by_cases hj' : E j ω <;> simp [f,g,hij,hi,hj']

  have hpoint (ω : Ω) :
      (∑ i, f i ω) - (∑ i, ∑ j, g i j ω) ≤ if ∃ i, E i ω then 1 else 0 := by
    by_cases hex : ∃ i, E i ω
    · have hh : 0 ≤ ((∑ i, f i ω) - 1)^2 := sq_nonneg _
      simp_rw [hpair, Finset.sum_sub_distrib, ← Finset.sum_mul, if_pos hex]
      nlinarith only [hh]
    · have hh := not_exists.mp hex
      simp [f,g,hh,hex]
  have hmul (ω : Ω) := mul_le_mul_of_nonneg_right (hpoint ω) (hm ω)
  have he1 (i : I) : grEventMass mass (E i) = ∑ ω, f i ω * mass ω := by
    unfold grEventMass
    apply Finset.sum_congr rfl
    intro ω _
    by_cases he : E i ω <;> simp [f,he]
  have he2 (i j : I) : grEventMass mass (fun ω => i ≠ j ∧ E i ω ∧ E j ω) =
      ∑ ω, g i j ω * mass ω := by
    unfold grEventMass
    apply Finset.sum_congr rfl
    intro ω _
    by_cases he : i ≠ j ∧ E i ω ∧ E j ω <;> simp [g,he]
  have he3 : grEventMass mass (fun ω => ∃ i, E i ω) =
      ∑ ω, (if ∃ i, E i ω then 1 else 0) * mass ω := by
    unfold grEventMass
    apply Finset.sum_congr rfl
    intro ω _
    by_cases he : ∃ i, E i ω <;> simp [he]
  simp_rw [he1,he2,he3]
  rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset Ω))]
  conv_lhs =>
    rhs
    enter [2,i]
    rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset Ω))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset Ω))]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro ω _
  simpa only [sub_mul, Finset.sum_mul] using hmul ω



theorem grDegreeStarNumericalSampling :
    (4:ℝ) * 1024 * Real.log 1024 / (999/1000) < 28420 := by
  have h2 := Real.log_two_lt_d9
  rw [show (1024:ℝ) = 2^10 by norm_num, Real.log_pow]
  norm_num at h2 ⊢
  linarith

theorem grChooseNumericalStep (n k c cnext : ℕ) (prev : Nat.choose n k = c)
    (mul_eq : c * (n-k) = cnext*(k+1)) : Nat.choose n (k+1) = cnext := by
  have hm := Nat.choose_succ_right_eq n k
  rw [prev] at hm
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) (hm.trans mul_eq)

theorem grGroupedPower (x : ℝ) (m a b r : ℕ) (h : m = a*b+r) :
    x^m = (x^a)^b * x^r := by rw [h,pow_add,pow_mul]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem grStarMassNumerators :
    Nat.choose 28420 56 = 3369231485736438512719470290269880443262412838443008499945239010184457365440197497686117756017042711576152559978235118389987541774590354488510672425116097799181746735908384800 ∧
    Nat.choose 28420 57 = 1676576874761900736399562373916050682327983820168377071797311566401262258128873014462614807573112271423613880898643173649361519910429487977405556362561280666245457270479042569600 ∧
    Nat.choose 28420 58 = 819874998256410182525875648472085267290838018817856532541157723411017265988090091537985237710279023351516560412555454038221392917577785646606099915712510405805515595906846282785600 := by
  have c0 : Nat.choose 28420 0 = 1 := Nat.choose_zero_right _
  have c1 := grChooseNumericalStep 28420 0 1 28420 c0 (by decide)
  have c2 := grChooseNumericalStep 28420 1 28420 403833990 c1 (by decide)
  have c3 := grChooseNumericalStep 28420 2 403833990 3825384775940 c2 (by decide)
  have c4 := grChooseNumericalStep 28420 3 3825384775940 27176489794471745 c3 (by decide)
  have c5 := grChooseNumericalStep 28420 4 27176489794471745 154449426799941821184 c4 (by decide)
  have c6 := grChooseNumericalStep 28420 5 154449426799941821184 731446743753391141490560 c5 (by decide)
  have c7 := grChooseNumericalStep 28420 6 731446743753391141490560 2969046825286979413473253120 c6 (by decide)
  have c8 := grChooseNumericalStep 28420 7 2969046825286979413473253120 10544940930859868259376942612320 c7 (by decide)
  have c9 := grChooseNumericalStep 28420 8 10544940930859868259376942612320 33289206858621175220601965944581760 c8 (by decide)
  have c10 := grChooseNumericalStep 28420 9 33289206858621175220601965944581760 94577965606028620919252245445151238336 c9 (by decide)
  have c11 := grChooseNumericalStep 28420 10 94577965606028620919252245445151238336 244269091169752101846905117554249698284160 c10 (by decide)
  have c12 := grChooseNumericalStep 28420 11 244269091169752101846905117554249698284160 578286717586790621780727290383223306546225120 c11 (by decide)
  have c13 := grChooseNumericalStep 28420 12 578286717586790621780727290383223306546225120 1263689928708119075657453912708200591720397169920 c12 (by decide)
  have c14 := grChooseNumericalStep 28420 13 1263689928708119075657453912708200591720397169920 2564117128915109898728663807021561014928665886136960 c13 (by decide)
  have c15 := grChooseNumericalStep 28420 14 2564117128915109898728663807021561014928665886136960 4855754077597507452219094940150297479337578877440432384 c14 (by decide)
  have c16 := grChooseNumericalStep 28420 15 4855754077597507452219094940150297479337578877440432384 8620480910884824948767711985935574993786495500855967616720 c15 (by decide)
  have c17 := grChooseNumericalStep 28420 16 8620480910884824948767711985935574993786495500855967616720 14403302340751327520282240661677298360206565776841935540312640 c16 (by decide)
  have c18 := grChooseNumericalStep 28420 17 14403302340751327520282240661677298360206565776841935540312640 22727610910242219753254248972978905851385949319980083063972217440 c17 (by decide)
  have c19 := grChooseNumericalStep 28420 18 22727610910242219753254248972978905851385949319980083063972217440 33974189740668396075364588385818257052161249083477595746470469459520 c18 (by decide)
  have c20 := grChooseNumericalStep 28420 19 33974189740668396075364588385818257052161249083477595746470469459520 48245048141236155846821483737281215926921581760992359839775390155991376 c19 (by decide)
  have c21 := grChooseNumericalStep 28420 20 48245048141236155846821483737281215926921581760992359839775390155991376 65245684152909848859510958958989834872598710572008715211886718115721670400 c20 (by decide)
  have c22 := grChooseNumericalStep 28420 21 65245684152909848859510958958989834872598710572008715211886718115721670400 84223281102658490807329623794379650933951399160657977422835041262199078076800 c21 (by decide)
  have c23 := grChooseNumericalStep 28420 22 84223281102658490807329623794379650933951399160657977422835041262199078076800 103990118989273731388980289413599709879232688407146314906681282685388235618476800 c22 (by decide)
  have c24 := grChooseNumericalStep 28420 23 103990118989273731388980289413599709879232688407146314906681282685388235618476800 123041975372433589593869719936582956726690443862405579350209516017373738619078570400 c23 (by decide)
  have c25 := grChooseNumericalStep 28420 24 123041975372433589593869719936582956726690443862405579350209516017373738619078570400 139755997307024968404300982692768385568444073756674753249141976673173787273094203403136 c24 (by decide)
  have c26 := grChooseNumericalStep 28420 25 139755997307024968404300982692768385568444073756674753249141976673173787273094203403136 152629674751268229916927938598506088777537287473876139173437939524414218831519611755078720 c25 (by decide)
  have c27 := grChooseNumericalStep 28420 26 152629674751268229916927938598506088777537287473876139173437939524414218831519611755078720 160509888329167041491157477354295625361088657056786633173725809439119160351932142821248339840 c26 (by decide)
  have c28 := grChooseNumericalStep 28420 27 160509888329167041491157477354295625361088657056786633173725809439119160351932142821248339840 162762759261787136037801223375732703245621079993333674132199889550175368566871761825846575467040 c27 (by decide)
  have c29 := grChooseNumericalStep 28420 28 162762759261787136037801223375732703245621079993333674132199889550175368566871761825846575467040 159350353826229667806388011520131134846540472523128609515911009107192381529331829715842619677937920 c28 (by decide)
  have c30 := grChooseNumericalStep 28420 29 159350353826229667806388011520131134846540472523128609515911009107192381529331829715842619677937920 150803863182682883289705401168934768314271018513471478425540981985409963466641999248749593842544516224 c29 (by decide)
  have c31 := grChooseNumericalStep 28420 30 150803863182682883289705401168934768314271018513471478425540981985409963466641999248749593842544516224 138107150830850550212733430296324453949746910180563073306487370276315769768321495441032289328704477922560 c30 (by decide)
  have c32 := grChooseNumericalStep 28420 31 138107150830850550212733430296324453949746910180563073306487370276315769768321495441032289328704477922560 122522622029281758437165292271323591349355157284875159003058436086697762123527466689858301929768481991986120 c31 (by decide)
  have c33 := grChooseNumericalStep 28420 32 122522622029281758437165292271323591349355157284875159003058436086697762123527466689858301929768481991986120 105399157399007592682249948999949518521984672878879879205418875261490183974627203769445378035826292932984908320 c32 (by decide)
  have c34 := grChooseNumericalStep 28420 33 105399157399007592682249948999949518521984672878879879205418875261490183974627203769445378035826292932984908320 87998996502518486278559685360634323008340556147434209735418400354350642720227718629507233714794146396724782131760 c33 (by decide)
  have c35 := grChooseNumericalStep 28420 34 87998996502518486278559685360634323008340556147434209735418400354350642720227718629507233714794146396724782131760 71369700420585421471519863675627596940421572194316213644273906070245638407325257743348352463661332560497990445489696 c34 (by decide)
  have c36 := grChooseNumericalStep 28420 35 71369700420585421471519863675627596940421572194316213644273906070245638407325257743348352463661332560497990445489696 56273026289953255235252536956463592754274064631546270119242078438997845727553540029026194018917414575825984966534028360 c35 (by decide)
  have c37 := grChooseNumericalStep 28420 36 56273026289953255235252536956463592754274064631546270119242078438997845727553540029026194018917414575825984966534028360 43169015627406302610740756999250340992900406770319171109853166335473374408942694059023770027917618792439047494327077323520 c36 (by decide)
  have c38 := grChooseNumericalStep 28420 37 43169015627406302610740756999250340992900406770319171109853166335473374408942694059023770027917618792439047494327077323520 32243846593491397026333023839729537589512953825314974568709537371045810153921591723086096439536467741731512763986458833512320 c37 (by decide)
  have c39 := grChooseNumericalStep 28420 38 32243846593491397026333023839729537589512953825314974568709537371045810153921591723086096439536467741731512763986458833512320 23465252667089046933368817503056506047834786037694605338695233068333902148425708109862297157613436601174969109422145502890940160 c38 (by decide)
  have c40 := grChooseNumericalStep 28420 39 23465252667089046933368817503056506047834786037694605338695233068333902148425708109862297157613436601174969109422145502890940160 16649183398616356025398510238856167453589976563395264852937735242809611921861750546650046390755673604448669957362747787938694317024 c39 (by decide)
  have c41 := grChooseNumericalStep 28420 40 16649183398616356025398510238856167453589976563395264852937735242809611921861750546650046390755673604448669957362747787938694317024 11524483532993467902458773672652147130070330118759941866496900638803336252254548305217763818771854070591542765608653224919515724808320 c40 (by decide)
  have c42 := grChooseNumericalStep 28420 41 11524483532993467902458773672652147130070330118759941866496900638803336252254548305217763818771854070591542765608653224919515724808320 7786983766257657752473274715623697223911092820006866434031322457823806654826948246518450462212534444507556955838284996904546113198459840 c41 (by decide)
  have c43 := grChooseNumericalStep 28420 42 7786983766257657752473274715623697223911092820006866434031322457823806654826948246518450462212534444507556955838284996904546113198459840 5139047100438600272085734648371378600468581210375694317789322528095906633736724124179083423643425638749661657971601200980400223263857984640 c42 (by decide)
  have c44 := grChooseNumericalStep 28420 43 5139047100438600272085734648371378600468581210375694317789322528095906633736724124179083423643425638749661657971601200980400223263857984640 3314334990207867270931293002655332057852202931973433583088809213176762330580614101632496598016579303427253383369548347277745843989965864321120 c43 (by decide)
  have c45 := grChooseNumericalStep 28420 44 3314334990207867270931293002655332057852202931973433583088809213176762330580614101632496598016579303427253383369548347277745843989965864321120 2089945992936409815109919338741060054969202453281736696749512227402306842056789016620527188118187873645594266810984531163407023756872697021691136 c44 (by decide)
  have c46 := grChooseNumericalStep 28420 45 2089945992936409815109919338741060054969202453281736696749512227402306842056789016620527188118187873645594266810984531163407023756872697021691136 1289178642381970184863999157321251718690241730692810408049291509837836013986117137969727368757686541623776898277427958081775528241331799521532304000 c45 (by decide)
  have c47 := grChooseNumericalStep 28420 46 1289178642381970184863999157321251718690241730692810408049291509837836013986117137969727368757686541623776898277427958081775528241331799521532304000 778279889339277064368747065741131835449296146099527713148736112768909767251959312186234986407033998553894589611143423034304230602543584672850161568000 c46 (by decide)
  have c48 := grChooseNumericalStep 28420 47 778279889339277064368747065741131835449296146099527713148736112768909767251959312186234986407033998553894589611143423034304230602543584672850161568000 460044485421318919736134593672356949316726657360039579274356035991505767213330032597084276444307825853534399813270257119839873643457690165057867378518000 c47 (by decide)
  have c49 := grChooseNumericalStep 28420 48 460044485421318919736134593672356949316726657360039579274356035991505767213330032597084276444307825853534399813270257119839873643457690165057867378518000 266375145721911436545992054932083905428860586175898835574939376594918400558706116017234185536283706839111795744940892551104018265554726231898404352312504000 c48 (by decide)
  have c50 := grChooseNumericalStep 28420 49 266375145721911436545992054932083905428860586175898835574939376594918400558706116017234185536283706839111795744940892551104018265554726231898404352312504000 151146585185526987324926811809563049618444073807928517281932101067488598845021024350499021556998100934648815141594361251347442044241062758503792597589161019680 c49 (by decide)
  have c51 := grChooseNumericalStep 28420 50 151146585185526987324926811809563049618444073807928517281932101067488598845021024350499021556998100934648815141594361251347442044241062758503792597589161019680 84078992582615698635454385314456935640691340665312392848792425633032383318298950212228573364157571049333076187588863307857390799904293146250050901835382316241600 c50 (by decide)
  have c52 := grChooseNumericalStep 28420 51 84078992582615698635454385314456935640691340665312392848792425633032383318298950212228573364157571049333076187588863307857390799904293146250050901835382316241600 45869941164927399126715489557419784753668704679504755244757544668913378506861979203282930726303579482664039199340547368857813838509324851268609500657076171720345200 c51 (by decide)
  have c53 := grChooseNumericalStep 28420 52 45869941164927399126715489557419784753668704679504755244757544668913378506861979203282930726303579482664039199340547368857813838509324851268609500657076171720345200 24551669640880386008050283165375178375322147440531903712892113720145938141182275962994909034788300806871952151073446184146386093789292969448828571974338430931372691200 c52 (by decide)
  have c54 := grChooseNumericalStep 28420 53 24551669640880386008050283165375178375322147440531903712892113720145938141182275962994909034788300806871952151073446184146386093789292969448828571974338430931372691200 12897355790793590923895599676892549721717839934177194678215010924062589393535511523005121936848883870158086419805563850105195080046682845636202224096223301300560169097600 c53 (by decide)
  have c55 := grChooseNumericalStep 28420 54 12897355790793590923895599676892549721717839934177194678215010924062589393535511523005121936848883870158086419805563850105195080046682845636202224096223301300560169097600 6651752624757290911767683280631528461931786319506732804404490906762898377036878542937514342921007997470986897894629530401526611647349192714845677976608548448939813756773120 c54 (by decide)
  have c56 := grChooseNumericalStep 28420 55 6651752624757290911767683280631528461931786319506732804404490906762898377036878542937514342921007997470986897894629530401526611647349192714845677976608548448939813756773120 3369231485736438512719470290269880443262412838443008499945239010184457365440197497686117756017042711576152559978235118389987541774590354488510672425116097799181746735908384800 c55 (by decide)
  have c57 := grChooseNumericalStep 28420 56 3369231485736438512719470290269880443262412838443008499945239010184457365440197497686117756017042711576152559978235118389987541774590354488510672425116097799181746735908384800 1676576874761900736399562373916050682327983820168377071797311566401262258128873014462614807573112271423613880898643173649361519910429487977405556362561280666245457270479042569600 c56 (by decide)
  have c58 := grChooseNumericalStep 28420 57 1676576874761900736399562373916050682327983820168377071797311566401262258128873014462614807573112271423613880898643173649361519910429487977405556362561280666245457270479042569600 819874998256410182525875648472085267290838018817856532541157723411017265988090091537985237710279023351516560412555454038221392917577785646606099915712510405805515595906846282785600 c57 (by decide)
  exact ⟨c56,c57,c58⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem grStarMassLower56 :
    (80:ℝ)/100000000 ≤ (Nat.choose 28420 56 : ℝ) * (1/1023)^(56:ℕ) * (1-1/1023)^(28364:ℕ) := by
  rw [grStarMassNumerators.1]
  have hb : (8823/10000:ℝ) ≤ ((1022/1023:ℝ)^128) := by norm_num
  have hb' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8823/10000) hb 221
  let L : ℝ := 3369231485736438512719470290269880443262412838443008499945239010184457365440197497686117756017042711576152559978235118389987541774590354488510672425116097799181746735908384800 * (1/1023)^(56:ℕ)
  have hL : 0 ≤ L := by unfold L; positivity
  change _ ≤ L * (1-1/1023)^(28364:ℕ)
  have hbase : (1-1/1023:ℝ) = 1022/1023 := by norm_num
  rw [hbase, grGroupedPower (1022/1023) 28364 128 221 76 (by decide)]
  calc
    _ ≤ L * (8823/10000)^221 * (1022/1023)^(76:ℕ) := by
      unfold L
      norm_num
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' hL) (by positivity)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem grStarMassLower57 :
    (39:ℝ)/100000000 ≤ (Nat.choose 28420 57 : ℝ) * (1/1023)^(57:ℕ) * (1-1/1023)^(28363:ℕ) := by
  rw [grStarMassNumerators.2.1]
  have hb : (8823/10000:ℝ) ≤ ((1022/1023:ℝ)^128) := by norm_num
  have hb' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8823/10000) hb 221
  let L : ℝ := 1676576874761900736399562373916050682327983820168377071797311566401262258128873014462614807573112271423613880898643173649361519910429487977405556362561280666245457270479042569600 * (1/1023)^(57:ℕ)
  have hL : 0 ≤ L := by unfold L; positivity
  change _ ≤ L * (1-1/1023)^(28363:ℕ)
  have hbase : (1-1/1023:ℝ) = 1022/1023 := by norm_num
  rw [hbase, grGroupedPower (1022/1023) 28363 128 221 75 (by decide)]
  calc
    _ ≤ L * (8823/10000)^221 * (1022/1023)^(75:ℕ) := by
      unfold L
      norm_num
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' hL) (by positivity)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem grStarMassLower58 :
    (19:ℝ)/100000000 ≤ (Nat.choose 28420 58 : ℝ) * (1/1023)^(58:ℕ) * (1-1/1023)^(28362:ℕ) := by
  rw [grStarMassNumerators.2.2]
  have hb : (8823/10000:ℝ) ≤ ((1022/1023:ℝ)^128) := by norm_num
  have hb' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8823/10000) hb 221
  let L : ℝ := 819874998256410182525875648472085267290838018817856532541157723411017265988090091537985237710279023351516560412555454038221392917577785646606099915712510405805515595906846282785600 * (1/1023)^(58:ℕ)
  have hL : 0 ≤ L := by unfold L; positivity
  change _ ≤ L * (1-1/1023)^(28362:ℕ)
  have hbase : (1-1/1023:ℝ) = 1022/1023 := by norm_num
  rw [hbase, grGroupedPower (1022/1023) 28362 128 221 74 (by decide)]
  calc
    _ ≤ L * (8823/10000)^221 * (1022/1023)^(74:ℕ) := by
      unfold L
      norm_num
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' hL) (by positivity)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem grStarPairUpper :
    (1+2/1023:ℝ)^28420 / (2:ℝ)^112 ≤ 1/3000000000 := by
  have hb : ((1025/1023:ℝ)^128) ≤ (12842/10000:ℝ) := by norm_num
  have hb' := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (1025/1023)^128) hb 222
  rw [show (1+2/1023:ℝ) = 1025/1023 by norm_num,
    grGroupedPower (1025/1023) 28420 128 222 4 (by decide)]
  calc
    _ ≤ ((12842/10000:ℝ)^222 * (1025/1023)^4) / (2:ℝ)^112 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb' (by positivity)) (by positivity)
    _ ≤ _ := by norm_num


noncomputable def grStar {n : ℕ} (root : Fin n) : GrGraph n := by
  classical
  refine {weight := fun u v => if (u=root ∧ v≠root) ∨ (v=root ∧ u≠root) then 1 else 0
          symmetric := ?_, zeroLoop := ?_, nonnegative := ?_}
  · intro u v
    simp only [or_comm]
  · intro u
    by_cases h : u=root <;> simp [h]
  · intro u v
    split <;> norm_num

theorem grStarConnected {n : ℕ} (root : Fin n) : grGraphConnected (grStar root) := by
  refine ⟨lt_of_le_of_lt (Nat.zero_le _) root.isLt, ?_⟩
  intro u v
  have hU : Relation.ReflTransGen (fun a b => 0 < (grStar root).weight a b) u root := by
    by_cases h : u=root
    · subst u; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [grStar,h])
  have hV : Relation.ReflTransGen (fun a b => 0 < (grStar root).weight a b) root v := by
    by_cases h : v=root
    · subst v; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [grStar,h])
  exact hU.trans hV

theorem grStarEdgeCharacter {n : ℕ} (root : Fin n) (hroot : root.val=0) (e : GrEdge n) :
    e ∈ grEdges (grStar root) ↔ e.1=root ∧ e.2≠root := by
  classical
  rcases e with ⟨u,v⟩
  simp only [grEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  change u<v ∧ 0 < (grStar root).weight u v ↔ u=root ∧ v≠root
  constructor
  · rintro ⟨hlt,hp⟩
    change (0:ℝ) < (if (u=root ∧ v≠root) ∨ (v=root ∧ u≠root) then 1 else 0) at hp
    split at hp
    next h =>
      rcases h with h | h
      · exact h
      · have hf : u.val < v.val := hlt
        rw [h.1,hroot] at hf
        omega
    next => norm_num at hp
  · rintro ⟨hEq,h⟩
    subst u
    refine ⟨?_,by simp [grStar,h]⟩
    change root.val < v.val
    rw [hroot]
    have hv : v.val ≠ 0 := by
      intro h0
      apply h
      exact Fin.ext (h0.trans hroot.symm)
    omega

theorem grStarEdgeCard {n : ℕ} (root : Fin n) (hroot : root.val=0) :
    (grEdges (grStar root)).card = n-1 := by
  classical
  let leaves := (Finset.univ : Finset (Fin n)).erase root
  have hEdges : grEdges (grStar root) = leaves.image (fun v => (root,v)) := by
    ext e
    rw [grStarEdgeCharacter root hroot, Finset.mem_image]
    constructor
    · rintro ⟨hu,hv⟩
      refine ⟨e.2, ?_, ?_⟩
      · simp [leaves, hv]
      · ext <;> simp [hu]
    · rintro ⟨v,hv,rfl⟩
      simp [leaves] at hv
      simp [hv]
  rw [hEdges, Finset.card_image_of_injective _ (fun u v h => congrArg Prod.snd h)]
  unfold leaves
  rw [Finset.card_erase_of_mem (Finset.mem_univ root)]
  simp

theorem grStarLeafDegree {n : ℕ} (root v : Fin n) (hv : v≠root) :
    grDegree (grStar root) v = 1 := by
  classical
  have hf : (Finset.univ.filter (fun u => 0 < (grStar root).weight v u)) = {root} := by
    ext u
    by_cases h : u=root <;> simp [grStar, hv, h]
  unfold grDegree
  rw [hf]
  simp

theorem grStarCenterDegree {n : ℕ} (root : Fin n) :
    grDegree (grStar root) root = n-1 := by
  classical
  have hf : (Finset.univ.filter (fun u => 0 < (grStar root).weight root u)) =
      (Finset.univ : Finset (Fin n)).erase root := by
    ext u
    by_cases h : u=root <;> simp [grStar, h]
  unfold grDegree
  rw [hf, Finset.card_erase_of_mem (Finset.mem_univ root)]
  simp

noncomputable def grDegreeWitnessGraph : GrGraph 1024 := grStar 0

noncomputable def grDegreeWitnessP : GrEdge 1024 → ℝ := fun _ => 1/1023

abbrev GrStarEdge := GrActualEdge grDegreeWitnessGraph

theorem grStarSlotsExist : ∃ q : ℕ, q=28420 := ⟨28420,rfl⟩
noncomputable def grStarSlots : ℕ := Classical.choose grStarSlotsExist
theorem grStarSlots_exact : grStarSlots = 28420 := Classical.choose_spec grStarSlotsExist

set_option maxRecDepth 16384 in
theorem grStarCount : Fintype.card GrStarEdge = 1023 := by
  change (grEdges (grStar (0:Fin 1024))).attach.card = _
  rw [Finset.card_attach, grStarEdgeCard _ rfl]

set_option maxRecDepth 16384 in
theorem grStarLaw : grSamplingDistribution grDegreeWitnessGraph grDegreeWitnessP := by
  constructor
  · intros; norm_num [grDegreeWitnessP]
  · simp only [grDegreeWitnessP, Finset.sum_const, nsmul_eq_mul]
    change ((grEdges (grStar (0:Fin 1024))).card : ℝ) * (1/1023) = _
    rw [grStarEdgeCard _ rfl]
    norm_num

set_option maxRecDepth 16384 in
theorem grStarMeetsLower (e : GrEdge 1024) (he : e ∈ grEdges grDegreeWitnessGraph) :
    (999/1000 : ℝ) / ((1024:ℝ) *
      min (grDegree grDegreeWitnessGraph e.1 : ℝ) (grDegree grDegreeWitnessGraph e.2 : ℝ)) ≤
        grDegreeWitnessP e := by
  obtain ⟨h0,h1⟩ := (grStarEdgeCharacter (0:Fin 1024) rfl e).1 he
  unfold grDegreeWitnessGraph
  rw [h0, grStarCenterDegree, grStarLeafDegree _ _ h1]
  norm_num [grDegreeWitnessP]

set_option maxRecDepth 16384 in
theorem grStarDegreeFailure (s : Fin grStarSlots → GrStarEdge) (e : GrStarEdge)
    (h : 56 ≤ grOccCount (fun f => f=e) s) :
    ¬ grRescaledDegreeBound grDegreeWitnessGraph (grReweight grDegreeWitnessGraph grDegreeWitnessP s) := by
  classical
  intro good
  have hchar (f : GrStarEdge) : f.val.1=0 ∧ f.val.2≠0 :=
    (grStarEdgeCharacter (0:Fin 1024) rfl f.val).1 f.property
  have heq :
      (grEdges grDegreeWitnessGraph).filter (grIncidence e.val.2) = {e.val} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hinc⟩
      let f' : GrStarEdge := ⟨f,hm⟩
      have h' := hchar f'
      change f.1=0 ∧ f.2≠0 at h'
      have hv : f.2=e.val.2 := by
        rcases hinc with first | second
        · exact False.elim ((hchar e).2 (first.symm.trans h'.1))
        · exact second
      exact Prod.ext (h'.1.trans (hchar e).1.symm) hv
    · rintro rfl
      exact ⟨e.property,Or.inr rfl⟩
  have hw : grTrueWeight grDegreeWitnessGraph e.val = 1 := by
    obtain ⟨h0,h1⟩ := hchar e
    simp [grTrueWeight, grDegreeWitnessGraph, grStar,h0,h1]
  have hr : grReweight grDegreeWitnessGraph grDegreeWitnessP s e.val =
      (grOccCount (fun f => f=e) s : ℝ) * (1023/28420) := by
    have hw' : grDegreeWitnessGraph.weight e.val.1 e.val.2 = 1 := hw
    unfold grReweight grOccCount grOccMask
    simp only [Subtype.val_inj, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      grDegreeWitnessP, hw']
    congr 1
    rw [grStarSlots_exact]
    norm_num
  have hb := good e.val.2
  rw [heq, Finset.sum_singleton, hw, div_one, hr] at hb
  have hd : grDegree grDegreeWitnessGraph e.val.2 = 1 :=
    grStarLeafDegree _ _ (hchar e).2
  rw [hd] at hb
  have hR : (56:ℝ) ≤ grOccCount (fun f => f=e) s := by exact_mod_cast h
  have hworst : (56:ℝ)*(1023/28420) ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_right hR (show (0:ℝ) ≤ 1023/28420 by norm_num)
    exact hh.trans (by simpa only [Nat.cast_one, mul_one] using hb)
  norm_num at hworst



theorem grThreeLevelsLower {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (X : Ω → ℕ) (k : ℕ) :
    grEventMass w (fun ω => X ω = k) + grEventMass w (fun ω => X ω = k+1) +
      grEventMass w (fun ω => X ω = k+2) ≤ grEventMass w (fun ω => k ≤ X ω) := by
  classical
  unfold grEventMass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  by_cases h₀ : X ω = k
  · have h₁ : X ω ≠ k+1 := by omega
    have h₂ : X ω ≠ k+2 := by omega
    simp [h₀,h₁,h₂]
  by_cases h₁ : X ω = k+1
  · have h₂ : X ω ≠ k+2 := by omega
    have le₀ : k ≤ X ω := by omega
    simp [h₀,h₁,h₂,le₀]
  by_cases h₂ : X ω = k+2
  · have le₀ : k ≤ X ω := by omega
    simp [h₀,h₁,h₂,le₀]
  by_cases h₃ : k ≤ X ω <;> simp [h₀,h₁,h₂,h₃,hw ω]

set_option maxRecDepth 16384 in
noncomputable def grStarDrawMass (s : Fin grStarSlots → GrStarEdge) : ℝ :=
  ∏ i, grDegreeWitnessP (s i).val

set_option maxRecDepth 16384 in
def grStarBad (e : GrStarEdge) (s : Fin grStarSlots → GrStarEdge) : Prop :=
  56 ≤ grOccCount (fun f => f=e) s

set_option maxRecDepth 16384 in
theorem grStarFiniteMass : ∑ e : GrStarEdge, grDegreeWitnessP e.val = 1 := by
  simp only [grDegreeWitnessP, Finset.sum_const, Finset.card_univ, grStarCount, nsmul_eq_mul]
  norm_num

set_option maxRecDepth 16384 in
theorem grStarDrawTotal : ∑ s, grStarDrawMass s = 1 := by
  simpa only [grStarDrawMass, grStarFiniteMass, one_pow] using
    grProductMass grStarSlots (fun e : GrStarEdge => grDegreeWitnessP e.val)

set_option maxRecDepth 16384 in
theorem grStarDrawNonnegative (s : Fin grStarSlots → GrStarEdge) : 0 ≤ grStarDrawMass s := by
  unfold grStarDrawMass
  apply Finset.prod_nonneg
  intro i _
  norm_num [grDegreeWitnessP]

theorem grEventSingle {I : Type} [Fintype I] (p : I → ℝ) (e : I) :
    grEventMass p (fun i => i=e) = p e := by
  classical
  unfold grEventMass
  rw [Finset.sum_eq_single e]
  · simp
  · intro j _ hj
    exact if_neg hj
  · simp

theorem grEventPair {I : Type} [Fintype I] (p : I → ℝ) (e f : I) (h : e≠f) :
    grEventMass p (fun g => g=e ∨ g=f) = p e + p f := by
  classical
  rw [← grEventSingle p e, ← grEventSingle p f]
  unfold grEventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hx : g=e
  · subst g; simp [h]
  · by_cases hy : g=f
    · subst g; simp [h.symm]
    · simp [hx,hy]

theorem grStarSingleMarginal (e : GrStarEdge) :
    grEventMass (fun f : GrStarEdge => grDegreeWitnessP f.val) (fun f => f=e) = 1/1023 := by
  rw [grEventSingle]
  rfl

theorem grStarDoubleMarginal (e f : GrStarEdge) (h : e≠f) :
    grEventMass (fun g : GrStarEdge => grDegreeWitnessP g.val) (fun g => g=e ∨ g=f) = 2/1023 := by
  rw [grEventPair _ _ _ h]
  unfold grDegreeWitnessP
  ring

set_option maxRecDepth 16384 in
theorem grStarEachBadLower (e : GrStarEdge) :
    (138:ℝ)/100000000 ≤ grEventMass grStarDrawMass (grStarBad e) := by
  have H :=
    grThreeLevelsLower grStarDrawMass grStarDrawNonnegative (grOccCount (fun f => f=e)) 56
  have hb (k : ℕ) : grEventMass grStarDrawMass (fun s => grOccCount (fun f => f=e) s = k) =
      (Nat.choose 28420 k : ℝ)*(1/1023)^k*(1-1/1023)^(28420-k) := by
    have h := grOccBinomial (q:=grStarSlots) (fun f : GrStarEdge => grDegreeWitnessP f.val)
      (fun f => f=e) (1/1023) grStarFiniteMass (grStarSingleMarginal e) k
    have rhs : (Nat.choose grStarSlots k : ℝ)*(1/1023)^k*(1-1/1023)^(grStarSlots-k) =
      (Nat.choose 28420 k : ℝ)*(1/1023)^k*(1-1/1023)^(28420-k) := by rw [grStarSlots_exact]
    calc
      _ = (∑ s : Fin grStarSlots → GrStarEdge,
          if grOccCount (fun f => f=e) s = k then ∏ i, grDegreeWitnessP (s i).val else 0) := by
        classical
        unfold grEventMass grStarDrawMass
        apply Finset.sum_congr rfl
        intro s _
        by_cases hh : grOccCount (fun f => f=e) s = k
        · simp only [if_pos hh]
        · simp only [if_neg hh]
      _ = _ := h.trans rhs
  have h56 := grStarMassLower56.trans (hb 56).symm.le
  have h57 := grStarMassLower57.trans (hb 57).symm.le
  have h58 := grStarMassLower58.trans (hb 58).symm.le
  have H57 : 56+1 = (57:ℕ) := rfl
  have H58 : 56+2 = (58:ℕ) := rfl
  rw [H57,H58] at H
  have hlo := add_le_add (add_le_add h56 h57) h58
  have hsum : (138:ℝ)/100000000 ≤ (80:ℝ)/100000000 + (39:ℝ)/100000000 + (19:ℝ)/100000000 := by norm_num
  exact hsum.trans (hlo.trans H)

set_option maxRecDepth 16384 in
theorem grStarOccCountPair (e f : GrStarEdge) (h : e≠f) (s : Fin grStarSlots → GrStarEdge) :
    grOccCount (fun g => g=e ∨ g=f) s =
      grOccCount (fun g => g=e) s + grOccCount (fun g => g=f) s := by
  classical
  have hh : grOccMask (fun g => g=e ∨ g=f) s =
      grOccMask (fun g => g=e) s ∪ grOccMask (fun g => g=f) s := by
    ext i
    simp [grOccMask]
  have hdis : Disjoint (grOccMask (fun g => g=e) s) (grOccMask (fun g => g=f) s) := by
    rw [Finset.disjoint_left]
    intro i hx hy
    have hx' : s i=e := by simpa [grOccMask] using hx
    have hy' : s i=f := by simpa [grOccMask] using hy
    exact h (hx'.symm.trans hy')
  unfold grOccCount
  rw [hh, Finset.card_union_of_disjoint hdis]

set_option maxRecDepth 16384 in
theorem grStarBothBadUpper (e f : GrStarEdge) :
    grEventMass grStarDrawMass (fun s => e≠f ∧ grStarBad e s ∧ grStarBad f s) ≤
      1/3000000000 := by
  by_cases h : e=f
  · subst f
    simp [grEventMass]
  · have hsub : ∀ s, e≠f ∧ grStarBad e s ∧ grStarBad f s →
        112 ≤ grOccCount (fun g => g=e ∨ g=f) s := by
      rintro s ⟨_,he,hf⟩
      rw [grStarOccCountPair e f h]
      exact Nat.add_le_add he hf
    refine (grEventMass_monotone _ grStarDrawNonnegative hsub).trans ?_
    have hu := grOccTailMGF (q:=grStarSlots) (fun f : GrStarEdge => grDegreeWitnessP f.val)
      (fun g => g=e ∨ g=f) (2/1023) (fun _ => by norm_num [grDegreeWitnessP])
      grStarFiniteMass (grStarDoubleMarginal e f h) 112
    have hm : (1+2/1023:ℝ)^grStarSlots / (2:ℝ)^112 ≤ 1/3000000000 := by
      rw [grStarSlots_exact]
      exact grStarPairUpper
    calc
      _ = (∑ s : Fin grStarSlots → GrStarEdge,
          if 112 ≤ grOccCount (fun g => g=e ∨ g=f) s then ∏ i, grDegreeWitnessP (s i).val else 0) := by
        classical
        unfold grEventMass grStarDrawMass
        apply Finset.sum_congr rfl
        intro s _
        by_cases hh : 112 ≤ grOccCount (fun g => g=e ∨ g=f) s
        · simp only [if_pos hh]
        · simp only [if_neg hh]
      _ ≤ _ := hu.trans hm

set_option maxRecDepth 16384 in
theorem grStarBadUnionStrict :
    (1/1024:ℝ) < grEventMass grStarDrawMass (fun s => ∃ e, grStarBad e s) := by
  have hab := grEventMass_BonferroniOrdered grStarDrawMass grStarDrawNonnegative grStarBad
  have hlo : (1023:ℝ)*(138/100000000) ≤ (∑ e : GrStarEdge, grEventMass grStarDrawMass (grStarBad e)) := by
    calc
      _ = ∑ _e : GrStarEdge, (138:ℝ)/100000000 := by simp only [Finset.sum_const, Finset.card_univ, grStarCount,nsmul_eq_mul, Nat.cast_ofNat]
      _ ≤ _ := Finset.sum_le_sum fun e _ => grStarEachBadLower e
  have hhi : (∑ e : GrStarEdge, ∑ f : GrStarEdge,
      grEventMass grStarDrawMass (fun s => e≠f ∧ grStarBad e s ∧ grStarBad f s)) ≤
        (1023:ℝ)*1023/3000000000 := by
    calc
      _ ≤ ∑ _e : GrStarEdge, ∑ _f : GrStarEdge, (1:ℝ)/3000000000 :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => grStarBothBadUpper e f
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, grStarCount,nsmul_eq_mul, Nat.cast_ofNat]; ring
  linarith only [hab,hlo,hhi]

set_option maxRecDepth 16384 in
set_option maxRecDepth 16384 in
theorem grRefutePrintedDegreeLemma : ¬ grPrintedDegreeLemma := by
  intro h
  have hsuccess := h 1024 grDegreeWitnessGraph grStarSlots grDegreeWitnessP (999/1000)
    (grStarConnected (0:Fin 1024)) grStarLaw (by norm_num) (by norm_num)
    (by rw [grStarSlots_exact]; exact grDegreeStarNumericalSampling) grStarMeetsLower
  classical
  let good (s : Fin grStarSlots → GrStarEdge) := grRescaledDegreeBound grDegreeWitnessGraph
      (grReweight grDegreeWitnessGraph grDegreeWitnessP s)
  have heq : grSamplingProbability grDegreeWitnessGraph (q:=grStarSlots) grDegreeWitnessP good =
      grEventMass grStarDrawMass good := rfl
  change 1-1/(1024:ℝ) ≤ grSamplingProbability grDegreeWitnessGraph grDegreeWitnessP good at hsuccess
  rw [heq] at hsuccess
  have hsum :
      grEventMass grStarDrawMass good +
      grEventMass grStarDrawMass (fun s => ∃ e, grStarBad e s) ≤ 1 := by
    unfold grEventMass
    rw [← grStarDrawTotal, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s _
    by_cases hbad : ∃ e, grStarBad e s
    · obtain ⟨e,he⟩ := hbad
      have hn : ¬ good s := grStarDegreeFailure s e he
      simp [hn, show ∃ e, grStarBad e s from ⟨e,he⟩]
    · by_cases hg : good s <;> simp [hbad,hg,grStarDrawNonnegative]
  linarith only [hsuccess, hsum, grStarBadUnionStrict]


noncomputable def grLNorm {n : ℕ} (L : GrMatrix n) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (grQuadratic L x)

noncomputable def grSketchSq {n k : ℕ} (Z : Fin k → Fin n → ℝ) (u v : Fin n) : ℝ :=
  ∑ i, (Z i u - Z i v)^2

def grPrintedStability : Prop :=
  ∀ (n k : ℕ) (G : GrGraph n) (P : GrMatrix n) (Z Ztilde : Fin k → Fin n → ℝ)
    (wmin wmax ε δ : ℝ),
    grGraphConnected G → grMoorePenrose (grLaplacian G) P →
    grMinConductance G wmin → grMaxConductance G wmax →
    0 < ε → ε ≤ 1 → 0 ≤ δ →
    (∀ u v, (1-ε) * grResistance P u v ≤ grSketchSq Z u v ∧
      grSketchSq Z u v ≤ (1+ε) * grResistance P u v) →
    (∀ i, grLNorm (grLaplacian G) (Z i - Ztilde i) ≤ δ * grLNorm (grLaplacian G) (Z i)) →
    δ ≤ (ε/3) * Real.sqrt (2*(1-ε)*wmin / ((1+ε)*(n : ℝ)^3*wmax)) →
    ∀ u v, (1-ε)^2 * grResistance P u v ≤ grSketchSq Ztilde u v ∧
      grSketchSq Ztilde u v ≤ (1+ε)^2 * grResistance P u v

theorem grSquaredStabilityFromRelativeNorms
    (R a b ε : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε) (hu : ε ≤ 1)
    (hlo : (1-ε)*R ≤ a^2) (hhi : a^2 ≤ (1+ε)*R) (hd : |a-b| ≤ ε/3*a) :
    (1-ε)^2*R ≤ b^2 ∧ b^2 ≤ (1+ε)^2*R := by
  have hb1 : (1-ε/3)*a ≤ b := by linarith [(abs_le.mp hd).2]
  have hb2 : b ≤ (1+ε/3)*a := by linarith [(abs_le.mp hd).1]
  have hp : 0 ≤ (1-ε/3)*a := mul_nonneg (by linarith) ha
  have hm : 0 ≤ (1+ε/3)*a := mul_nonneg (by linarith) ha
  have hex : 0 ≤ ε^2 / 9 := by positivity
  have hquad := mul_nonneg hε.le (show 0 ≤ 1-ε by linarith)
  have hsm : (1-ε/3)^2 ≥ 1-ε := by nlinarith only [hex,hε]
  have hlg : (1+ε/3)^2 ≤ 1+ε := by nlinarith only [hquad,hε]
  constructor
  · calc
      (1-ε)^2*R = (1-ε)*((1-ε)*R) := by ring
      _ ≤ (1-ε)*a^2 := mul_le_mul_of_nonneg_left hlo (by linarith)
      _ ≤ ((1-ε/3)*a)^2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsm (sq_nonneg _)
      _ ≤ b^2 := pow_le_pow_left₀ hp hb1 2
  · calc
      b^2 ≤ ((1+ε/3)*a)^2 := pow_le_pow_left₀ hb hb2 2
      _ ≤ (1+ε)*a^2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hlg (sq_nonneg _)
      _ ≤ (1+ε)*((1+ε)*R) := mul_le_mul_of_nonneg_left hhi (by linarith)
      _ = (1+ε)^2*R := by ring

def grSubgraphWeight {n : ℕ} (G : GrGraph n) (H : GrEdge n → ℝ) : Prop :=
  ∀ e, 0 ≤ H e ∧ (0 < H e → e ∈ grEdges G)

noncomputable def grSubgraphSize {n : ℕ} (G : GrGraph n) (H : GrEdge n → ℝ) : ℕ :=
  open Classical in ((grEdges G).filter (fun e => 0 < H e)).card

noncomputable def grScaleLog (x : ℝ) := 1 + Real.log (max x 1)

-- A random output is recorded together with the word-operation count for the execution producing it.
structure GrSparsifierExecution where
  run : ∀ (n : ℕ), GrGraph n → ℝ → PMF ((GrEdge n → ℝ) × ℕ)

def grPrintedJointAlgorithm : Prop :=
  ∃ A : GrSparsifierExecution, ∃ Ctime Csize : ℝ, 0 < Ctime ∧ 0 < Csize ∧
    ∃ N a b c : ℕ, ∀ (n : ℕ) (G : GrGraph n) (ε : ℝ),
      grGraphConnected G → 0 < ε →
      let m := ((grEdges G).card : ℝ)
      let law := A.run n G ε
      (∀ y ∈ law.support, grSubgraphWeight G y.1) ∧
      ENNReal.ofReal (1/2) ≤ law.toOuterMeasure
        {y | grDirectSpectral G y.1 ε ∧ grRescaledDegreeBound G y.1} ∧
      (N ≤ n → ∀ y ∈ law.support,
        (grSubgraphSize G y.1 : ℝ) ≤ Csize * n * Real.log n / ε^2 ∧
        (y.2 : ℝ) ≤ Ctime * m / ε^2 *
          (grScaleLog n)^a * (grScaleLog m)^b * (grScaleLog (1/ε))^c)



open scoped BigOperators

abbrev GrSign (k d : ℕ) := Fin k → Fin d → Bool

noncomputable def grSquareNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2

noncomputable def grSignProjection {k d : ℕ} (Q : GrSign k d) (x : Fin d → ℝ) : Fin k → ℝ :=
  fun i => ∑ j, ((if Q i j then 1 else -1) / Real.sqrt (k : ℝ)) * x j

def grJLEvent {n k d : ℕ} (v : Fin n → Fin d → ℝ) (ε : ℝ) (Q : GrSign k d) : Prop :=
  ∀ i j,
  (1-ε) * grSquareNorm (v i - v j) ≤ grSquareNorm (grSignProjection Q (v i) - grSignProjection Q (v j)) ∧
    grSquareNorm (grSignProjection Q (v i) - grSignProjection Q (v j)) ≤
      (1+ε) * grSquareNorm (v i - v j)

noncomputable def grJLSampleSpace {n k d : ℕ} (v : Fin n → Fin d → ℝ)
    (ε : ℝ) : Finset (GrSign k d) :=
  open Classical in Finset.univ.filter (grJLEvent v ε)

def grPrintedJL : Prop :=
  ∀ (logarithm : ℝ → ℝ), (logarithm = Real.log ∨ logarithm = fun n => Real.log n / Real.log 2) →
    ∀ (n d k : ℕ) (v : Fin n → Fin d → ℝ) (ε : ℝ), 0 < n → 0 < k → 0 < ε →
      24 * logarithm (n : ℝ) / ε^2 ≤ (k : ℝ) →
      1 - 1 / (n : ℝ) ≤ ((grJLSampleSpace (k := k) v ε).card : ℝ) /
        (Fintype.card (GrSign k d) : ℝ)

noncomputable def grJLWitness : Fin (2^32) → Fin 30 → ℝ :=
  fun i _ => if i = 0 then 1 else 0

theorem grJLAllPlusFails : ¬ grJLEvent (k := 1) grJLWitness 28 (fun _ _ => true) := by
  intro h
  have hu := (h 0 1).2
  norm_num [grJLWitness, grSquareNorm, grSignProjection, Finset.sum_const] at hu

theorem grOmittedCard {A : Type} [Fintype A] (s : Finset A) (a : A) (h : a ∉ s) :
    s.card < Fintype.card A := by
  classical
  have hproper : s ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
    intro he
    apply h
    rw [he]
    exact Finset.mem_univ _
  simpa only [Finset.card_univ] using Finset.card_lt_card hproper

theorem grSignCard : Fintype.card (GrSign 1 30) = 1073741824 := by
  norm_num [GrSign, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

set_option maxRecDepth 2048 in
theorem grRefutePrintedJL : ¬ grPrintedJL := by
  intro h
  have hnlog : Real.log ((2:ℝ)^32) ≤ 32 := by
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    have hℓ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have bound : 24 * Real.log ((2^32 : ℕ) : ℝ) / (28:ℝ)^2 ≤ (1:ℕ) := by
    norm_num at hnlog ⊢
    linarith
  have hprob := h Real.log (Or.inl rfl) (2^32) 30 1 grJLWitness 28
      (by decide) (by decide) (by norm_num) bound
  classical
  let positive : GrSign 1 30 := fun _ _ => true
  have hnot : positive ∉ grJLSampleSpace (k := 1) grJLWitness 28 := by
    simp only [grJLSampleSpace, Finset.mem_filter, Finset.mem_univ, true_and]
    exact grJLAllPlusFails
  have hsmall := grOmittedCard (grJLSampleSpace (k := 1) grJLWitness 28) positive hnot
  rw [grSignCard] at hsmall hprob
  have hnat : (grJLSampleSpace (k := 1) grJLWitness 28).card ≤ 1073741823 :=
    Nat.le_of_lt_succ hsmall
  have hcast : ((grJLSampleSpace (k := 1) grJLWitness 28).card : ℝ) ≤ 1073741823 :=
    Nat.cast_le.mpr hnat
  have hp : (0:ℝ) < 1073741824 := by norm_num
  have hprod : (1-1/((2^32 : ℕ) : ℝ))*1073741824 ≤
      ((grJLSampleSpace (k:=1) grJLWitness 28).card : ℝ) := by
    exact (le_div_iff₀ hp).mp hprob
  have hstrict : (1073741823:ℝ) < (1-1/((2^32 : ℕ) : ℝ))*1073741824 := by norm_num
  exact (not_le.mpr hstrict) (hprod.trans hcast)


open scoped BigOperators Matrix.Norms.L2Operator ENNReal
open MeasureTheory ProbabilityTheory

abbrev GgVector (d : ℕ) := Fin d → ℝ

noncomputable def ggEuclideanNorm {d : ℕ} (x : GgVector d) : ℝ :=
  ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖
abbrev GgMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def ggOuter {d : ℕ} (x : GgVector d) : GgMatrix d :=
  fun i j => x i * x j

noncomputable def ggCovariance {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (p : Measure Ω) (y : Ω → GgVector d) : GgMatrix d :=
  fun i j => ∫ ω, ggOuter (y ω) i j ∂p

noncomputable def ggEmpirical {d q : ℕ} {Ω : Type}
    (draws : Fin q → Ω → GgVector d) (ω : Ω) : GgMatrix d :=
  fun i j => (∑ k : Fin q, ggOuter (draws k ω) i j)/(q:ℝ)

def ggPrintedRVAt (C : ℝ) : Prop :=
  ∀ (d q : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (p : Measure Ω) [IsProbabilityMeasure p]
    (y : Ω → GgVector d) (M : ℝ) (draws : Fin q → Ω → GgVector d),
    0 < q → Measurable y → (∀ ω, ggEuclideanNorm (y ω) ≤ M) → ‖ggCovariance p y‖ ≤ 1 →
    iIndepFun draws p → (∀ k, IdentDistrib (draws k) y p p) →
    (∫ ω, ‖ggEmpirical draws ω - ggCovariance p y‖ ∂p) ≤
      min (C*M*Real.sqrt (Real.log q / q)) 1

def ggPrintedConcentration : Prop := ∃ C : ℝ, 0 < C ∧ ggPrintedRVAt C

noncomputable def ggFair : @Measure (Fin 2) ⊤ :=
  (1/2 : ℝ≥0∞) • Measure.dirac 0 + (1/2 : ℝ≥0∞) • Measure.dirac 1

theorem ggFairProbability : @IsProbabilityMeasure (Fin 2) ⊤ ggFair := by
  constructor
  norm_num [ggFair]
  have h : (2⁻¹ : ℝ≥0∞) ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h,h⟩) ENNReal.one_ne_top).mp
  rw [ENNReal.toReal_add h h]
  norm_num [ENNReal.toReal_inv]

theorem ggFairIntegral (f : Fin 2 → ℝ) : ∫ z, f z ∂ggFair = (f 0 + f 1)/2 := by
  letI : MeasurableSpace (Fin 2) := ⊤
  letI : MeasurableSingletonClass (Fin 2) := ⟨fun _ => trivial⟩
  change ∫ z, f z ∂((1/2 : ℝ≥0∞) • Measure.dirac 0 + (1/2 : ℝ≥0∞) • Measure.dirac 1) = _
  have hhalf : (1/2 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  have ha : Integrable f ((1/2 : ℝ≥0∞) • Measure.dirac 0) :=
    (Integrable.of_finite (μ := Measure.dirac 0)).smul_measure hhalf
  have hb : Integrable f ((1/2 : ℝ≥0∞) • Measure.dirac 1) :=
    (Integrable.of_finite (μ := Measure.dirac 1)).smul_measure hhalf
  rw [integral_add_measure ha hb]
  simp [integral_smul_measure,integral_dirac,ENNReal.toReal_div]
  ring

noncomputable def ggBernoulliVector (w : Fin 2) : GgVector 1 :=
  fun _ : Fin 1 => if w = 0 then (0 : ℝ) else 1

theorem ggNormSingle (A : GgMatrix 1) : ‖A‖ = |A 0 0| := by
  have eq : A = Matrix.diagonal (fun _ : Fin 1 => A 0 0) := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i; subst j
    simp
  conv_lhs => rw [eq,Matrix.l2_opNorm_diagonal]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr (fun _ => by rfl))
    (norm_le_pi_norm (fun _ : Fin 1 => A 0 0) 0)

theorem ggRefuteAtOne (C : ℝ) : ¬ ggPrintedRVAt C := by
  intro H
  letI : MeasurableSpace (Fin 2) := ⊤
  letI : MeasurableSingletonClass (Fin 2) := ⟨fun _ => trivial⟩
  letI : IsProbabilityMeasure ggFair := ggFairProbability
  let y := ggBernoulliVector
  have ymeas : Measurable y := measurable_of_countable y
  have ynorm : ∀ w, ggEuclideanNorm (y w) ≤ 1 := by
    intro w
    fin_cases w <;> norm_num [y,ggBernoulliVector,ggEuclideanNorm,EuclideanSpace.norm_eq,Fin.sum_univ_one]
  have mean : ggCovariance ggFair y 0 0 = 1/2 := by
    rw [ggCovariance,ggFairIntegral]
    norm_num [y,ggBernoulliVector,ggOuter]
  have cov : ‖ggCovariance ggFair y‖ ≤ 1 := by rw [ggNormSingle,mean]; norm_num
  have result := H 1 1 (Fin 2) ggFair y 1 (fun _ => y) (by norm_num) ymeas ynorm cov
    iIndepFun.of_subsingleton (fun _ => IdentDistrib.refl ymeas.aemeasurable)
  rw [ggFairIntegral] at result
  have empirical (w : Fin 2) : ggEmpirical (fun _ : Fin 1 => y) w 0 0 =
      if w = 0 then 0 else 1 := by
    fin_cases w <;> norm_num [ggEmpirical,Fin.sum_univ_one,ggOuter,y,ggBernoulliVector]
  simp only [ggNormSingle,Matrix.sub_apply,mean,empirical] at result
  norm_num at result

theorem ggRefutePrintedConcentration : ¬ ggPrintedConcentration := by
  rintro ⟨C,_,h⟩
  exact ggRefuteAtOne C h

open scoped BigOperators Matrix.Norms.L2Operator ENNReal
open MeasureTheory ProbabilityTheory

local instance ggTwoMeas : MeasurableSpace (Fin 2) := ⊤
local instance ggTwoSingleton : MeasurableSingletonClass (Fin 2) := ⟨fun _ => trivial⟩

noncomputable def ggLoaded : Measure (Fin 2) :=
  ENNReal.ofReal (3/4) • Measure.dirac 0 + ENNReal.ofReal (1/4) • Measure.dirac 1

local instance ggLoadedProbability : IsProbabilityMeasure ggLoaded := by
  constructor
  simp only [ggLoaded,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

noncomputable def ggLoadedPair : Measure (Fin 2 → Fin 2) := Measure.pi (fun _ => ggLoaded)

local instance ggLoadedPairProbability : IsProbabilityMeasure ggLoadedPair := by
  unfold ggLoadedPair
  infer_instance

theorem ggLoadedAtom (b : Fin 2) :
    ggLoaded {b} = if b = 0 then ENNReal.ofReal (3/4) else ENNReal.ofReal (1/4) := by
  fin_cases b <;> simp [ggLoaded]

theorem ggLoadedPairIntegral (f : (Fin 2 → Fin 2) → ℝ) :
    ∫ x, f x ∂ggLoadedPair =
      9/16 * f ![0,0] + 3/16 * f ![0,1] + 3/16 * f ![1,0] + 1/16 * f ![1,1] := by
  classical
  have integ : Integrable f ggLoadedPair := Integrable.of_finite
  rw [integral_fintype integ]
  have enum : (Finset.univ : Finset (Fin 2 → Fin 2)) =
      {![0,0],![0,1],![1,0],![1,1]} := by decide
  simp only [enum,Finset.sum_insert,Finset.sum_singleton,Finset.mem_insert,Finset.mem_singleton,
    ggLoadedPair, Measure.pi_singleton, Fin.prod_univ_two, ggLoadedAtom, Matrix.cons_val_zero,
    Matrix.cons_val_one, ENNReal.toReal_mul,ENNReal.toReal_ofReal]
  have a : (![0,0] : Fin 2 → Fin 2) ≠ ![0,1] := by decide
  have b : (![0,0] : Fin 2 → Fin 2) ≠ ![1,0] := by decide
  have c : (![0,0] : Fin 2 → Fin 2) ≠ ![1,1] := by decide
  have d : (![0,1] : Fin 2 → Fin 2) ≠ ![1,0] := by decide
  have e : (![0,1] : Fin 2 → Fin 2) ≠ ![1,1] := by decide
  have g : (![1,0] : Fin 2 → Fin 2) ≠ ![1,1] := by decide
  norm_num [if_neg,Finset.sum_insert,a,b,c,d,e,g,ggLoadedPair,Measure.pi_singleton,Fin.prod_univ_two,
    ggLoadedAtom,measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal,smul_eq_mul]
  <;> ring

noncomputable def ggLoadedVector (b : Fin 2) : GgVector 1 :=
  fun _ => if b = 0 then 0 else 2

theorem ggRefuteAbsoluteCap (C : ℝ) : ¬ ggPrintedRVAt C := by
  intro H
  let y (ω : Fin 2 → Fin 2) := ggLoadedVector (ω 0)
  let draws (i : Fin 2) (ω : Fin 2 → Fin 2) := ggLoadedVector (ω i)
  have ymeas : Measurable y := measurable_of_countable y
  have ynorm : ∀ ω, ggEuclideanNorm (y ω) ≤ 2 := by
    intro ω
    by_cases h : ω 0 = 0 <;> norm_num [y,ggLoadedVector,ggEuclideanNorm,
      EuclideanSpace.norm_eq,Fin.sum_univ_one,h]
    rw [show (4:ℝ) = (2:ℝ)^2 by norm_num, Real.sqrt_sq_eq_abs]
    norm_num
  have I : iIndepFun draws ggLoadedPair :=
    iIndepFun_pi (X := fun _ => ggLoadedVector) (fun _ =>
      (measurable_of_countable _).aemeasurable)
  have identical (i : Fin 2) : IdentDistrib (draws i) y ggLoadedPair ggLoadedPair := by
    have preservation (j : Fin 2) :
        Measure.map (fun ω : Fin 2 → Fin 2 => ω j) ggLoadedPair = ggLoaded :=
      (measurePreserving_eval (fun _ : Fin 2 => ggLoaded) j).map_eq
    refine ⟨(measurable_of_countable _).aemeasurable,ymeas.aemeasurable,?_⟩
    change Measure.map (ggLoadedVector ∘ fun ω => ω i) ggLoadedPair =
      Measure.map (ggLoadedVector ∘ fun ω => ω 0) ggLoadedPair
    rw [← Measure.map_map (measurable_of_countable ggLoadedVector) (measurable_pi_apply i),preservation i,
      ← Measure.map_map (measurable_of_countable ggLoadedVector) (measurable_pi_apply 0),preservation 0]
  have covar : ggCovariance ggLoadedPair y 0 0 = 1 := by
    rw [ggCovariance,ggLoadedPairIntegral]
    norm_num [y,ggLoadedVector,ggOuter]
  have norm : ‖ggCovariance ggLoadedPair y‖ ≤ 1 := by rw [ggNormSingle,covar]; norm_num
  have claimed := H 1 2 (Fin 2 → Fin 2) ggLoadedPair y 2 draws (by norm_num)
    ymeas ynorm norm I identical
  have cap := claimed.trans (min_le_right _ _)
  rw [ggLoadedPairIntegral] at cap
  simp only [ggNormSingle, Matrix.sub_apply, covar] at cap
  norm_num [ggEmpirical, Fin.sum_univ_two, ggOuter, draws, ggLoadedVector] at cap

open scoped BigOperators ENNReal
open MeasureTheory

def ggSketchGood {n k : ℕ} (Z : Matrix (Fin k) (Fin n) ℝ)
    (P : GrMatrix n) (ε : ℝ) : Prop :=
  ∀ u v : Fin n,
    let sq := ∑ j : Fin k, ((Z.mulVec (grVertexDifference u v)) j)^2
    (1-ε)*grResistance P u v ≤ sq ∧ sq ≤ (1+ε)*grResistance P u v

structure GgSketchOutput (n : ℕ) where
  rows : ℕ
  result : PMF (Matrix (Fin rows) (Fin n) ℝ)
  computeCost : ℕ

def ggPrintedResistanceSketch : Prop :=
  ∃ algorithm : ∀ n, GrGraph n → ℝ → GgSketchOutput n,
  ∃ C : ℝ, 0 < C ∧ ∃ p n₀ : ℕ,
    ∀ (n : ℕ) (G : GrGraph n) (P : GrMatrix n) (wmin wmax ε : ℝ),
      0 < ε → grGraphConnected G → grMoorePenrose (grLaplacian G) P →
      grMinConductance G wmin → grMaxConductance G wmax →
      let out := algorithm n G ε
      let r := wmax/wmin
      (out.rows : ℝ) = 24*Real.log n/ε^2 ∧
      (ENNReal.ofReal (1-1/(n:ℝ))) ≤ out.result.toOuterMeasure {Z | ggSketchGood Z P ε} ∧
      (n₀ ≤ n → (out.computeCost : ℝ) ≤
        C*((grEdges G).card*Real.log r/ε^2) * (1+Real.log (n:ℝ))^p)

theorem ggRefuteExactSketchRows : ¬ ggPrintedResistanceSketch := by
  rintro ⟨algorithm,C,hC,p,n₀,h⟩
  have min1 : grMinConductance grUnitEdge 1 := by
    refine ⟨by norm_num,?_,0,1,by norm_num [grUnitEdge]⟩
    intro u v huv
    change (0:ℝ) < (if u = v then 0 else 1) at huv
    change (1:ℝ) ≤ (if u = v then 0 else 1)
    by_cases eq : u = v
    · simp [eq] at huv
    · simp [eq]
  let e := Real.sqrt (48*Real.log 2/49)
  have log2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have es : 0 < 48*Real.log 2/49 := by positivity
  have ep : 0 < e := Real.sqrt_pos.2 es
  have er : e^2 = 48*Real.log 2/49 := Real.sq_sqrt es.le
  have claim := h 2 grUnitEdge grUnitEdgePinv 1 1 e ep grUnitEdgeConnected
    grUnitEdgePinvCorrect min1 grUnitEdgeMaximum
  have rows := claim.1
  change (((algorithm 2 grUnitEdge e).rows : ℕ) : ℝ) = 24*Real.log 2/e^2 at rows
  rw [er] at rows
  have eq : (24*Real.log (2:ℝ))/(48*Real.log 2/49) = (49:ℝ)/2 := by
    field_simp [log2.ne']
    <;> ring
  rw [eq] at rows
  have half : ((algorithm 2 grUnitEdge e).rows:ℝ)*2 = 49 := by linarith
  have even : (algorithm 2 grUnitEdge e).rows*2 = 49 := by exact_mod_cast half
  omega

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable def ggWeightedIncidence {n : ℕ} (G : GrGraph n)
    (orientation : GrActualEdge G → Bool) : Matrix (GrActualEdge G) (Fin n) ℝ :=
  fun e v =>
    let u₁ := if orientation e then e.val.1 else e.val.2
    let u₂ := if orientation e then e.val.2 else e.val.1
    Real.sqrt (grTrueWeight G e.val) *
      ((if v = u₂ then 1 else 0) - (if v = u₁ then 1 else 0))

noncomputable def ggProjection {n : ℕ} {E : Type} [Fintype E]
    (F : Matrix E (Fin n) ℝ) (P : GrMatrix n) : Matrix E E ℝ :=
  F * P * F.transpose

def ggSymmSpectralPinv {n : ℕ} (L P : GrMatrix n) : Prop :=
  P.transpose = P ∧ L * P * L = L ∧ P * L * P = P

theorem ggGramKer {n : ℕ} {E : Type} [Fintype E] (F : Matrix E (Fin n) ℝ)
    (x : Fin n → ℝ) (zero : (F.transpose * F).mulVec x = 0) :
    F.mulVec x = 0 := by
  classical
  have eq : dotProduct (F.mulVec x) (F.mulVec x) =
      dotProduct x ((F.transpose * F).mulVec x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x F.transpose,
      Matrix.vecMul_transpose]
  rw [zero,dotProduct_zero] at eq
  rw [dotProduct] at eq
  funext e
  have nonneg (j : E) : 0 ≤ (F.mulVec x j)*(F.mulVec x j) := mul_self_nonneg _
  have bound : (F.mulVec x e)*(F.mulVec x e) ≤ 0 := eq ▸
    (Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ e))
  change F.mulVec x e = 0
  nlinarith [sq_nonneg (F.mulVec x e)]

theorem ggProjectionSymm {n : ℕ} {E : Type} [Fintype E]
    (F : Matrix E (Fin n) ℝ) (P : GrMatrix n) (sym : P.transpose = P) :
    (ggProjection F P).transpose = ggProjection F P := by
  simp [ggProjection,Matrix.transpose_mul,Matrix.mul_assoc,sym]

theorem ggProjectionSquare {n : ℕ} {E : Type} [Fintype E]
    (F : Matrix E (Fin n) ℝ) (P : GrMatrix n)
    (hp : ggSymmSpectralPinv (F.transpose * F) P) :
    ggProjection F P * ggProjection F P = ggProjection F P := by
  unfold ggProjection
  calc
    _ = F * (P * (F.transpose * F) * P) * F.transpose := by simp [Matrix.mul_assoc]
    _ = _ := by rw [hp.2.2]

theorem ggProjectionFix {n : ℕ} {E : Type} [Fintype E]
    (F : Matrix E (Fin n) ℝ) (P : GrMatrix n)
    (hp : ggSymmSpectralPinv (F.transpose * F) P) (x : Fin n → ℝ) :
    (ggProjection F P).mulVec (F.mulVec x) = F.mulVec x := by
  classical
  let L := F.transpose * F
  let d := (P * L).mulVec x - x
  have hg : (F.transpose * F).mulVec d = 0 := by
    change L.mulVec ((P * L).mulVec x - x) = 0
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,← Matrix.mul_assoc, hp.2.1,sub_self]
  have fix := ggGramKer F d hg
  change F.mulVec ((P * L).mulVec x - x) = 0 at fix
  rw [Matrix.mulVec_sub,sub_eq_zero] at fix
  simp only [ggProjection,Matrix.mulVec_mulVec]
  simpa [L,Matrix.mul_assoc,Matrix.mulVec_mulVec] using fix

theorem ggProjectionRange {n : ℕ} {E : Type} [Fintype E]
    (F : Matrix E (Fin n) ℝ) (P : GrMatrix n)
    (hp : ggSymmSpectralPinv (F.transpose * F) P) :
    Set.range (ggProjection F P).mulVec = Set.range F.mulVec := by
  ext u
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(P * F.transpose).mulVec x,by simp [ggProjection,Matrix.mulVec_mulVec,Matrix.mul_assoc]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨F.mulVec x,ggProjectionFix F P hp x⟩

theorem ggProjectionDiagonal {E : Type} [Fintype E] (Q : Matrix E E ℝ)
    (sym : Q.transpose = Q) (idem : Q*Q = Q) (e : E) :
    Q e e = ∑ f, (Q f e)^2 := by
  classical
  have eq (f : E) : Q e f = Q f e := by
    exact (congrFun (congrFun sym e) f).symm
  calc
    _ = (Q * Q) e e := by rw [idem]
    _ = _ := by simp [Matrix.mul_apply,eq,pow_two]

noncomputable def ggWeightedProjection {n : ℕ} (G : GrGraph n)
    (orientation : GrActualEdge G → Bool) (P : GrMatrix n) :=
  ggProjection (ggWeightedIncidence G orientation) P

open scoped BigOperators
open Matrix

theorem ggWeightedIncidenceAction {n : ℕ} (G : GrGraph n)
    (orientation : GrActualEdge G → Bool) (x : Fin n → ℝ) (e : GrActualEdge G) :
    (ggWeightedIncidence G orientation).mulVec x e =
      Real.sqrt (grTrueWeight G e.val) *
        (x (if orientation e then e.val.2 else e.val.1) -
         x (if orientation e then e.val.1 else e.val.2)) := by
  classical
  unfold Matrix.mulVec dotProduct ggWeightedIncidence
  simp only [mul_assoc,sub_mul,ite_mul,one_mul,zero_mul]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

theorem ggWeightedIncidenceKernel {n : ℕ} (G : GrGraph n) (connected : grGraphConnected G)
    (orientation : GrActualEdge G → Bool) (x : Fin n → ℝ) :
    (ggWeightedIncidence G orientation).mulVec x = 0 ↔ ∀ u v, x u = x v := by
  classical
  constructor
  · intro h u v
    have oriented (e : GrActualEdge G) : x e.val.1 = x e.val.2 := by
      have edge : e.val.1 < e.val.2 ∧ 0 < G.weight e.val.1 e.val.2 := by
        simpa [grEdges] using e.property
      have p : 0 < Real.sqrt (grTrueWeight G e.val) := Real.sqrt_pos.2 edge.2
      have atE := congrFun h e
      rw [ggWeightedIncidenceAction] at atE
      change Real.sqrt (grTrueWeight G e.val) * _ = 0 at atE
      have equal := sub_eq_zero.mp ((mul_eq_zero.mp atE).resolve_left p.ne')
      cases h : orientation e
      · simpa [h] using equal
      · simpa [h] using equal.symm
    have adjacent (a b : Fin n) (hab : 0 < G.weight a b) : x a = x b := by
      rcases lt_trichotomy a b with hl | eq | hg
      · exact oriented ⟨(a,b), by simp [grEdges,hl,hab]⟩
      · subst b
        rfl
      · have hab' : 0 < G.weight b a := by rwa [G.symmetric]
        exact (oriented ⟨(b,a),by simp [grEdges,hg,hab']⟩).symm
    induction connected.2 u v with
    | refl => rfl
    | tail path edge ih => exact ih.trans (adjacent _ _ edge)
  · intro h
    funext e
    rw [ggWeightedIncidenceAction, h (if orientation e then e.val.2 else e.val.1)
      (if orientation e then e.val.1 else e.val.2),sub_self,mul_zero]
    rfl

theorem ggWeightedIncidenceRank {n : ℕ} (G : GrGraph n) (connected : grGraphConnected G)
    (orientation : GrActualEdge G → Bool) :
    (ggWeightedIncidence G orientation).rank = n-1 := by
  classical
  let F := ggWeightedIncidence G orientation
  change F.rank = n-1
  let v₀ : Fin n := ⟨0,connected.1⟩
  let c : ℝ →ₗ[ℝ] (Fin n → ℝ) := LinearMap.toSpanSingleton ℝ (Fin n → ℝ) (fun _ => 1)
  have inj : Function.Injective c := by
    intro a b h
    simpa [c,LinearMap.toSpanSingleton_apply] using congrFun h v₀
  have ker : LinearMap.ker F.mulVecLin = LinearMap.range c := by
    ext x
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,ggWeightedIncidenceKernel G connected orientation,
      LinearMap.mem_range]
    constructor
    · intro const
      refine ⟨x v₀,?_⟩
      ext i
      simpa [c,LinearMap.toSpanSingleton_apply] using const v₀ i
    · rintro ⟨a,rfl⟩
      intro i j
      simp [c,LinearMap.toSpanSingleton_apply]
  have corank : Module.finrank ℝ (LinearMap.ker F.mulVecLin) = 1 := by
    rw [ker,← LinearEquiv.finrank_eq (LinearEquiv.ofInjective c inj),Module.finrank_self]
  have dim := F.mulVecLin.finrank_range_add_finrank_ker
  rw [corank, Module.finrank_pi, Fintype.card_fin] at dim
  change F.rank + 1 = n at dim
  omega
theorem ggProjectionEigenvalues {E : Type} [Fintype E] [DecidableEq E]
    (Q : Matrix E E ℝ) (sym : Q.IsHermitian) (idem : Q*Q = Q) :
    ∀ i, sym.eigenvalues i = 0 ∨ sym.eigenvalues i = 1 := by
  intro i
  let v : E → ℝ := ⇑(sym.eigenvectorBasis i)
  let evValue := sym.eigenvalues i
  have eq : Q.mulVec v = evValue • v := sym.mulVec_eigenvectorBasis i
  have h : Q.mulVec (Q.mulVec v) = Q.mulVec v := by rw [Matrix.mulVec_mulVec,idem]
  have aux : (evValue * evValue) • v = evValue • v := by
    calc
      _ = Q.mulVec (Q.mulVec v) := by rw [eq, Matrix.mulVec_smul,eq,smul_smul]
      _ = Q.mulVec v := h
      _ = _ := eq
  have vecNZ : v ≠ 0 := by
    intro h
    apply (sym.eigenvectorBasis.toBasis.ne_zero i)
    apply WithLp.ofLp_injective
    exact h
  have scalar : evValue*evValue-evValue = 0 := by
    have zero : (evValue*evValue-evValue) • v = 0 := by rw [sub_smul,aux,sub_self]
    exact (smul_eq_zero.mp zero).resolve_right vecNZ
  have factors : evValue*(evValue-1) = 0 := by nlinarith
  rcases mul_eq_zero.mp factors with z | o
  · exact Or.inl z
  · exact Or.inr (by linarith)

theorem ggProjectionMultiplicity {E : Type} [Fintype E] [DecidableEq E]
    (Q : Matrix E E ℝ) (sym : Q.IsHermitian) (idem : Q*Q = Q) :
    letI := Classical.decEq ℝ
    Fintype.card {e // sym.eigenvalues e = 1} = Q.rank ∧
      Fintype.card {e // sym.eigenvalues e = 0} = Fintype.card E - Q.rank := by
  classical
  have ev := ggProjectionEigenvalues Q sym idem
  let winner : {e // sym.eigenvalues e = 1} ≃ {e // sym.eigenvalues e ≠ 0} :=
    { toFun := fun i => ⟨i,by rw [i.property]; norm_num⟩
      invFun := fun i => ⟨i,(ev i).resolve_left i.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  have rank := sym.rank_eq_card_non_zero_eigs
  constructor
  · exact (Fintype.card_congr winner).trans rank.symm
  · have evNeg (e : E) : sym.eigenvalues e = 0 ↔ ¬(sym.eigenvalues e ≠ 0) :=
      not_not.symm
    have evEq : {e // sym.eigenvalues e = 0} ≃ {e // ¬(sym.eigenvalues e ≠ 0)} :=
      Equiv.subtypeEquivRight evNeg
    exact (Fintype.card_congr evEq).trans ((Fintype.card_subtype_compl _).trans (by rw [rank]))

theorem ggProjectionRank {n : ℕ} (G : GrGraph n)
    (connected : grGraphConnected G) (orientation : GrActualEdge G → Bool)
    (P : GrMatrix n)
    (hp : let F := ggWeightedIncidence G orientation; ggSymmSpectralPinv (F.transpose*F) P) :
    (ggWeightedProjection G orientation P).rank = n-1 := by
  classical
  let F := ggWeightedIncidence G orientation
  let Q := ggProjection F P
  have ranges : LinearMap.range Q.mulVecLin = LinearMap.range F.mulVecLin := by
    ext v
    change v ∈ Set.range Q.mulVec ↔ v ∈ Set.range F.mulVec
    rw [ggProjectionRange F P hp]
  change Q.rank = _
  rw [Matrix.rank, ranges, ← Matrix.rank, ggWeightedIncidenceRank G connected orientation]

def ggPrintedProjectionMatrix : Prop :=
  ∀ (n : ℕ) (G : GrGraph n) (orientation : GrActualEdge G → Bool) (P : GrMatrix n),
    grGraphConnected G →
    let F := ggWeightedIncidence G orientation
    (ggSymmSpectralPinv (F.transpose*F) P ∧ grMoorePenrose (F.transpose*F) P) →
    let Q := ggWeightedProjection G orientation P
    Q*Q = Q ∧ Set.range Q.mulVec = Set.range F.mulVec ∧
    (∃ h : Q.IsHermitian, letI := Classical.decEq ℝ
      (∀ e, h.eigenvalues e = 0 ∨ h.eigenvalues e = 1) ∧
      Fintype.card {e // h.eigenvalues e = 1} = n-1 ∧
      Fintype.card {e // h.eigenvalues e = 0} = Fintype.card (GrActualEdge G) + 1 - n) ∧
    ∀ e, Q e e = ∑ f, (Q f e)^2

theorem ggProvePrintedProjectionMatrix : ggPrintedProjectionMatrix := by
  classical
  intro n G orientation P connected F pinv Q
  have sym : Q.transpose = Q := ggProjectionSymm F P pinv.1.1
  have herm : Q.IsHermitian := by
    simpa [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using sym
  have idem : Q*Q = Q := ggProjectionSquare F P pinv.1
  have range : Set.range Q.mulVec = Set.range F.mulVec := ggProjectionRange F P pinv.1
  have rank : Q.rank = n-1 := ggProjectionRank G connected orientation P pinv.1
  have ⟨ones,zeros⟩ := ggProjectionMultiplicity Q herm idem
  refine ⟨idem,range,⟨herm,ggProjectionEigenvalues Q herm idem,?_,?_⟩,ggProjectionDiagonal Q sym idem⟩
  · exact ones.trans rank
  · rw [zeros,rank]
    have := connected.1
    omega

open scoped RealInnerProductSpace

theorem ggQuadraticDot {n : ℕ} (M : GrMatrix n) (x : Fin n → ℝ) :
    grQuadratic M x = dotProduct x (M.mulVec x) := by
  unfold grQuadratic dotProduct Matrix.mulVec
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, x i * M i j * x j) = x i * (∑ j, M i j * x j)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ggGramForm {n : ℕ} {E : Type} [Fintype E]
    (F : Matrix E (Fin n) ℝ) (S : Matrix E E ℝ) (x : Fin n → ℝ) :
    grQuadratic (F.transpose * S * F) x = dotProduct (F.mulVec x) (S.mulVec (F.mulVec x)) := by
  rw [ggQuadraticDot, Matrix.mul_assoc,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x F.transpose,Matrix.vecMul_transpose]

theorem ggGramIdentityForm {n : ℕ} {E : Type} [Fintype E]
    (F : Matrix E (Fin n) ℝ) (x : Fin n → ℝ) :
    grQuadratic (F.transpose * F) x = dotProduct (F.mulVec x) (F.mulVec x) := by
  rw [ggQuadraticDot,← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x F.transpose,
    Matrix.vecMul_transpose]

theorem ggProjectionOperatorQuadratic {E : Type} [Fintype E]
    (Q S : Matrix E E ℝ) (sym : Q.transpose = Q) (y : E → ℝ) (fix : Q.mulVec y = y) :
    dotProduct y ((Q*S*Q - Q*Q).mulVec y) = dotProduct y (S.mulVec y) - dotProduct y y := by
  have row : y ᵥ* Q = y := calc
    _ = y ᵥ* Q.transpose := by rw [sym]
    _ = Q.mulVec y := Matrix.vecMul_transpose Q y
    _ = y := fix
  rw [Matrix.sub_mulVec, dotProduct_sub]
  simp only [Matrix.mul_assoc,← Matrix.mulVec_mulVec,fix,Matrix.dotProduct_mulVec y Q,row]

theorem ggMatrixPerturbationEnergy {E : Type} [Fintype E] [DecidableEq E]
    (T : Matrix E E ℝ) (y : E → ℝ) (ε : ℝ) (approx : ‖T‖ ≤ ε) :
    |dotProduct y (T.mulVec y)| ≤ ε * dotProduct y y := by
  let v : EuclideanSpace ℝ E := WithLp.toLp 2 y
  let out : EuclideanSpace ℝ E := WithLp.toLp 2 (T.mulVec y)
  have inner : ⟪v,out⟫ = dotProduct y (T.mulVec y) := by
    change ⟪(WithLp.toLp 2 y : EuclideanSpace ℝ E),WithLp.toLp 2 (T.mulVec y)⟫ = _
    rw [EuclideanSpace.inner_toLp_toLp]
    simp [dotProduct_comm]
  have norm : ‖out‖ ≤ ‖T‖ * ‖v‖ := T.l2_opNorm_mulVec v
  have scale : ‖v‖^2 = dotProduct y y := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [v,dotProduct,pow_two]
  calc
    _ = |⟪v,out⟫| := by rw [inner]
    _ ≤ ‖v‖ * ‖out‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖T‖ * ‖v‖) := mul_le_mul_of_nonneg_left norm (norm_nonneg _)
    _ = ‖T‖*‖v‖^2 := by ring
    _ ≤ ε * dotProduct y y := by rw [scale]; exact mul_le_mul_of_nonneg_right approx (by rw [← scale]; positivity)

theorem ggProjectionFormBound {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (F : Matrix E (Fin n) ℝ) (P : GrMatrix n)
    (hp : ggSymmSpectralPinv (F.transpose*F) P)
    (S : Matrix E E ℝ) (ε : ℝ)
    (approx : ‖ggProjection F P * S * ggProjection F P - ggProjection F P * ggProjection F P‖ ≤ ε) :
    ∀ x,
      (1-ε) * grQuadratic (F.transpose*F) x ≤ grQuadratic (F.transpose*S*F) x ∧
      grQuadratic (F.transpose*S*F) x ≤ (1+ε) * grQuadratic (F.transpose*F) x := by
  intro x
  have h := ggMatrixPerturbationEnergy _ (F.mulVec x) ε approx
  rw [ggProjectionOperatorQuadratic _ _ (ggProjectionSymm F P hp.1) _
    (ggProjectionFix F P hp x),abs_le] at h
  rw [ggGramIdentityForm,ggGramForm]
  constructor <;> linarith [h.1,h.2]

def ggPrintedSpectralReweight : Prop :=
  ∀ (n : ℕ) (G : GrGraph n) (orientation : GrActualEdge G → Bool) (P : GrMatrix n)
    (s : GrActualEdge G → ℝ) (ε : ℝ),
    grGraphConnected G →
    let F := ggWeightedIncidence G orientation
    (ggSymmSpectralPinv (F.transpose*F) P ∧ grMoorePenrose (F.transpose*F) P) →
    (∀ e, 0 ≤ s e) →
    let S := Matrix.diagonal s
    let Q := ggProjection F P
    ‖Q*S*Q-Q*Q‖ ≤ ε →
    ∀ x,
      (1-ε) * grQuadratic (F.transpose*F) x ≤ grQuadratic (F.transpose*S*F) x ∧
      grQuadratic (F.transpose*S*F) x ≤ (1+ε) * grQuadratic (F.transpose*F) x

theorem ggProveSpectralReweight : ggPrintedSpectralReweight := by
  intro n G orientation P s ε connected F pinv hs S Q approx
  exact ggProjectionFormBound _ _ pinv.1 _ _ approx


open scoped BigOperators

def grDoubledEnergy {n : ℕ} (G : GrGraph n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, G.weight i j * (x i - x j)^2

lemma grLaplacianEntry {n : ℕ} (G : GrGraph n) (i j : Fin n) :
    grLaplacian G i j = (if i = j then ∑ v, G.weight i v else 0) - G.weight i j := by
  by_cases h : i=j
  · subst j
    simp [grLaplacian,G.zeroLoop]
  · simp [grLaplacian,h]

lemma grQuadraticExpand {n : ℕ} (G : GrGraph n) (x : Fin n → ℝ) :
    grQuadratic (grLaplacian G) x =
      (∑ i, ∑ j, G.weight i j * x i^2) -
      (∑ i, ∑ j, G.weight i j * x i * x j) := by
  simp only [grQuadratic,grLaplacianEntry,mul_sub,sub_mul,Finset.sum_sub_distrib,mul_ite,zero_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i]
    · simp only [ite_true]
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    · intro j hj hji
      simp [Ne.symm hji]
    · simp
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring

lemma grQuadraticDoubled {n : ℕ} (G : GrGraph n) (x : Fin n → ℝ) :
    grQuadratic (grLaplacian G) x = grDoubledEnergy G x / 2 := by
  rw [grQuadraticExpand]
  have hswap : (∑ i, ∑ j, G.weight i j * x j^2) =
      ∑ i, ∑ j, G.weight i j * x i^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [G.symmetric j i]
  have hterm (i j : Fin n) :
      G.weight i j * (x i-x j)^2 =
      G.weight i j * x i^2 - 2*(G.weight i j*x i*x j) + G.weight i j*x j^2 := by ring
  simp only [grDoubledEnergy,hterm,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hswap]
  ring

def grPrintedNonnegativeEnergy : Prop :=
  ∀ n (G : GrGraph n) (x : Fin n → ℝ),
    grQuadratic (grLaplacian G) x = grDoubledEnergy G x / 2 ∧
    0 ≤ grQuadratic (grLaplacian G) x

theorem grProvePrintedNonnegativeEnergy : grPrintedNonnegativeEnergy := by
  intro n G x
  rw [grQuadraticDoubled]
  refine ⟨rfl,div_nonneg ?_ (by norm_num)⟩
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (G.nonnegative i j) (sq_nonneg (x i-x j))

def grPrintedZeroEnergy : Prop :=
  ∀ n (G : GrGraph n), grGraphConnected G →
    ∀ x : Fin n → ℝ, grQuadratic (grLaplacian G) x = 0 ↔ ∀ i j, x i = x j

theorem grProvePrintedZeroEnergy : grPrintedZeroEnergy := by
  intro n G hconn x
  rw [grQuadraticDoubled]
  have nn (i j : Fin n) : 0 ≤ G.weight i j * (x i-x j)^2 :=
    mul_nonneg (G.nonnegative i j) (sq_nonneg _)
  constructor
  · intro h i j
    have hsum : grDoubledEnergy G x = 0 := by linarith
    have hlocal {u v} (h : 0<G.weight u v) : x u = x v := by
      have hinner := Finset.sum_eq_zero_iff_of_nonneg
        (fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg (fun j _ => nn i j)) |>.mp hsum
      have hout := Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_ : j ∈ Finset.univ) => nn u j) |>.mp (hinner u (Finset.mem_univ _)) v (Finset.mem_univ _)
      rcases mul_eq_zero.mp hout with hw|hx
      · exact (h.ne' hw).elim
      · have hd : x u - x v = 0 := by nlinarith [hx]
        exact sub_eq_zero.mp hd
    induction hconn.2 i j with
    | refl => rfl
    | tail _ edge ih => exact ih.trans (hlocal edge)
  · intro h
    have z : grDoubledEnergy G x = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      rw [h i j]
      ring
    rw [z,zero_div]


noncomputable def grWalkLaplacian {n : ℕ} (G : GrGraph n) : GrMatrix n :=
  fun u v => grLaplacian G u v / ∑ i, G.weight u i

def grSpectrumWitness {n : ℕ} (M : GrMatrix n) (eigenvalue : Fin n → ℝ) : Prop :=
  Monotone eigenvalue ∧ ∃ eigen : Fin n → Fin n → ℝ,
    (∀ i, eigen i ≠ 0 ∧ M.mulVec (eigen i) = eigenvalue i • eigen i) ∧
      ∀ i j, i ≠ j → dotProduct (eigen i) (eigen j) = 0

def grPrintedWalkSpectrum : Prop :=
  ∀ n (G H : GrGraph n) (ε : ℝ),
    grGraphConnected G → grGraphConnected H → 0 < ε → ε < 1 →
    (∀ i j, H.weight i j > 0 → G.weight i j > 0) →
    (∀ x, (1-ε) * grQuadratic (grLaplacian G) x ≤ grQuadratic (grLaplacian H) x ∧
       grQuadratic (grLaplacian H) x ≤ (1+ε) * grQuadratic (grLaplacian G) x) →
    ∀ eigenvalue μ, grSpectrumWitness (grWalkLaplacian G) eigenvalue → grSpectrumWitness (grWalkLaplacian H) μ →
      ∀ i, (1-ε)*eigenvalue i ≤ μ i ∧ μ i ≤ (1+ε)*eigenvalue i

def grClusterPair4 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : GrGraph 4 where
  weight i j := if i=j then 0 else if i.val / 2 = j.val / 2 then a else b
  symmetric i j := by
    by_cases h : i=j
    · subst j; rfl
    · by_cases h' : i.val / 2 = j.val / 2
      · rw [if_neg h,if_neg (Ne.symm h),if_pos h',if_pos h'.symm]
      · rw [if_neg h,if_neg (Ne.symm h),if_neg h',if_neg (Ne.symm h')]
  zeroLoop i := by simp
  nonnegative i j := by positivity

lemma grClusterPairConnected (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    grGraphConnected (grClusterPair4 a b ha hb) := by
  refine ⟨by decide,?_⟩
  intro i j
  by_cases h : i=j
  · subst j
    exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    change 0 < if i=j then 0 else if i.val / 2 = j.val / 2 then a else b
    rw [if_neg h]
    split <;> assumption

def grClusterPairBasis (i j : Fin 4) : ℝ :=
  if i = 0 then 1 else if i = 1 then (if j.val < 2 then 1 else -1) else
    if i = 2 then (if j = 0 then 1 else if j=1 then -1 else 0) else
      (if j = 2 then 1 else if j=3 then -1 else 0)

noncomputable def grClusterPairEigenvalues (a b : ℝ) (i : Fin 4) : ℝ :=
  if i=0 then 0 else if i=1 then 4*b/(a+2*b) else 2*(a+b)/(a+2*b)

lemma grClusterPairSpectrum (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : b ≤ a) :
    grSpectrumWitness (grWalkLaplacian (grClusterPair4 a b ha hb)) (grClusterPairEigenvalues a b) := by
  have hd : 0 < a+2*b := by positivity
  have hle : 4*b/(a+2*b) ≤ 2*(a+b)/(a+2*b) :=
    (div_le_div_iff_of_pos_right hd).mpr (by linarith)
  refine ⟨?_, grClusterPairBasis, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals try (exfalso; exact (by decide : ¬ ((‹Fin 4› : Fin 4) ≤ ‹Fin 4›)) hij)
    all_goals try exact le_rfl
    all_goals try exact hle
    all_goals norm_num [grClusterPairEigenvalues] at hij
    all_goals norm_num [grClusterPairEigenvalues]
    all_goals first | exact hle | positivity
  · intro i
    constructor
    · intro hz
      fin_cases i
      · have h := congrFun hz 0; norm_num [grClusterPairBasis] at h
      · have h := congrFun hz 0; norm_num [grClusterPairBasis] at h
      · have h := congrFun hz 0; norm_num [grClusterPairBasis] at h
      · have h := congrFun hz 2; norm_num [grClusterPairBasis] at h
    · funext j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mulVec, dotProduct, grWalkLaplacian, grLaplacian, grClusterPair4,
          grClusterPairBasis, grClusterPairEigenvalues, Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul] <;>
        field_simp <;> ring
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;>
      norm_num [grClusterPairBasis, dotProduct, Fin.sum_univ_succ]

theorem grRefutePrintedWalkSpectrum : ¬ grPrintedWalkSpectrum := by
  intro h
  let G := grClusterPair4 4 1 (by norm_num) (by norm_num)
  let H := grClusterPair4 6 (1/2) (by norm_num) (by norm_num)
  have hG : grGraphConnected G := grClusterPairConnected _ _ _ _
  have hH : grGraphConnected H := grClusterPairConnected _ _ _ _
  have hsub : ∀ i j, 0 < H.weight i j → 0 < G.weight i j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [H,grClusterPair4] at hij <;> norm_num [G,grClusterPair4]
  have hratio : ∀ i j, 1/2 * G.weight i j ≤ H.weight i j ∧
      H.weight i j ≤ 3/2 * G.weight i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [G,H,grClusterPair4]
  have approx : ∀ x, (1-(1/2:ℝ))*grQuadratic (grLaplacian G) x ≤ grQuadratic (grLaplacian H) x ∧
      grQuadratic (grLaplacian H) x ≤ (1+(1/2:ℝ))*grQuadratic (grLaplacian G) x := by
    intro x
    rw [grQuadraticDoubled,grQuadraticDoubled]
    have lower : (1/2:ℝ)*grDoubledEnergy G x ≤ grDoubledEnergy H x := by
      simp only [grDoubledEnergy,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hratio i j).1 (sq_nonneg _)
    have upper : grDoubledEnergy H x ≤ (3/2:ℝ)*grDoubledEnergy G x := by
      simp only [grDoubledEnergy,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hratio i j).2 (sq_nonneg _)
    exact ⟨by linarith,by linarith⟩
  have hbad := (h 4 G H (1/2) hG hH (by norm_num) (by norm_num) hsub approx
     _ _ (grClusterPairSpectrum 4 1 (by norm_num) (by norm_num) (by norm_num))
     (grClusterPairSpectrum 6 (1/2) (by norm_num) (by norm_num) (by norm_num)) 1).1
  norm_num [grClusterPairEigenvalues] at hbad

def grPrintedSparsification : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ (n : ℕ) (G : GrGraph n) (P : GrMatrix n)
    (ε : ℝ) (q : ℕ),
    N ≤ n → grGraphConnected G → grMoorePenrose (grLaplacian G) P →
    0 < q → 1 / Real.sqrt (n : ℝ) < ε → ε ≤ 1 →
    (q : ℝ) = 9 * C^2 * (n : ℝ) * Real.log (n : ℝ) / ε^2 →
    let probabilities := grDensity G (fun e => grResistance P e.1 e.2)
    (1/2 : ℝ) ≤ grSamplingProbability G (q := q) probabilities
      (fun draws => grDirectSpectral G (grReweight G probabilities draws) ε)

open scoped BigOperators

lemma grDrawMassEffect {A : Type} [Fintype A] [DecidableEq A] (q : ℕ) (p : A → ℝ)
    (total : ∑ x, p x = 1) (i : Fin q) (a : A) :
    (∑ draws : Fin q → A, if draws i = a then ∏ j, p (draws j) else 0) = p a := by
  classical
  let f (j : Fin q) (x : A) := if j=i then (if x=a then p x else 0) else p x
  calc
    _ = ∑ draws : Fin q → A, ∏ j, f j (draws j) := by
      apply Finset.sum_congr rfl
      intro draws hd
      by_cases h : draws i=a
      · rw [if_pos h]
        apply Finset.prod_congr rfl
        intro j hj
        by_cases hji : j=i
        · subst j; simp [f,h]
        · simp [f,hji]
      · rw [if_neg h]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,h])
    _ = ∏ j : Fin q, ∑ x : A, f j x := by
      simpa only [Fintype.piFinset_univ] using (Finset.sum_prod_piFinset (ι := Fin q) Finset.univ f)
    _ = p a := by
      rw [Finset.prod_eq_single i]
      · simp [f]
      · intro j hj hji
        simp [f,hji,total]
      · simp

lemma grMassOnEdges {n : ℕ} {G : GrGraph n} {p : GrEdge n → ℝ}
    (h : grSamplingDistribution G p) : ∑ e : GrActualEdge G, p e.val = 1 := by
  classical
  change (∑ e ∈ (grEdges G).attach, p e.val) = 1
  rw [Finset.sum_attach]
  exact h.2

def grPrintedUnbiasedSampling : Prop :=
  ∀ n (G : GrGraph n) (q : ℕ) (p : GrEdge n → ℝ), 0 < q →
    grSamplingDistribution G p →
    (∀ e ∈ grEdges G,
      (∑ draws : Fin q → GrActualEdge G, (∏ i, p (draws i).val)*grReweight G p draws e)
        = grTrueWeight G e) ∧
    ∀ x : Fin n → ℝ,
      (∑ draws : Fin q → GrActualEdge G,
        (∏ i, p (draws i).val) * grEdgeEnergy G (grReweight G p draws) x)
      = grEdgeEnergy G (grTrueWeight G) x

theorem grProvePrintedUnbiasedSampling : grPrintedUnbiasedSampling := by
  classical
  intro n G q p hq hp
  have hweight (e : GrEdge n) (he : e ∈ grEdges G) :
      (∑ draws : Fin q → GrActualEdge G, (∏ i, p (draws i).val)*grReweight G p draws e)
        = grTrueWeight G e := by
    have qpos : (0:ℝ) < q := by exact_mod_cast hq
    have pep := hp.1 e he
    let a : GrActualEdge G := ⟨e,he⟩
    let M (draws : Fin q → GrActualEdge G) := ∏ i, p (draws i).val
    let value := grTrueWeight G e / ((q : ℝ) * p e)
    calc
      _ = ∑ i : Fin q,
          (∑ draws : Fin q → GrActualEdge G, if draws i=a then M draws else 0) * value := by
        change (∑ draws : Fin q → GrActualEdge G, M draws *
          ∑ i : Fin q, if (draws i).val = e then value else 0) = _
        simp only [Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro ds hs
        by_cases h : ds i=a
        · have h' : (ds i).val=e := congrArg Subtype.val h
          simp only [if_pos h,if_pos h']
        · have h' : (ds i).val≠e := fun hh => h (Subtype.ext hh)
          simp [h,h']
      _ = ∑ _i : Fin q, p e * value := by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        exact grDrawMassEffect q (fun a : GrActualEdge G => p a.val) (grMassOnEdges hp) i a
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        dsimp [value]
        field_simp [qpos.ne',pep.ne']
  refine ⟨hweight,?_⟩
  intro x
  simp only [grEdgeEnergy,Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [←Finset.sum_mul,hweight e he]

noncomputable def grRayleigh {n : ℕ} (L : GrMatrix n) (x : Fin n → ℝ) : ℝ :=
  grQuadratic L x / ∑ i, (x i)^2

def grMinMaxValue {n : ℕ} (L : GrMatrix n) (k : ℕ) (value : ℝ) : Prop :=
  IsGreatest {r | ∃ (S : Submodule ℝ (Fin n → ℝ)), Module.finrank ℝ S = k ∧
    IsLeast {q | ∃ x : Fin n → ℝ, x ∈ S ∧ x ≠ 0 ∧ q = grRayleigh L x} r} value

def grPrintedLaplacianSpectrum : Prop :=
  ∀ n (G H : GrGraph n) (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
    (∀ x, (1-ε) * grQuadratic (grLaplacian G) x ≤ grQuadratic (grLaplacian H) x ∧
       grQuadratic (grLaplacian H) x ≤ (1+ε) * grQuadratic (grLaplacian G) x) →
    ∀ (k : ℕ) (a b : ℝ), 1 ≤ k → k ≤ n →
      grMinMaxValue (grLaplacian G) k a → grMinMaxValue (grLaplacian H) k b →
      (∀ S : Submodule ℝ (Fin n → ℝ), Module.finrank ℝ S = k →
        ∃ r, IsLeast {q | ∃ x : Fin n → ℝ, x ∈ S ∧ x ≠ 0 ∧ q = grRayleigh (grLaplacian G) x} r) →
      (∀ S : Submodule ℝ (Fin n → ℝ), Module.finrank ℝ S = k →
        ∃ r, IsLeast {q | ∃ x : Fin n → ℝ, x ∈ S ∧ x ≠ 0 ∧ q = grRayleigh (grLaplacian H) x} r) →
      (1-ε)*a ≤ b ∧ b ≤ (1+ε)*a

lemma grRayleighComparison {n : ℕ} {A B : GrMatrix n} {ε : ℝ}
    (bound : ∀ x, (1-ε)*grQuadratic A x ≤ grQuadratic B x ∧
      grQuadratic B x ≤ (1+ε)*grQuadratic A x) (x : Fin n → ℝ) :
    (1-ε)*grRayleigh A x ≤ grRayleigh B x ∧ grRayleigh B x ≤ (1+ε)*grRayleigh A x := by
  dsimp [grRayleigh]
  rw [← mul_div_assoc,← mul_div_assoc]
  have nn : 0 ≤ ∑ i, (x i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  exact ⟨div_le_div_of_nonneg_right (bound x).1 nn, div_le_div_of_nonneg_right (bound x).2 nn⟩

theorem grProvePrintedLaplacianSpectrum : grPrintedLaplacianSpectrum := by
  intro n G H ε hε hε' hq k a b hk hk' ha hb allG allH
  obtain ⟨S,hs,hsa⟩ := ha.1
  obtain ⟨T,ht,htb⟩ := hb.1
  obtain ⟨z,hz⟩ := allH S hs
  obtain ⟨u,hu⟩ := allG T ht
  have hzexist : z ∈ {r | ∃ S : Submodule ℝ (Fin n → ℝ), Module.finrank ℝ S = k ∧
      IsLeast {q | ∃ x : Fin n → ℝ, x ∈ S ∧ x ≠ 0 ∧ q = grRayleigh (grLaplacian H) x} r} :=
    ⟨S,hs,hz⟩
  have huexist : u ∈ {r | ∃ S : Submodule ℝ (Fin n → ℝ), Module.finrank ℝ S = k ∧
      IsLeast {q | ∃ x : Fin n → ℝ, x ∈ S ∧ x ≠ 0 ∧ q = grRayleigh (grLaplacian G) x} r} :=
    ⟨T,ht,hu⟩
  obtain ⟨xz,hxzS,hxz0,hxz⟩ := hz.1
  obtain ⟨xu,hxuT,hxu0,hxu⟩ := hu.1
  constructor
  · calc
      (1-ε)*a ≤ (1-ε)*grRayleigh (grLaplacian G) xz :=
        mul_le_mul_of_nonneg_left (hsa.2 ⟨xz,hxzS,hxz0,rfl⟩) (by linarith)
      _ ≤ grRayleigh (grLaplacian H) xz := (grRayleighComparison hq xz).1
      _ = z := hxz.symm
      _ ≤ b := hb.2 hzexist
  · calc
      b ≤ grRayleigh (grLaplacian H) xu := htb.2 ⟨xu,hxuT,hxu0,rfl⟩
      _ ≤ (1+ε)*grRayleigh (grLaplacian G) xu := (grRayleighComparison hq xu).2
      _ = (1+ε)*u := by rw [hxu]
      _ ≤ (1+ε)*a := mul_le_mul_of_nonneg_left (ha.2 huexist) (by linarith)

def grPrintedPseudoinverseComparison : Prop :=
  ∀ n (G H : GrGraph n) (P Q : GrMatrix n) (ε : ℝ),
    grGraphConnected G → grGraphConnected H → 0 ≤ ε → ε < 1 →
    grMoorePenrose (grLaplacian G) P → grMoorePenrose (grLaplacian H) Q →
    (∀ x, (1-ε) * grQuadratic (grLaplacian G) x ≤ grQuadratic (grLaplacian H) x ∧
       grQuadratic (grLaplacian H) x ≤ (1+ε) * grQuadratic (grLaplacian G) x) →
    ∀ x, (1/(1+ε))*grQuadratic P x ≤ grQuadratic Q x ∧
      grQuadratic Q x ≤ (1/(1-ε))*grQuadratic P x

def grTreeSubset {n : ℕ} (G : GrGraph n) (T : Finset (GrEdge n)) : Prop :=
  T ⊆ grEdges G ∧ T.card + 1 = n ∧
    ∀ u v : Fin n, Relation.ReflTransGen (fun i j => (i,j) ∈ T ∨ (j,i) ∈ T) u v

def grRandomTreeLaw {n : ℕ} (G : GrGraph n) (law : Finset (GrEdge n) → ℝ) : Prop :=
  (∀ T, 0 ≤ law T ∧ (¬ grTreeSubset G T → law T=0)) ∧ ∑ T, law T = 1

def grPrintedTreeResistance : Prop :=
  ∀ n (G : GrGraph n) (P : GrMatrix n) (law : Finset (GrEdge n) → ℝ),
    grGraphConnected G → grMoorePenrose (grLaplacian G) P → grRandomTreeLaw G law →
    ∀ e ∈ grEdges G, grResistance P e.1 e.2 = ∑ T, if e ∈ T then law T else 0

noncomputable def grDoubleEdge : GrGraph 2 where
  weight i j := if i=j then 0 else 2
  symmetric i j := by by_cases h:i=j <;> simp [h,Ne.symm]
  zeroLoop i := by simp
  nonnegative i j := by split <;> norm_num

noncomputable def grDoublePinv : GrMatrix 2 :=
  fun u v => if u=v then 1/8 else -(1/8)

set_option maxHeartbeats 2000000 in
theorem grRefutePrintedTreeResistance : ¬ grPrintedTreeResistance := by
  classical
  intro h
  have connected : grGraphConnected grDoubleEdge := by
    refine ⟨by decide,?_⟩
    intro i j
    by_cases hij:i=j
    · subst j; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [grDoubleEdge,hij])
  have mp : grMoorePenrose (grLaplacian grDoubleEdge) grDoublePinv := by
    unfold grMoorePenrose
    refine ⟨?_,?_,?_,?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [grLaplacian,grDoubleEdge,grDoublePinv,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
  have mem : (0,1) ∈ grEdges grDoubleEdge := by
    change (0,1) ∈ Finset.univ.filter _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _,?_⟩
    change (0 : Fin 2) < 1 ∧ 0 < grDoubleEdge.weight 0 1
    exact ⟨by decide,by norm_num [grDoubleEdge]⟩
  let T : Finset (GrEdge 2) := {(0,1)}
  have ht : grTreeSubset grDoubleEdge T := by
    refine ⟨?_,by decide,?_⟩
    · intro e he
      rw [Finset.mem_singleton] at he
      simpa [he] using mem
    · intro u v
      fin_cases u <;> fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single (Or.inl (by decide))
      · exact Relation.ReflTransGen.single (Or.inr (by decide))
      · exact Relation.ReflTransGen.refl
  let law (S : Finset (GrEdge 2)) : ℝ := if S=T then 1 else 0
  have lawValid : grRandomTreeLaw grDoubleEdge law := by
    constructor
    · intro S
      by_cases hs : S=T
      · subst S
        simp [law,ht]
      · simp [law,hs]
    · simp [law]
  have actual := h 2 grDoubleEdge grDoublePinv law connected mp lawValid (0,1) mem
  have rhs : (∑ S : Finset (GrEdge 2), if (0,1) ∈ S then law S else 0) = 1 := by
    rw [Finset.sum_eq_single T]
    · simp [T,law]
    · intro S _ hst
      simp [law,hst]
    · simp
  rw [rhs] at actual
  norm_num [grResistance,grQuadratic,grDoublePinv,grVertexDifference,Fin.sum_univ_two] at actual



open scoped ENNReal

inductive GsEntryField where
  | row | column | value

inductive GsOperation where
  | add | sub | mul | div

inductive GsInstruction where
  | literal (dest : ℕ) (x : ℚ)
  | dimension (dest : ℕ)
  | nonzeros (dest : ℕ)
  | precision (dest : ℕ)
  | load (dest address : ℕ)
  | store (address src : ℕ)
  | inputEntry (dest address : ℕ) (field : GsEntryField)
  | inputVector (dest address : ℕ)
  | binop (dest lhs rhs : ℕ) (op : GsOperation)
  | sqrt (dest src : ℕ)
  | floor (dest src : ℕ)
  | branchLE (lhs rhs target : ℕ)
  | jump (target : ℕ)
  | coin (dest : ℕ)
  | output (address src : ℕ)
  | halt

abbrev GsProgram := List GsInstruction

structure GsState where
  pc : ℕ := 0
  memory : ℕ → ℝ := 0
  output : ℕ → ℝ := 0
  halted : Bool := false

noncomputable def gsEntryList {n : ℕ} (L : GrMatrix n) : List (ℕ × ℕ × ℝ) := by
  classical
  exact (List.finRange n).flatMap fun i => (List.finRange n).filterMap fun j =>
    if L i j = 0 then none else some (i.val, j.val, L i j)

def gsSelectEntry (entry : ℕ × ℕ × ℝ) : GsEntryField → ℝ
  | .row => entry.1
  | .column => entry.2.1
  | .value => entry.2.2

noncomputable def gsBinary (a b : ℝ) : GsOperation → ℝ
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => a / b

/-- Unit-cost sparse real RAM. One instruction reads at most one input word.
The entry list is the input representation, not a subroutine executed by the program. -/
noncomputable def gsStep {n : ℕ} (program : GsProgram)
    (entries : List (ℕ × ℕ × ℝ)) (y : Fin n → ℝ) (δ : ℝ)
    (s : GsState) (randomBit : Bool) : GsState := by
  classical
  let address (r : ℕ) := ⌊s.memory r⌋₊
  let advance := {s with pc := s.pc + 1}
  let write (dest : ℕ) (x : ℝ) := {advance with memory := Function.update s.memory dest x}
  exact if s.halted then s else
    match program[s.pc]? with
    | none => s
    | some (.literal dest x) => write dest x
    | some (.dimension dest) => write dest n
    | some (.nonzeros dest) => write dest entries.length
    | some (.precision dest) => write dest δ
    | some (.load dest src) => write dest (s.memory (address src))
    | some (.store dest src) => write (address dest) (s.memory src)
    | some (.inputEntry dest src field) =>
        write dest (gsSelectEntry (entries[address src]?.getD (0,0,0)) field)
    | some (.inputVector dest src) =>
        write dest (if h : address src < n then y ⟨address src,h⟩ else 0)
    | some (.binop dest lhs rhs op) => write dest (gsBinary (s.memory lhs) (s.memory rhs) op)
    | some (.sqrt dest src) => write dest (Real.sqrt (s.memory src))
    | some (.floor dest src) => write dest ⌊s.memory src⌋
    | some (.branchLE lhs rhs target) =>
        if s.memory lhs ≤ s.memory rhs then {s with pc := target} else advance
    | some (.jump target) => {s with pc := target}
    | some (.coin dest) => write dest (if randomBit then 1 else 0)
    | some (.output dest src) =>
        {advance with output := Function.update s.output (address dest) (s.memory src)}
    | some .halt => {s with halted := true}

noncomputable def gsRun {n : ℕ} (program : GsProgram)
    (entries : List (ℕ × ℕ × ℝ)) (y : Fin n → ℝ) (δ : ℝ)
    (bits : List Bool) : GsState :=
  bits.foldl (gsStep program entries y δ) {}

/-- ∑ₛ Pr(T>s), via uniform independent fair bits in each length-s trace. -/
noncomputable def gsExpectedCost {n : ℕ} (program : GsProgram)
    (entries : List (ℕ × ℕ × ℝ)) (y : Fin n → ℝ) (δ : ℝ) : ℝ≥0∞ :=
  ∑' s : ℕ, (↑(Finset.univ.filter (fun bits : Fin s → Bool =>
    (gsRun program entries y δ (List.ofFn bits)).halted = false)).card : ℝ≥0∞) / (2 : ℝ≥0∞)^s

noncomputable def gsAccurate {n : ℕ} (program : GsProgram) (L P : GrMatrix n)
    (y : Fin n → ℝ) (δ ε : ℝ) : Prop :=
  ∀ bits : List Bool,
    let out := gsRun program (gsEntryList L) y δ bits
    out.halted = true →
      grLNorm L (fun i => out.output i.val - P.mulVec y i) ≤ ε * grLNorm L (P.mulVec y)

open scoped ENNReal

noncomputable def gsEventAt {n : ℕ} (program : GsProgram)
    (L : GrMatrix n) (ε : ℝ) (accept : GsState → Prop) (s : ℕ) : ℝ≥0∞ := by
  classical
  let good := (Finset.univ : Finset (Fin s → Bool)).filter fun bits =>
    let state := gsRun program (gsEntryList L) (0 : Fin n → ℝ) ε (List.ofFn bits)
    state.halted = true ∧ accept state
  exact (good.card : ℝ≥0∞) / (2 : ℝ≥0∞)^s

noncomputable def gsEventProbability {n : ℕ} (program : GsProgram) (L : GrMatrix n)
    (ε : ℝ) (accept : GsState → Prop) : ℝ≥0∞ :=
  ⨆ s : ℕ, gsEventAt program L ε accept s

def gsHaltsBy {n : ℕ} (program : GsProgram) (L : GrMatrix n) (ε budget : ℝ) : Prop :=
  ∀ bits : List Bool, ⌈budget⌉₊ ≤ bits.length →
    (gsRun program (gsEntryList L) (0 : Fin n → ℝ) ε bits).halted = true

noncomputable def gsSketchOutput {n k : ℕ} (state : GsState) : Matrix (Fin k) (Fin n) ℝ :=
  fun row col => state.output (row.val*n+col.val)

def gsPrintedResistanceSketch : Prop :=
  ∃ (program : GsProgram) (C : ℝ) (p n₀ : ℕ), 0 < C ∧
    ∀ n (G : GrGraph n) (P : GrMatrix n) (wmin wmax ε : ℝ),
      0 < ε → grGraphConnected G → grMoorePenrose (grLaplacian G) P →
      grMinConductance G wmin → grMaxConductance G wmax →
      let r := wmax/wmin
      let k := ⌈24*Real.log n/ε^2⌉₊
      let L := grLaplacian G
      gsEventProbability program L ε (fun _ => True) = 1 ∧
      ENNReal.ofReal (1-1/(n:ℝ)) ≤ gsEventProbability program L ε (fun s =>
        ggSketchGood (gsSketchOutput (k := k) s) P ε) ∧
      (n₀ ≤ n → gsHaltsBy program L ε
        (C*((grEdges G).card*Real.log r/ε^2) * (grScaleLog n)^p))

def gsSubgraphOutput {n : ℕ} (state : GsState) (e : GrEdge n) : ℝ :=
  state.output (e.1.val*n+e.2.val)

def gsPrintedJointSparsifier : Prop :=
  ∃ (program : GsProgram) (Ctime Csize : ℝ) (N a b c : ℕ), 0 < Ctime ∧ 0 < Csize ∧
    ∀ n (G : GrGraph n) (ε : ℝ), grGraphConnected G → 0 < ε →
      let m := ((grEdges G).card : ℝ)
      let L := grLaplacian G
      gsEventProbability program L ε (fun _ => True) = 1 ∧
      (∀ bits : List Bool,
        let out := gsRun program (gsEntryList L) (0 : Fin n → ℝ) ε bits
        out.halted = true → grSubgraphWeight G (gsSubgraphOutput out) ∧
          (N ≤ n → (grSubgraphSize G (gsSubgraphOutput out) : ℝ) ≤ Csize*n*Real.log n/ε^2)) ∧
      ENNReal.ofReal (1/2) ≤ gsEventProbability program L ε (fun out =>
        grDirectSpectral G (gsSubgraphOutput out) ε ∧ grRescaledDegreeBound G (gsSubgraphOutput out)) ∧
      (N ≤ n → gsHaltsBy program L ε
        (Ctime*m/ε^2*(grScaleLog n)^a*(grScaleLog m)^b*(grScaleLog (1/ε))^c))


noncomputable def grWalkDegree {n : ℕ} (G : GrGraph n) (i : Fin n) : ℝ :=
  ∑ j, G.weight i j

noncomputable def grInverseDegreeRoot {n : ℕ} (G : GrGraph n) : GrMatrix n :=
  Matrix.diagonal (fun i => (Real.sqrt (grWalkDegree G i))⁻¹)

noncomputable def grNormalizedLaplacian {n : ℕ} (G : GrGraph n) : GrMatrix n :=
  grInverseDegreeRoot G * grLaplacian G * grInverseDegreeRoot G

theorem grNormalizedLaplacianHermitian {n : ℕ} (G : GrGraph n) :
    (grNormalizedLaplacian G).IsHermitian := by
  ext i j
  have hs : grLaplacian G j i = grLaplacian G i j := by
    by_cases h : i = j
    · subst j; rfl
    · change (if j=i then _ else _) = (if i=j then _ else _)
      rw [if_neg (Ne.symm h), if_neg h, G.symmetric j i]
  simp only [Matrix.conjTranspose_apply, star_trivial, grNormalizedLaplacian,
    grInverseDegreeRoot, Matrix.mul_diagonal, Matrix.diagonal_mul, hs]
  ring

theorem grWalkCharpoly {n : ℕ} (G : GrGraph n) :
    (grNormalizedLaplacian G).charpoly = (grWalkLaplacian G).charpoly := by
  unfold grNormalizedLaplacian
  rw [Matrix.charpoly_mul_comm]
  congr 1
  ext i j
  simp only [grInverseDegreeRoot, Matrix.diagonal_mul, grWalkLaplacian, ← mul_assoc,
    ← pow_two, inv_pow, div_eq_mul_inv, grWalkDegree]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun u _ => G.nonnegative i u)]
  ring

/-- Real roots with multiplicities in ascending order. The Hermitian
normalized matrix and the equality of characteristic polynomials ensure
that all n roots of the nonsymmetric walk matrix appear here. -/
noncomputable def grWalkOrderedRoots {n : ℕ} (A : GrMatrix n) : List ℝ :=
  A.charpoly.roots.sort (· ≤ ·)

theorem grWalkRootCount {n : ℕ} (G : GrGraph n) :
    (grWalkOrderedRoots (grWalkLaplacian G)).length = n := by
  rw [grWalkOrderedRoots, ← grWalkCharpoly]
  rw [(grNormalizedLaplacianHermitian G).roots_charpoly_eq_eigenvalues]
  simp

noncomputable def grSortedNormalizedEigenvalue {n : ℕ} (G : GrGraph n) (i : Fin n) : ℝ :=
  (grWalkOrderedRoots (grNormalizedLaplacian G))[i.val]?.getD 0

theorem grOrthogonalWitnessDeterminesRoots {n : ℕ} {A : GrMatrix n}
    {eigenvalues : Fin n → ℝ} (h : grSpectrumWitness A eigenvalues) :
    grWalkOrderedRoots A = List.ofFn eigenvalues := by
  classical
  obtain ⟨horder, e, hEig, hOrth⟩ := h
  let V : GrMatrix n := fun i j => e j i
  let Q : GrMatrix n := fun i j => e i j / dotProduct (e i) (e i)
  let D : GrMatrix n := Matrix.diagonal eigenvalues
  have hQV : Q * V = 1 := by
    ext i j
    have hij : (Q * V) i j = dotProduct (e i) (e j) / dotProduct (e i) (e i) := by
      rw [Matrix.mul_apply]
      simp only [Q,V,div_mul_eq_mul_div,Finset.sum_div,dotProduct]
    rw [hij]
    by_cases heq : i=j
    · subst j
      rw [Matrix.one_apply_eq, div_self]
      exact fun hz => (hEig i).1 (dotProduct_self_eq_zero.mp hz)
    · rw [Matrix.one_apply_ne heq, hOrth i j heq,zero_div]
  have hVQ : V * Q = 1 := mul_eq_one_comm.mp hQV
  have hAV : A * V = V * D := by
    ext i j
    have hh := congrFun (hEig j).2 i
    change (A * V) i j = (V * Matrix.diagonal eigenvalues) i j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simpa only [V, Matrix.mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul, mul_comm (eigenvalues j)] using hh
  have hc : A.charpoly = D.charpoly := by
    calc
      A.charpoly = ((A * V) * Q).charpoly := by rw [Matrix.mul_assoc,hVQ,mul_one]
      _ = (Q * (V * D)).charpoly := by rw [hAV,Matrix.charpoly_mul_comm]
      _ = D.charpoly := by rw [← Matrix.mul_assoc,hQV,one_mul]
  have roots : A.charpoly.roots = Multiset.map eigenvalues Finset.univ.val := by
    rw [hc]
    change (Matrix.diagonal eigenvalues).charpoly.roots = _
    rw [Matrix.charpoly_diagonal,Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _
  rw [grWalkOrderedRoots,roots]
  simp only [Fin.univ_val_map,Multiset.map_coe,List.map_ofFn,Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simpa only [decide_eq_true_eq, ← List.sortedLE_iff_pairwise] using horder.sortedLE_ofFn

/-- Printed normalized min–max and equality of walk spectra, followed by the
same comparison factors with each graph's own degree matrix. For ascending
zero-based index i the max-min subspaces have dimension n-i. -/
def grPrintedCanonicalWalkSpectrum : Prop :=
  (∀ n (G : GrGraph n), grGraphConnected G →
    (grNormalizedLaplacian G).charpoly = (grWalkLaplacian G).charpoly ∧
    ∀ i : Fin n, grMinMaxValue (grNormalizedLaplacian G) (n-i.val)
      (grSortedNormalizedEigenvalue G i)) ∧
  (∀ n (G H : GrGraph n) (ε : ℝ),
    grGraphConnected G → grGraphConnected H → 0 < ε → ε ≤ 1 →
    (∀ i j, H.weight i j > 0 → G.weight i j > 0) →
    (∀ x, (1-ε)*grQuadratic (grLaplacian G) x ≤ grQuadratic (grLaplacian H) x ∧
      grQuadratic (grLaplacian H) x ≤ (1+ε)*grQuadratic (grLaplacian G) x) →
    ∀ i, (1-ε)*grSortedNormalizedEigenvalue G i ≤ grSortedNormalizedEigenvalue H i ∧
      grSortedNormalizedEigenvalue H i ≤ (1+ε)*grSortedNormalizedEigenvalue G i)

theorem grRefutePrintedCanonicalWalkSpectrum : ¬ grPrintedCanonicalWalkSpectrum := by
  intro h
  apply grRefutePrintedWalkSpectrum
  intro n G H ε hG hH hp hy hs hq a b hA hB i
  have hEq (X : GrGraph n) (v : Fin n → ℝ) (hv : grSpectrumWitness (grWalkLaplacian X) v)
      (j : Fin n) : grSortedNormalizedEigenvalue X j = v j := by
    unfold grSortedNormalizedEigenvalue grWalkOrderedRoots
    rw [grWalkCharpoly, ← grWalkOrderedRoots, grOrthogonalWitnessDeterminesRoots hv]
    simp [j.isLt]
  simpa only [hEq G a hA i, hEq H b hB i] using h.2 n G H ε hG hH hp hy.le hs hq i

open scoped BigOperators in
noncomputable def grSpanningTreeWeight {n : ℕ} (G : GrGraph n) (T : Finset (GrEdge n)) : ℝ :=
  open Classical in if grTreeSubset G T then ∏ e ∈ T, G.weight e.1 e.2 else 0

noncomputable def grConductanceTreeLaw {n : ℕ} (G : GrGraph n) (T : Finset (GrEdge n)) : ℝ :=
  grSpanningTreeWeight G T / ∑ U, grSpanningTreeWeight G U

def grPrintedWeightedTreeResistance : Prop :=
  ∀ n (G : GrGraph n) (P : GrMatrix n),
    grGraphConnected G → grMoorePenrose (grLaplacian G) P →
    ∀ e ∈ grEdges G, grResistance P e.1 e.2 = ∑ T, if e ∈ T then grConductanceTreeLaw G T else 0

set_option maxHeartbeats 2000000 in
theorem grRefutePrintedWeightedTreeResistance : ¬ grPrintedWeightedTreeResistance := by
  classical
  intro h
  have conn : grGraphConnected grDoubleEdge := by
    refine ⟨by decide,?_⟩
    intro i j
    by_cases hij : i=j
    · subst j
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [grDoubleEdge,hij])
  have inv : grMoorePenrose (grLaplacian grDoubleEdge) grDoublePinv := by
    unfold grMoorePenrose
    refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [grLaplacian,grDoubleEdge,grDoublePinv,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
  let e : GrEdge 2 := (0,1)
  let T : Finset (GrEdge 2) := {e}
  have edges : grEdges grDoubleEdge = T := by
    apply Finset.ext
    rintro ⟨i,j⟩
    change (i,j) ∈ Finset.univ.filter (fun p : GrEdge 2 => p.1 < p.2 ∧
      0 < grDoubleEdge.weight p.1 p.2) ↔ (i,j) ∈ T
    rw [Finset.mem_filter, Finset.mem_singleton]
    fin_cases i <;> fin_cases j <;> norm_num [e,grDoubleEdge]
  have ht : grTreeSubset grDoubleEdge T := by
    refine ⟨by simp [edges],by simp [T],?_⟩
    intro u v
    fin_cases u <;> fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (Or.inl (by simp [T,e]))
    · exact Relation.ReflTransGen.single (Or.inr (by simp [T,e]))
    · exact Relation.ReflTransGen.refl
  have unique (S : Finset (GrEdge 2)) : grTreeSubset grDoubleEdge S ↔ S = T := by
    refine ⟨?_, fun hS => hS ▸ ht⟩
    intro hs
    obtain ⟨sub,card,_⟩ := hs
    rw [edges] at sub
    have hc : S.card = 1 := by omega
    exact Finset.eq_of_subset_of_card_le sub (by simp [T,hc])
  have weights (S : Finset (GrEdge 2)) : grSpanningTreeWeight grDoubleEdge S = if S=T then 2 else 0 := by
    by_cases he : S=T
    · subst S
      rw [if_pos rfl, grSpanningTreeWeight, if_pos ht]
      norm_num [T,e,grDoubleEdge]
    · simp [grSpanningTreeWeight,unique,he]
  have norm : ∑ S : Finset (GrEdge 2), grSpanningTreeWeight grDoubleEdge S = 2 := by
    simp [weights]
  have pr : ∑ S : Finset (GrEdge 2), (if e ∈ S then grConductanceTreeLaw grDoubleEdge S else 0) = 1 := by
    rw [Finset.sum_eq_single T]
    · norm_num [grConductanceTreeLaw,norm,weights,T]
    · intro S _ hs
      simp [grConductanceTreeLaw,weights,hs]
    · simp
  have bad := h 2 grDoubleEdge grDoublePinv conn inv e (by simp [edges,T])
  rw [pr] at bad
  norm_num [e,grResistance,grQuadratic,grDoublePinv,grVertexDifference,Fin.sum_univ_two] at bad


noncomputable def grSortedLaplacianEigenvalue {n : ℕ} (G : GrGraph n) (i : Fin n) : ℝ :=
  (grWalkOrderedRoots (grLaplacian G))[i.val]?.getD 0

def grPrintedNormalizedComparison : Prop :=
  ∀ n (G H : GrGraph n) (ε : ℝ),
    grGraphConnected G → 0 < ε → ε ≤ 1 →
    (∀ i, 0 < grWalkDegree H i) →
    (∀ i j, H.weight i j > 0 → G.weight i j > 0) →
    (∀ x, (1-ε)*grQuadratic (grLaplacian G) x ≤ grQuadratic (grLaplacian H) x ∧
      grQuadratic (grLaplacian H) x ≤ (1+ε)*grQuadratic (grLaplacian G) x) →
    ∀ i : Fin n, (1-ε)*grSortedNormalizedEigenvalue G i ≤ grSortedNormalizedEigenvalue H i ∧
      grSortedNormalizedEigenvalue H i ≤ (1+ε)*grSortedNormalizedEigenvalue G i

open scoped ENNReal

def gsPrintedRangeSketch : Prop :=
  ∃ (program : GsProgram) (C : ℝ) (p n₀ : ℕ) (r₀ : ℝ), 0 < C ∧ 1 < r₀ ∧
    ∀ n (G : GrGraph n) (P : GrMatrix n) (wmin wmax ε : ℝ),
      0 < ε → grGraphConnected G → grMoorePenrose (grLaplacian G) P →
      grMinConductance G wmin → grMaxConductance G wmax →
      let r := wmax/wmin
      let k := ⌈24*Real.log n/ε^2⌉₊
      let L := grLaplacian G
      gsEventProbability program L ε (fun _ => True) = 1 ∧
      ENNReal.ofReal (1-1/(n:ℝ)) ≤ gsEventProbability program L ε (fun s =>
        ggSketchGood (gsSketchOutput (k := k) s) P ε) ∧
      (n₀ ≤ n → r₀ ≤ r → gsHaltsBy program L ε
        (C*((grEdges G).card*Real.log r/ε^2) * (grScaleLog n)^p))

theorem gsPositiveLogEquivalentForLargeRatios {r : ℝ} (h : Real.exp 1 ≤ r) :
    1 ≤ Real.log r ∧ max 1 (Real.log r) = Real.log r := by
  have hp := Real.log_le_log (Real.exp_pos 1) h
  rw [Real.log_exp] at hp
  exact ⟨hp,max_eq_right hp⟩

noncomputable def grCfCoordinateIso {n : ℕ} {A : GrMatrix n} (hA : A.IsHermitian) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := by
  let W := hA.eigenvectorUnitary
  let V : GrMatrix n := W
  have ht : star V=V.transpose := (Matrix.star_eq_conjTranspose _).trans
    (Matrix.conjTranspose_eq_transpose_of_trivial _)
  have hl : V.transpose*V=1 := ht ▸ Unitary.coe_star_mul_self W
  have hr : V*V.transpose=1 := ht ▸ Unitary.coe_mul_star_self W
  exact { toLinearMap := V.mulVecLin
          invFun := V.transpose.mulVec
          left_inv := fun x => by change V.transpose.mulVec (V.mulVec x)=x; rw [Matrix.mulVec_mulVec,hl,Matrix.one_mulVec]
          right_inv := fun x => by change V.mulVec (V.transpose.mulVec x)=x; rw [Matrix.mulVec_mulVec,hr,Matrix.one_mulVec] }

theorem grCfQuadraticAsDot {n : ℕ} (A : GrMatrix n) (x : Fin n → ℝ) :
    grQuadratic A x=dotProduct x (A.mulVec x) := by
  simp only [grQuadratic,dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc]

theorem grCfRayleighCoordinates {n : ℕ} {A : GrMatrix n} (hA : A.IsHermitian) (v : Fin n → ℝ) :
    grRayleigh A (grCfCoordinateIso hA v) =
      (∑ j, hA.eigenvalues j * (v j)^2) / ∑ j, (v j)^2 := by
  let W := hA.eigenvectorUnitary
  let V : GrMatrix n := W
  have ht : star V=V.transpose := (Matrix.star_eq_conjTranspose _).trans
    (Matrix.conjTranspose_eq_transpose_of_trivial _)
  have hl : V.transpose*V=1 := ht ▸ Unitary.coe_star_mul_self W
  have hd : V.transpose*A*V=Matrix.diagonal hA.eigenvalues := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    change star V * A * V=Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) at h
    rw [ht] at h
    simpa using h
  have ht (u : Fin n → ℝ) : dotProduct (V.mulVec v) u=dotProduct v (V.transpose.mulVec u) := by
    rw [Matrix.dotProduct_transpose_mulVec,dotProduct_comm]
  unfold grRayleigh
  change grQuadratic A (V.mulVec v) / (∑ j, (V.mulVec v j)^2) = _
  rw [grCfQuadraticAsDot,ht,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hd]
  have hden : (∑ j, (V.mulVec v j)^2) = ∑ j, (v j)^2 := by
    change (∑ j, (V.mulVec v j)^2) = _
    simpa only [dotProduct,pow_two] using (show
      dotProduct (V.mulVec v) (V.mulVec v)=dotProduct v v by
      rw [ht,Matrix.mulVec_mulVec,hl,Matrix.one_mulVec])
  rw [hden]
  congr 1
  simp only [dotProduct,Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl (fun i _ => by ring)

def grCfSupport {n : ℕ} (S : Finset (Fin n)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | ∀ j∉S, x j=0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy j hj
    change x j+y j=0
    rw [hx j hj,hy j hj,add_zero]
  smul_mem' := by
    intro r x hx j hj
    change r*x j=0
    rw [hx j hj,mul_zero]

noncomputable def grCfSupportCoords {n : ℕ} (S : Finset (Fin n)) :
    grCfSupport S ≃ₗ[ℝ] (S → ℝ) := by
  classical
  refine { toFun := fun f j => f.val j.val
           invFun := fun f => ⟨fun j => if h : j∈S then f ⟨j,h⟩ else 0,?_⟩
           left_inv := ?_
           right_inv := ?_
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl }
  · intro j hj
    exact dite_eq_right hj
  · intro f
    apply Subtype.ext
    funext j
    by_cases hj : j∈S
    · exact dite_eq_left hj
    · exact (dite_eq_right hj).trans (f.property j hj).symm
  · intro f
    funext j
    exact dite_eq_left j.property

theorem grCfSupportDim {n : ℕ} (S : Finset (Fin n)) :
    Module.finrank ℝ (grCfSupport S) = S.card := by
  rw [(grCfSupportCoords S).finrank_eq]
  simp

theorem grCfDenPositive {n : ℕ} {x : Fin n → ℝ} (hx : x≠0) : 0 < ∑ j, (x j)^2 := by
  have hn : ∃ j, x j≠0 := by
    by_contra! hn
    exact hx (funext hn)
  obtain ⟨j,hj⟩ := hn
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hj)
    (Finset.single_le_sum (f:=fun j => (x j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ j))

theorem grCfWeightedLower {n : ℕ} (w x : Fin n → ℝ) (value : ℝ) (S : Finset (Fin n))
    (hx : x≠0) (hS : x∈grCfSupport S) (h : ∀ j∈S, value≤w j) :
    value ≤ (∑ j, w j*(x j)^2)/(∑ j, (x j)^2) := by
  apply (le_div_iff₀ (grCfDenPositive hx)).mpr
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j∈S
  · exact mul_le_mul_of_nonneg_right (h j hj) (sq_nonneg _)
  · simp [hS j hj]

theorem grCfWeightedUpper {n : ℕ} (w x : Fin n → ℝ) (value : ℝ) (S : Finset (Fin n))
    (hx : x≠0) (hS : x∈grCfSupport S) (h : ∀ j∈S, w j≤value) :
    (∑ j, w j*(x j)^2)/(∑ j, (x j)^2) ≤ value := by
  apply (div_le_iff₀ (grCfDenPositive hx)).mpr
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j∈S
  · exact mul_le_mul_of_nonneg_right (h j hj) (sq_nonneg _)
  · simp [hS j hj]

noncomputable def grCfOrderIndex (n : ℕ) : Fin n ≃ Fin n :=
  (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))

noncomputable def grCfDescending {n : ℕ} {A : GrMatrix n} (hA : A.IsHermitian) (i : Fin n) : ℝ :=
  hA.eigenvalues (grCfOrderIndex n i)

theorem grCfDescendingAntitone {n : ℕ} {A : GrMatrix n} (hA : A.IsHermitian) :
    Antitone (grCfDescending hA) := by
  intro i j hij
  have h (i : Fin n) : grCfDescending hA i =
      hA.eigenvalues₀ (Fin.castOrderIso (Fintype.card_fin n).symm i) := by
    simp [grCfDescending,grCfOrderIndex,Matrix.IsHermitian.eigenvalues]
  rw [h i,h j]
  exact hA.eigenvalues₀_antitone ((Fin.castOrderIso (Fintype.card_fin n).symm).monotone hij)

theorem grCfIntersect {n : ℕ} (S T : Submodule ℝ (Fin n → ℝ))
    (h : n < Module.finrank ℝ S+Module.finrank ℝ T) :
    ∃ x : Fin n → ℝ, x∈S ∧ x∈T ∧ x≠0 := by
  have hd := Submodule.finrank_sup_add_finrank_inf_eq S T
  have hle : Module.finrank ℝ ↥(S⊔T) ≤ n := by simpa using (Submodule.finrank_le (S⊔T))
  have hne : S⊓T ≠ ⊥ := by
    intro hb
    rw [hb,finrank_bot] at hd
    omega
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨x,hx.1,hx.2,h0⟩

theorem grCfChoiceOfBands {n : ℕ} {A : GrMatrix n} (hA : A.IsHermitian) (i : Fin n) :
    ∃ S T : Submodule ℝ (Fin n → ℝ), Module.finrank ℝ S=i.val+1 ∧
      Module.finrank ℝ T=n-i.val ∧
      (∀ x∈S, x≠0 → grCfDescending hA i ≤ grRayleigh A x) ∧
      (∀ x∈T, x≠0 → grRayleigh A x ≤ grCfDescending hA i) ∧
      ∃ x∈S, x≠0 ∧ grRayleigh A x=grCfDescending hA i := by
  classical
  let E := grCfCoordinateIso hA
  let p := grCfOrderIndex n
  let C := (Finset.Iic i).map p.toEmbedding
  let D := (Finset.Ici i).map p.toEmbedding
  refine ⟨(grCfSupport C).map E.toLinearMap,(grCfSupport D).map E.toLinearMap,?_,?_,?_,?_,?_⟩
  · rw [E.finrank_map_eq,grCfSupportDim]
    simp [C,Fin.card_Iic]
  · rw [E.finrank_map_eq,grCfSupportDim]
    simp [D,Fin.card_Ici]
  · intro x hx h0
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hx
    have hn : v≠0 := fun he => h0 (by simp [he])
    change grCfDescending hA i ≤ grRayleigh A (E v)
    rw [grCfRayleighCoordinates]
    apply grCfWeightedLower _ _ _ C hn hv
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
    exact grCfDescendingAntitone hA (Finset.mem_Iic.mp hk)
  · intro x hx h0
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hx
    have hn : v≠0 := fun he => h0 (by simp [he])
    change grRayleigh A (E v) ≤ grCfDescending hA i
    rw [grCfRayleighCoordinates]
    apply grCfWeightedUpper _ _ _ D hn hv
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
    exact grCfDescendingAntitone hA (Finset.mem_Ici.mp hk)
  · let v : Fin n → ℝ := Pi.single (p i) 1
    have hv : v∈grCfSupport C := by
      intro j hj
      have hne : j≠p i := fun he => hj (he ▸ Finset.mem_map.mpr ⟨i,Finset.mem_Iic.mpr le_rfl,rfl⟩)
      simp [v,Pi.single_apply,hne]
    refine ⟨E v,Submodule.mem_map.mpr ⟨v,hv,rfl⟩,?_,?_⟩
    · intro h
      have hz : v=0 := E.injective (h.trans E.map_zero.symm)
      have ht := congrFun hz (p i)
      simp [v] at ht
    · change grRayleigh A (grCfCoordinateIso hA v)=_
      rw [grCfRayleighCoordinates]
      simp [v,Pi.single_apply,grCfDescending,p]

theorem grCfCanonicalMaxMin {n : ℕ} {A : GrMatrix n} (hA : A.IsHermitian) (i : Fin n) :
    grMinMaxValue A (i.val+1) (grCfDescending hA i) := by
  obtain ⟨S,T,hS,hT,hLo,hHi,x,hx,h0,hxq⟩ := grCfChoiceOfBands hA i
  have he : IsLeast {q | ∃ y : Fin n → ℝ, y∈S ∧ y≠0 ∧ q=grRayleigh A y}
      (grCfDescending hA i) := by
    refine ⟨⟨x,hx,h0,hxq.symm⟩,?_⟩
    rintro q ⟨y,hy,hy0,rfl⟩
    exact hLo y hy hy0
  refine ⟨⟨S,hS,he⟩,?_⟩
  rintro r ⟨U,hU,hmin⟩
  have hlt : n < Module.finrank ℝ U+Module.finrank ℝ T := by
    rw [hU,hT]
    have hh := i.isLt
    omega
  obtain ⟨y,hyU,hyT,hy0⟩ := grCfIntersect U T hlt
  exact (hmin.2 (show grRayleigh A y ∈ _ from ⟨y,hyU,hy0,rfl⟩)).trans (hHi y hyT hy0)

theorem grCfHermitianCompare {n : ℕ} {A B : GrMatrix n} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {ε : ℝ} (hε : 0≤ε) (hε' : ε≤1)
    (h : ∀ x, (1-ε)*grQuadratic A x ≤ grQuadratic B x ∧
      grQuadratic B x ≤ (1+ε)*grQuadratic A x) (i : Fin n) :
    (1-ε)*grCfDescending hA i ≤ grCfDescending hB i ∧
       grCfDescending hB i ≤ (1+ε)*grCfDescending hA i := by
  obtain ⟨SA,TA,hsA,htA,hAlow,hAhigh,_⟩ := grCfChoiceOfBands hA i
  obtain ⟨SB,TB,hsB,htB,hBlow,hBhigh,_⟩ := grCfChoiceOfBands hB i
  have sumdim : n < i.val+1+(n-i.val) := by have hh := i.isLt; omega
  obtain ⟨x,hxA,hxB,hx0⟩ := grCfIntersect SA TB (by rwa [hsA,htB])
  obtain ⟨y,hyB,hyA,hy0⟩ := grCfIntersect SB TA (by rwa [hsB,htA])
  have hleft := grRayleighComparison h x
  have hright := grRayleighComparison h y
  exact ⟨(mul_le_mul_of_nonneg_left (hAlow x hxA hx0) (by linarith)).trans
      (hleft.1.trans (hBhigh x hxB hx0)),
    (hBlow y hyB hy0).trans (hright.2.trans
      (mul_le_mul_of_nonneg_left (hAhigh y hyA hy0) (by linarith)))⟩


open scoped ENNReal

/-- The exact error display with its printed, locally unbound symbol as a parameter.
It is an expression for a given output, without closing the missing premise. -/
def grRevisedPrintedSolverBound {n : ℕ} (L P : GrMatrix n)
    (x y : Fin n → ℝ) (displayedEpsilon : ℝ) : Prop :=
  grLNorm L (fun i => x i - P.mulVec y i) ≤ displayedEpsilon * grLNorm L (P.mulVec y)

/-- Theorem 8 with the single tolerance that the original application supplies
to the solver in step 3 and uses in the subsequent equation (4). -/
def grRevisedTheorem8 : Prop :=
  ∃ (program : GsProgram) (C δ₀ : ℝ) (power n₀ : ℕ),
    0 < C ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
    ∀ n (G : GrGraph n) (P : GrMatrix n) (y : Fin n → ℝ) (δ : ℝ),
      grGraphConnected G → grMoorePenrose (grLaplacian G) P → 0 < δ →
      let L := grLaplacian G
      let entries := gsEntryList L
      let m := entries.length
      let cost := gsExpectedCost program entries y δ
      cost < ⊤ ∧ gsAccurate program L P y δ δ ∧
      (n₀ ≤ n → δ ≤ δ₀ → cost ≤ ENNReal.ofReal
        (C * (m : ℝ) * (1 + Real.log n)^power * Real.log (1/δ)))

theorem grRevisedLaplacianHermitian {n : ℕ} (G : GrGraph n) :
    (grLaplacian G).IsHermitian := by
  ext i j
  change grLaplacian G j i=grLaplacian G i j
  by_cases h : i=j
  · subst j
    rfl
  · simp [grLaplacian,h,Ne.symm h,G.symmetric]

theorem grCfAscendingRootList {n : ℕ} {A : GrMatrix n} (hA : A.IsHermitian) :
    grWalkOrderedRoots A=List.ofFn (fun i : Fin n => grCfDescending hA i.rev) := by
  classical
  let p := Fin.revPerm.trans (grCfOrderIndex n)
  have hmap :
      Multiset.map hA.eigenvalues Finset.univ.val =
        Multiset.map (fun i : Fin n => grCfDescending hA i.rev) Finset.univ.val := by
    calc
      _ = Multiset.map hA.eigenvalues ((Finset.univ.map p.toEmbedding).val) := by rw [Finset.univ_map_equiv_to_embedding]
      _ = _ := by
        rw [Finset.map_val,Multiset.map_map]
        rfl
  have hmono : Monotone (fun i : Fin n => grCfDescending hA i.rev) := by
    intro i j hij
    exact grCfDescendingAntitone hA (Fin.rev_le_rev.mpr hij)
  rw [grWalkOrderedRoots,hA.roots_charpoly_eq_eigenvalues]
  change (Multiset.map hA.eigenvalues Finset.univ.val).sort _ = _
  rw [hmap]
  simp only [Fin.univ_val_map,Multiset.map_coe,List.map_ofFn,Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simpa only [decide_eq_true_eq, ← List.sortedLE_iff_pairwise] using hmono.sortedLE_ofFn

theorem grCfSortedRootAt {n : ℕ} {A : GrMatrix n} (hA : A.IsHermitian) (i : Fin n) :
    (grWalkOrderedRoots A)[i.val]?.getD 0=grCfDescending hA i.rev := by
  rw [grCfAscendingRootList hA]
  simp [i.isLt]

theorem grCfAscendingMaxMin {n : ℕ} {A : GrMatrix n} (hA : A.IsHermitian) (i : Fin n) :
    grMinMaxValue A (n-i.val) ((grWalkOrderedRoots A)[i.val]?.getD 0) := by
  have h := grCfCanonicalMaxMin hA i.rev
  have hi := i.isLt
  have e : i.rev.val+1=n-i.val := by simp [Fin.val_rev]; omega
  rw [e] at h
  rwa [grCfSortedRootAt hA]

/-- Parameter form of the two printed displays. The left index and right
dimension are arguments before one selects the standard Courant–Fischer binding. -/
def grCfPrintedEquationAt {n : ℕ} (A : GrMatrix n) (i : Fin n) (k : ℕ) : Prop :=
  grMinMaxValue A k ((grWalkOrderedRoots A)[i.val]?.getD 0)

def grRevisedLaplacianSpectrum : Prop :=
  (∀ n (G : GrGraph n), grGraphConnected G → ∀ i : Fin n,
    grCfPrintedEquationAt (grLaplacian G) i (n-i.val)) ∧
  (∀ n (G H : GrGraph n) (ε : ℝ), grGraphConnected G → 0≤ε → ε≤1 →
    (∀ x, (1-ε)*grQuadratic (grLaplacian G) x ≤ grQuadratic (grLaplacian H) x ∧
      grQuadratic (grLaplacian H) x ≤ (1+ε)*grQuadratic (grLaplacian G) x) →
    ∀ i : Fin n, (1-ε)*grSortedLaplacianEigenvalue G i ≤ grSortedLaplacianEigenvalue H i ∧
      grSortedLaplacianEigenvalue H i ≤ (1+ε)*grSortedLaplacianEigenvalue G i)

theorem grProveRevisedLaplacianSpectrum : grRevisedLaplacianSpectrum := by
  refine ⟨fun n G _ i => grCfAscendingMaxMin (grRevisedLaplacianHermitian G) i,?_⟩
  intro n G H ε _ hε he' h i
  unfold grSortedLaplacianEigenvalue
  rw [grCfSortedRootAt (grRevisedLaplacianHermitian G),grCfSortedRootAt (grRevisedLaplacianHermitian H)]
  exact grCfHermitianCompare (grRevisedLaplacianHermitian G) (grRevisedLaplacianHermitian H) hε he' h i.rev

def grRevisedNormalizedSpectrum : Prop :=
  (∀ n (G : GrGraph n), grGraphConnected G →
    (grNormalizedLaplacian G).charpoly=(grWalkLaplacian G).charpoly ∧
      ∀ i : Fin n, grCfPrintedEquationAt (grNormalizedLaplacian G) i (n-i.val)) ∧
  grPrintedNormalizedComparison

theorem grProveRevisedNormalizedIdentity :
    ∀ n (G : GrGraph n), grGraphConnected G →
      (grNormalizedLaplacian G).charpoly=(grWalkLaplacian G).charpoly ∧
        ∀ i : Fin n, grCfPrintedEquationAt (grNormalizedLaplacian G) i (n-i.val) :=
  fun _ G _ => ⟨grWalkCharpoly G,grCfAscendingMaxMin (grNormalizedLaplacianHermitian G)⟩

theorem grRefuteRevisedNormalizedComparison : ¬ grPrintedNormalizedComparison := by
  intro h
  let G := grClusterPair4 4 1 (by norm_num) (by norm_num)
  let H := grClusterPair4 6 (1/2) (by norm_num) (by norm_num)
  have hG : grGraphConnected G := grClusterPairConnected _ _ _ _
  have hHdeg (i : Fin 4) : 0 < grWalkDegree H i := by
    fin_cases i <;> norm_num [grWalkDegree,H,grClusterPair4,Fin.sum_univ_succ]
  have hsub : ∀ i j, 0 < H.weight i j → 0 < G.weight i j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [H,grClusterPair4] at hij <;> norm_num [G,grClusterPair4]
  have hratio : ∀ i j, (7/16:ℝ) * G.weight i j ≤ H.weight i j ∧
      H.weight i j ≤ (25/16:ℝ) * G.weight i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [G,H,grClusterPair4]
  have hform (x : Fin 4 → ℝ) :
      (1-(9/16:ℝ))*grQuadratic (grLaplacian G) x ≤ grQuadratic (grLaplacian H) x ∧
        grQuadratic (grLaplacian H) x ≤ (1+(9/16:ℝ))*grQuadratic (grLaplacian G) x := by
    rw [grQuadraticDoubled,grQuadraticDoubled]
    have hlo : (7/16:ℝ)*grDoubledEnergy G x ≤ grDoubledEnergy H x := by
      simp only [grDoubledEnergy,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hratio i j).1 (sq_nonneg _)
    have hhi : grDoubledEnergy H x ≤ (25/16:ℝ)*grDoubledEnergy G x := by
      simp only [grDoubledEnergy,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hratio i j).2 (sq_nonneg _)
    exact ⟨by linarith,by linarith⟩
  have hroot (X : GrGraph 4) (v : Fin 4 → ℝ) (hv : grSpectrumWitness (grWalkLaplacian X) v)
      (j : Fin 4) : grSortedNormalizedEigenvalue X j = v j := by
    unfold grSortedNormalizedEigenvalue grWalkOrderedRoots
    rw [grWalkCharpoly,← grWalkOrderedRoots,grOrthogonalWitnessDeterminesRoots hv]
    fin_cases j <;> rfl
  have hg : grSortedNormalizedEigenvalue G 1=grClusterPairEigenvalues 4 1 1 :=
    hroot _ _ (grClusterPairSpectrum 4 1 (by norm_num) (by norm_num) (by norm_num)) 1
  have hh : grSortedNormalizedEigenvalue H 1=grClusterPairEigenvalues 6 (1/2) 1 :=
    hroot _ _ (grClusterPairSpectrum 6 (1/2) (by norm_num) (by norm_num) (by norm_num)) 1
  have hb := (h 4 G H (9/16) hG (by norm_num) (by norm_num) hHdeg hsub hform 1).1
  rw [hg,hh] at hb
  norm_num [grClusterPairEigenvalues] at hb

theorem grRefuteRevisedNormalizedSpectrum : ¬ grRevisedNormalizedSpectrum :=
  fun h => grRefuteRevisedNormalizedComparison h.2


noncomputable def claim_8 : Prop := grRevisedTheorem8

noncomputable def claim_1 : Prop := grPrintedSparsification

noncomputable def claim_2 : Prop := gsPrintedRangeSketch


noncomputable def claim_3 : Prop := ggPrintedProjectionMatrix

theorem prove_claim_3 : claim_3 := ggProvePrintedProjectionMatrix

noncomputable def claim_4 : Prop := ggPrintedSpectralReweight

theorem prove_claim_4 : claim_4 := ggProveSpectralReweight

noncomputable def claim_5 : Prop := ggPrintedConcentration

theorem refute_claim_5 : ¬ claim_5 := ggRefutePrintedConcentration

noncomputable def claim_6 : Prop := ∃ C : ℝ, 0 < C ∧ grPrintedCorollarySix C

theorem refute_claim_6 : ¬ claim_6 := by rintro ⟨C,hC,h⟩; exact grRefutePrintedCorollarySix C hC h

noncomputable def claim_7 : Prop := grPrintedJL

theorem refute_claim_7 : ¬ claim_7 := grRefutePrintedJL

noncomputable def claim_9 : Prop := grPrintedStability

noncomputable def claim_10 : Prop := grPrintedResistanceLower

theorem refute_claim_10 : ¬ claim_10 := grRefutePrintedResistanceLower

noncomputable def claim_11 : Prop := grPrintedDegreeLemma

theorem refute_claim_11 : ¬ claim_11 := grRefutePrintedDegreeLemma

noncomputable def claim_12 : Prop := gsPrintedJointSparsifier

noncomputable def claim_13 : Prop := grPrintedMixtureValid

theorem refute_claim_13 : ¬ claim_13 := grRefutePrintedMixtureValid

noncomputable def claim_14 : Prop := grRevisedNormalizedSpectrum


noncomputable def claim_15 : Prop := grPrintedNonnegativeEnergy

theorem prove_claim_15 : claim_15 := grProvePrintedNonnegativeEnergy

noncomputable def claim_16 : Prop := grPrintedZeroEnergy

theorem prove_claim_16 : claim_16 := grProvePrintedZeroEnergy

noncomputable def claim_17 : Prop := grPrintedUnbiasedSampling

theorem prove_claim_17 : claim_17 := grProvePrintedUnbiasedSampling

noncomputable def claim_18 : Prop := grPrintedPseudoinverseComparison

noncomputable def claim_19 : Prop := grRevisedLaplacianSpectrum


noncomputable def claim_20 : Prop := grPrintedWeightedTreeResistance



theorem refute_claim_20 : ¬ claim_20 := grRefutePrintedWeightedTreeResistance

theorem refute_claim_14 : ¬ claim_14 := grRefuteRevisedNormalizedSpectrum

theorem prove_claim_19 : claim_19 := grProveRevisedLaplacianSpectrum

end Audit.A3808
