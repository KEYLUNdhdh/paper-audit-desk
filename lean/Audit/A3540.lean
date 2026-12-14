import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540

open scoped Matrix BigOperators MeasureTheory ProbabilityTheory ENNReal

noncomputable def optVal {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ :=
  sInf ((fun w => c ⬝ᵥ w) '' S)

def optSolSet {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {w ∈ S | ∀ u ∈ S, c ⬝ᵥ w ≤ c ⬝ᵥ u}

noncomputable def supportFun {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ :=
  sSup ((fun w => c ⬝ᵥ w) '' S)

def isOracle {d : ℕ} (S : Set (Fin d → ℝ)) (w_star : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ c, w_star c ∈ optSolSet S c

noncomputable def spoLoss {d : ℕ} (S : Set (Fin d → ℝ)) (c_hat c : Fin d → ℝ) : ℝ :=
  sSup ((fun w => c ⬝ᵥ w) '' optSolSet S c_hat) - optVal S c

noncomputable def spoPlusLoss {d : ℕ} (S : Set (Fin d → ℝ))
    (w_star : (Fin d → ℝ) → (Fin d → ℝ)) (c_hat c : Fin d → ℝ) : ℝ :=
  supportFun S (c - (2 : ℝ) • c_hat) + 2 * (c_hat ⬝ᵥ w_star c) - optVal S c

def isSubgrad {d : ℕ} (h : (Fin d → ℝ) → ℝ) (c g : Fin d → ℝ) : Prop :=
  ∀ c', h c' ≥ h c + g ⬝ᵥ (c' - c)

def matInner {d p : ℕ} (B1 B2 : Matrix (Fin d) (Fin p) ℝ) : ℝ :=
  (B1ᵀ * B2).trace

def isMatSubgrad {d p : ℕ} (h : Matrix (Fin d) (Fin p) ℝ → ℝ)
    (B G : Matrix (Fin d) (Fin p) ℝ) : Prop :=
  ∀ B', h B' ≥ h B + matInner G (B' - B)

noncomputable def spoRisk {d : ℕ} (S : Set (Fin d → ℝ))
    (μ : MeasureTheory.Measure (Fin d → ℝ)) (c_hat : Fin d → ℝ) : ℝ :=
  ∫ c, spoLoss S c_hat c ∂μ

noncomputable def spoPlusRisk {d : ℕ} (S : Set (Fin d → ℝ))
    (w_star : (Fin d → ℝ) → (Fin d → ℝ))
    (μ : MeasureTheory.Measure (Fin d → ℝ)) (c_hat : Fin d → ℝ) : ℝ :=
  ∫ c, spoPlusLoss S w_star c_hat c ∂μ

noncomputable def spoRiskJoint {d : ℕ} {X : Type} [MeasurableSpace X]
    (S : Set (Fin d → ℝ)) (ν : MeasureTheory.Measure X)
    (κ : ProbabilityTheory.Kernel X (Fin d → ℝ)) (f : X → (Fin d → ℝ)) : ENNReal :=
  ∫⁻ p, ENNReal.ofReal (spoLoss S (f p.1) p.2) ∂(ν.compProd κ)

noncomputable def spoPlusRiskJoint {d : ℕ} {X : Type} [MeasurableSpace X]
    (S : Set (Fin d → ℝ)) (w_star : (Fin d → ℝ) → (Fin d → ℝ))
    (ν : MeasureTheory.Measure X) (κ : ProbabilityTheory.Kernel X (Fin d → ℝ))
    (f : X → (Fin d → ℝ)) : ENNReal :=
  ∫⁻ p, ENNReal.ofReal (spoPlusLoss S w_star (f p.1) p.2) ∂(ν.compProd κ)

noncomputable def realSgn (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Proposition 1: SPO Loss Generalizes 0-1 loss (as printed). -/
def claim_1 : Prop :=
  ∀ (c_hat c : ℝ), (c = -1 ∨ c = 1) →
    spoLoss {w : Fin 1 → ℝ | (-1 / 2 : ℝ) ≤ w 0 ∧ w 0 ≤ 1 / 2}
      (fun _ => c_hat) (fun _ => c) =
    if realSgn c_hat = c then (1 : ℝ) else 0

/-- Proposition 2: Dual Representation of SPO Loss. -/
def claim_2 : Prop :=
  ∀ (d : ℕ) (S : Set (Fin d → ℝ)),
    S.Nonempty → IsCompact S → Convex ℝ S →
    ∀ (c_hat c : Fin d → ℝ),
      Antitone (fun α : ℝ =>
        sSup ((fun w => c ⬝ᵥ w - α * (c_hat ⬝ᵥ w)) '' S) + α * optVal S c_hat) ∧
      Filter.Tendsto
        (fun α : ℝ =>
          sSup ((fun w => c ⬝ᵥ w - α * (c_hat ⬝ᵥ w)) '' S) + α * optVal S c_hat - optVal S c)
        Filter.atTop (nhds (spoLoss S c_hat c))

/-- Proposition 3: SPO+ Loss Properties. -/
def claim_3 : Prop :=
  ∀ (d : ℕ) (S : Set (Fin d → ℝ)) (w_star : (Fin d → ℝ) → (Fin d → ℝ)),
    S.Nonempty → IsCompact S → Convex ℝ S → isOracle S w_star →
    ∀ (c : Fin d → ℝ),
      (∀ c_hat, spoLoss S c_hat c ≤ spoPlusLoss S w_star c_hat c) ∧
      ConvexOn ℝ Set.univ (fun c_hat => spoPlusLoss S w_star c_hat c) ∧
      (∀ c_hat, isSubgrad (fun u => spoPlusLoss S w_star u c) c_hat
        ((2 : ℝ) • (w_star c - w_star ((2 : ℝ) • c_hat - c))))

/-- Proposition 4: SPO+ Loss Generalizes Hinge Loss. -/
def claim_4 : Prop :=
  ∀ (w_star : (Fin 1 → ℝ) → (Fin 1 → ℝ)),
    isOracle {w : Fin 1 → ℝ | (-1 / 2 : ℝ) ≤ w 0 ∧ w 0 ≤ 1 / 2} w_star →
    ∀ (c_hat c : ℝ), (c = -1 ∨ c = 1) →
      spoPlusLoss {w : Fin 1 → ℝ | (-1 / 2 : ℝ) ≤ w 0 ∧ w 0 ≤ 1 / 2} w_star
        (fun _ => c_hat) (fun _ => c) =
      max 0 (1 - 2 * c * c_hat)

/-- Theorem 1: Fisher Consistency of SPO+. -/
def claim_5 : Prop :=
  ∀ (d : ℕ) (S : Set (Fin d → ℝ)) (w_star : (Fin d → ℝ) → (Fin d → ℝ))
    (X : Type) [MeasurableSpace X]
    (ν : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure ν]
    (κ : ProbabilityTheory.Kernel X (Fin d → ℝ)) [ProbabilityTheory.IsMarkovKernel κ],
    S.Nonempty → IsCompact S → Convex ℝ S →
    isOracle S w_star → Measurable w_star →
    MeasureTheory.Integrable (fun p : X × (Fin d → ℝ) => p.2) (ν.compProd κ) →
    (∀ x, MeasureTheory.Integrable id (κ x)) →
    (∀ᵐ x ∂ν, ∃ w, optSolSet S (∫ c, c ∂(κ x)) = {w}) →
    (∀ x, (κ x).map (fun c => (2 : ℝ) • (∫ y, y ∂(κ x)) - c) = κ x) →
    (∀ x, κ x ≪ MeasureTheory.volume ∧ MeasureTheory.Measure.IsOpenPosMeasure (κ x)) →
    (interior S).Nonempty →
    ∀ (f_star : X → (Fin d → ℝ)), Measurable f_star →
      (∀ f, Measurable f →
        spoPlusRiskJoint S w_star ν κ f_star ≤ spoPlusRiskJoint S w_star ν κ f) →
      (∀ᵐ x ∂ν, f_star x = ∫ c, c ∂(κ x)) ∧
      (∀ f, Measurable f →
        spoRiskJoint S ν κ f_star ≤ spoRiskJoint S ν κ f)

/-- Proposition 5: SPO Minimizer. -/
def claim_6 : Prop :=
  ∀ (d : ℕ) (S : Set (Fin d → ℝ))
    (μ : MeasureTheory.Measure (Fin d → ℝ)) [MeasureTheory.IsProbabilityMeasure μ],
    S.Nonempty → IsCompact S → Convex ℝ S →
    MeasureTheory.Integrable id μ →
    let c_bar : Fin d → ℝ := ∫ c, c ∂μ
    ∀ (c_star : Fin d → ℝ),
      ((∀ c_hat, spoRisk S μ c_star ≤ spoRisk S μ c_hat) →
        optSolSet S c_star ⊆ optSolSet S c_bar) ∧
      (((∃ w, optSolSet S c_star = {w}) ∧ optSolSet S c_star ⊆ optSolSet S c_bar) →
        ∀ c_hat, spoRisk S μ c_star ≤ spoRisk S μ c_hat)

/-- Proposition 6: SPO+ Minimizer (as printed). -/
def claim_7 : Prop :=
  ∀ (d : ℕ) (S : Set (Fin d → ℝ)) (w_star : (Fin d → ℝ) → (Fin d → ℝ))
    (μ : MeasureTheory.Measure (Fin d → ℝ)) [MeasureTheory.IsProbabilityMeasure μ],
    S.Nonempty → IsCompact S → Convex ℝ S →
    isOracle S w_star → Measurable w_star →
    MeasureTheory.Integrable id μ →
    μ ≪ MeasureTheory.volume →
    let c_bar : Fin d → ℝ := ∫ c, c ∂μ
    μ.map (fun c => (2 : ℝ) • c_bar - c) = μ →
    (∀ c_hat, spoPlusRisk S w_star μ c_bar ≤ spoPlusRisk S w_star μ c_hat) ∧
    ((interior S).Nonempty →
      ∀ c_hat, (∀ u, spoPlusRisk S w_star μ c_hat ≤ spoPlusRisk S w_star μ u) → c_hat = c_bar)

/-- Proposition 7: Reformulation of ERM for SPO+. -/
def claim_8 : Prop :=
  ∀ (d p m n : ℕ) (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : Fin n → (Fin p → ℝ)) (c : Fin n → (Fin d → ℝ))
    (w_star : (Fin d → ℝ) → (Fin d → ℝ))
    (lam : ℝ) (Ω : Matrix (Fin d) (Fin p) ℝ → ℝ),
    let S : Set (Fin d → ℝ) := {w | ∀ j : Fin m, b j ≤ (A.mulVec w) j}
    S.Nonempty → IsCompact S → isOracle S w_star → 0 < n → 0 ≤ lam →
    ∀ (B : Matrix (Fin d) (Fin p) ℝ),
      let ermObj : ℝ :=
        (1 / (n : ℝ)) * (∑ i : Fin n, spoPlusLoss S w_star (B.mulVec (x i)) (c i)) + lam * Ω B
      let dualObj (ps : Fin n → (Fin m → ℝ)) : ℝ :=
        (1 / (n : ℝ)) * (∑ i : Fin n,
          (-(b ⬝ᵥ ps i) + 2 * matInner (Matrix.vecMulVec (w_star (c i)) (x i)) B - optVal S (c i))) +
        lam * Ω B
      let dualFeas (ps : Fin n → (Fin m → ℝ)) : Prop :=
        ∀ i : Fin n, (∀ j : Fin m, 0 ≤ ps i j) ∧ Aᵀ.mulVec (ps i) = (2 : ℝ) • (B.mulVec (x i)) - c i
      (∀ ps, dualFeas ps → ermObj ≤ dualObj ps) ∧
      (∃ ps, dualFeas ps ∧ dualObj ps = ermObj)

/-- Proposition 8: Subgradient for SPO+ Linear Regression. -/
def claim_9 : Prop :=
  ∀ (d p : ℕ) (S : Set (Fin d → ℝ)) (w_star : (Fin d → ℝ) → (Fin d → ℝ))
    (lam : ℝ) (Ω : Matrix (Fin d) (Fin p) ℝ → ℝ)
    (xi : Fin p → ℝ) (ci : Fin d → ℝ)
    (B Ψ : Matrix (Fin d) (Fin p) ℝ),
    S.Nonempty → IsCompact S → Convex ℝ S → isOracle S w_star →
    0 ≤ lam → isMatSubgrad Ω B Ψ →
    let phi : Matrix (Fin d) (Fin p) ℝ → ℝ :=
      fun M => spoPlusLoss S w_star (M.mulVec xi) ci + lam * Ω M
    isMatSubgrad phi B
      ((2 : ℝ) • Matrix.vecMulVec (w_star ci - w_star ((2 : ℝ) • (B.mulVec xi) - ci)) xi + lam • Ψ)


private lemma continuous_dotProduct_right {d : ℕ} (c : Fin d → ℝ) :
    Continuous (fun w : Fin d → ℝ => c ⬝ᵥ w) := by
  have h1 : (fun w : Fin d → ℝ => c ⬝ᵥ w) = fun w => ∑ i : Fin d, c i * w i := by rfl
  rw [h1]
  fun_prop

private lemma optVal_le {d : ℕ} {S : Set (Fin d → ℝ)} (hK : IsCompact S)
    (c : Fin d → ℝ) {w : Fin d → ℝ} (hw : w ∈ S) :
    optVal S c ≤ c ⬝ᵥ w := by
  have hbdd : BddBelow ((fun u => c ⬝ᵥ u) '' S) := by
    exact (hK.image (continuous_dotProduct_right c)).bddBelow
  exact csInf_le hbdd ⟨w, hw, rfl⟩

private lemma exists_mem_optSolSet {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : S.Nonempty) (hK : IsCompact S) (c : Fin d → ℝ) :

    ∃ w ∈ optSolSet S c, c ⬝ᵥ w = optVal S c := by
  obtain ⟨w, hwS, hwmin⟩ := hK.exists_isMinOn hS (continuous_dotProduct_right c).continuousOn
  have hwopt : w ∈ optSolSet S c := ⟨hwS, fun u hu => hwmin hu⟩
  have hval : c ⬝ᵥ w = optVal S c := by
    apply le_antisymm
    · exact le_csInf (hS.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hwmin hu)
    · exact optVal_le hK c hwS
  exact ⟨w, hwopt, hval⟩

private lemma mem_optSolSet_iff {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : S.Nonempty) (hK : IsCompact S) (c w : Fin d → ℝ) :
    w ∈ optSolSet S c ↔ w ∈ S ∧ c ⬝ᵥ w = optVal S c := by
  constructor
  · intro ⟨hwS, hwmin⟩
    refine ⟨hwS, le_antisymm ?_ (optVal_le hK c hwS)⟩
    exact le_csInf (hS.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hwmin u hu)
  · rintro ⟨hwS, hval⟩
    refine ⟨hwS, fun u hu => ?_⟩
    rw [hval]
    exact optVal_le hK c hu

private lemma optSolSet_compact {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : S.Nonempty) (hK : IsCompact S) (c : Fin d → ℝ) :
    IsCompact (optSolSet S c) := by
  have heq : optSolSet S c = S ∩ {w | c ⬝ᵥ w = optVal S c} := by
    ext w; exact mem_optSolSet_iff hS hK c w
  rw [heq]
  exact hK.inter_right (isClosed_eq (continuous_dotProduct_right c) continuous_const)

private lemma optSolSet_nonempty {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : S.Nonempty) (hK : IsCompact S) (c : Fin d → ℝ) :
    (optSolSet S c).Nonempty := by
  obtain ⟨w, hw, _⟩ := exists_mem_optSolSet hS hK c
  exact ⟨w, hw⟩

private lemma le_supportFun {d : ℕ} {S : Set (Fin d → ℝ)} (hK : IsCompact S)
    (c : Fin d → ℝ) {w : Fin d → ℝ} (hw : w ∈ S) :
    c ⬝ᵥ w ≤ supportFun S c := by
  have hbdd : BddAbove ((fun u => c ⬝ᵥ u) '' S) :=
    (hK.image (continuous_dotProduct_right c)).bddAbove
  exact le_csSup hbdd ⟨w, hw, rfl⟩

private lemma supportFun_le {d : ℕ} {S : Set (Fin d → ℝ)} (hS : S.Nonempty)
    (c : Fin d → ℝ) {M : ℝ} (hM : ∀ w ∈ S, c ⬝ᵥ w ≤ M) :
    supportFun S c ≤ M := by
  exact csSup_le (hS.image _) (by rintro _ ⟨w, hw, rfl⟩; exact hM w hw)

private lemma supportFun_eq_oracle {d : ℕ} {S : Set (Fin d → ℝ)}
    {w_star : (Fin d → ℝ) → (Fin d → ℝ)}
    (hS : S.Nonempty) (hK : IsCompact S) (ho : isOracle S w_star) (v : Fin d → ℝ) :
    supportFun S v = v ⬝ᵥ w_star (-v) := by
  have hmem : w_star (-v) ∈ optSolSet S (-v) := ho (-v)
  have hle : ∀ w ∈ S, v ⬝ᵥ w ≤ v ⬝ᵥ w_star (-v) := by
    intro w hw
    have h1 := hmem.2 w hw
    have h2 : (-v) ⬝ᵥ w_star (-v) = -(v ⬝ᵥ w_star (-v)) := neg_dotProduct v (w_star (-v))
    have h3 : (-v) ⬝ᵥ w = -(v ⬝ᵥ w) := neg_dotProduct v w
    linarith
  exact le_antisymm (supportFun_le hS v hle) (le_supportFun hK v hmem.1)

private lemma dotProduct_sub_smul {d : ℕ} (a b w : Fin d → ℝ) (t : ℝ) :
    (a - t • b) ⬝ᵥ w = a ⬝ᵥ w - t * (b ⬝ᵥ w) := by
  norm_num

private lemma matInner_vecMulVec {d p : ℕ} (u : Fin d → ℝ) (x : Fin p → ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) :
    matInner (Matrix.vecMulVec u x) B = u ⬝ᵥ (B.mulVec x) := by
  simp only [matInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma binSet_nonempty :
    ({w : Fin 1 → ℝ | (-1 / 2 : ℝ) ≤ w 0 ∧ w 0 ≤ 1 / 2}).Nonempty :=
  ⟨fun _ => 0, by norm_num⟩

private lemma binSet_compact :
    IsCompact ({w : Fin 1 → ℝ | (-1 / 2 : ℝ) ≤ w 0 ∧ w 0 ≤ 1 / 2}) := by
  have heq : {w : Fin 1 → ℝ | (-1 / 2 : ℝ) ≤ w 0 ∧ w 0 ≤ 1 / 2} =
      Set.univ.pi (fun _ : Fin 1 => Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
      Fin.forall_fin_one]
  rw [heq]
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have h1 := h 1 1 (Or.inr rfl)
  set S : Set (Fin 1 → ℝ) := {w : Fin 1 → ℝ | (-1 / 2 : ℝ) ≤ w 0 ∧ w 0 ≤ 1 / 2}
  have hS_opt : optSolSet S (fun _ => (1 : ℝ)) = {fun _ => (-1 / 2 : ℝ)} := by
    ext w
    simp only [optSolSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, dotProduct,
      Fin.sum_univ_one, one_mul]
    constructor
    · rintro ⟨⟨hwl, _⟩, hmin⟩
      have hle := hmin (fun _ => (-1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
      funext i
      rw [Fin.eq_zero i]
      linarith
    · rintro rfl
      refine ⟨⟨by norm_num, by norm_num⟩, fun u hu => hu.1⟩
  have hval : optVal S (fun _ => (1 : ℝ)) = -1 / 2 := by
    have hmem : (fun _ : Fin 1 => (-1 / 2 : ℝ)) ∈ optSolSet S (fun _ => (1 : ℝ)) := by
      rw [hS_opt]; rfl
    have heq := (mem_optSolSet_iff binSet_nonempty binSet_compact (fun _ => (1 : ℝ)) _).mp hmem
    have hdot : (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (fun _ : Fin 1 => (-1 / 2 : ℝ)) = -1 / 2 := by
      simp [dotProduct]
    change optVal {w : Fin 1 → ℝ | (-1 / 2 : ℝ) ≤ w 0 ∧ w 0 ≤ 1 / 2} _ = _
    linarith [heq.2]
  have hloss : spoLoss S (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) = 0 := by
    simp only [spoLoss, hS_opt, hval, Set.image_singleton, csSup_singleton, dotProduct,
      Fin.sum_univ_one]
    ring
  have hrhs : (if realSgn (1 : ℝ) = (1 : ℝ) then (1 : ℝ) else 0) = 1 := by
    simp [realSgn]
  linarith

theorem prove_claim_3 : claim_3 := by
  intro d S w_star hS hK hConv ho c
  refine ⟨?_, ?_, ?_⟩
  · intro c_hat
    have hW_ne := optSolSet_nonempty hS hK c_hat
    have hle : sSup ((fun w => c ⬝ᵥ w) '' optSolSet S c_hat) ≤
        supportFun S (c - (2 : ℝ) • c_hat) + 2 * (c_hat ⬝ᵥ w_star c) := by
      apply csSup_le (hW_ne.image _)
      rintro _ ⟨w, hw, rfl⟩
      have h1 : (c - (2 : ℝ) • c_hat) ⬝ᵥ w ≤ supportFun S (c - (2 : ℝ) • c_hat) :=
        le_supportFun hK _ hw.1
      have h2 : c_hat ⬝ᵥ w ≤ c_hat ⬝ᵥ w_star c := hw.2 (w_star c) (ho c).1
      rw [dotProduct_sub_smul] at h1
      linarith
    unfold spoLoss spoPlusLoss
    linarith
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have hsup : supportFun S (c - (2 : ℝ) • (a • x + b • y)) ≤
        a * supportFun S (c - (2 : ℝ) • x) + b * supportFun S (c - (2 : ℝ) • y) := by
      apply supportFun_le hS
      intro w hw
      have hx : (c - (2 : ℝ) • x) ⬝ᵥ w ≤ supportFun S (c - (2 : ℝ) • x) := le_supportFun hK _ hw
      have hy : (c - (2 : ℝ) • y) ⬝ᵥ w ≤ supportFun S (c - (2 : ℝ) • y) := le_supportFun hK _ hw
      have hlin : (c - (2 : ℝ) • (a • x + b • y)) ⬝ᵥ w =
          a * ((c - (2 : ℝ) • x) ⬝ᵥ w) + b * ((c - (2 : ℝ) • y) ⬝ᵥ w) := by
        simp only [sub_dotProduct, smul_dotProduct, add_dotProduct, smul_eq_mul]
        have hcw : (a + b) * (c ⬝ᵥ w) = c ⬝ᵥ w := by rw [hab, one_mul]
        linarith
      rw [hlin]
      nlinarith
    have hdot : (a • x + b • y) ⬝ᵥ w_star c = a * (x ⬝ᵥ w_star c) + b * (y ⬝ᵥ w_star c) := by simp [add_dotProduct, smul_dotProduct]
    simp only [spoPlusLoss, smul_eq_mul]
    rw [hdot]
    have hopt : (a + b) * optVal S c = optVal S c := by rw [hab, one_mul]
    linarith
  · intro c_hat c_tilde
    have h1 : supportFun S (c - (2 : ℝ) • c_hat) =
        (c - (2 : ℝ) • c_hat) ⬝ᵥ w_star ((2 : ℝ) • c_hat - c) := by
      have hneg : -((c - (2 : ℝ) • c_hat)) = (2 : ℝ) • c_hat - c := by abel
      rw [supportFun_eq_oracle hS hK ho, hneg]
    have h2 : (c - (2 : ℝ) • c_tilde) ⬝ᵥ w_star ((2 : ℝ) • c_hat - c) ≤
        supportFun S (c - (2 : ℝ) • c_tilde) :=
      le_supportFun hK _ (ho ((2 : ℝ) • c_hat - c)).1
    have h3 : ((2 : ℝ) • (w_star c - w_star ((2 : ℝ) • c_hat - c))) ⬝ᵥ (c_tilde - c_hat) =
        2 * (c_tilde ⬝ᵥ w_star c) - 2 * (c_hat ⬝ᵥ w_star c) +
        (c - (2 : ℝ) • c_tilde) ⬝ᵥ w_star ((2 : ℝ) • c_hat - c) -
        (c - (2 : ℝ) • c_hat) ⬝ᵥ w_star ((2 : ℝ) • c_hat - c) := by
      simp only [dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    unfold spoPlusLoss
    linarith

theorem prove_claim_4 : claim_4 := by
  intro w_star ho c_hat c hc
  set S : Set (Fin 1 → ℝ) := {w : Fin 1 → ℝ | (-1 / 2 : ℝ) ≤ w 0 ∧ w 0 ≤ 1 / 2}
  have hsup : ∀ v : ℝ, supportFun S (fun _ => v) = (1 / 2 : ℝ) * |v| := by
    intro v
    apply le_antisymm
    · apply supportFun_le binSet_nonempty
      intro w hw
      simp only [dotProduct, Fin.sum_univ_one]
      have habs : |w 0| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
      calc v * w 0 ≤ |v * w 0| := le_abs_self _
        _ = |v| * |w 0| := abs_mul v (w 0)
        _ ≤ |v| * (1 / 2) := mul_le_mul_of_nonneg_left habs (abs_nonneg v)
        _ = 1 / 2 * |v| := by ring
    · by_cases hv : 0 ≤ v
      · have hmem : (fun _ : Fin 1 => (1 / 2 : ℝ)) ∈ S := ⟨by norm_num, by norm_num⟩
        have hle : (fun _ : Fin 1 => v) ⬝ᵥ (fun _ => (1 / 2 : ℝ)) ≤ supportFun S (fun _ => v) :=
          le_supportFun binSet_compact (fun _ => v) hmem
        simp only [dotProduct, Fin.sum_univ_one] at hle
        rw [abs_of_nonneg hv]
        linarith
      · have hmem : (fun _ : Fin 1 => (-1 / 2 : ℝ)) ∈ S := ⟨by norm_num, by norm_num⟩
        have hle : (fun _ : Fin 1 => v) ⬝ᵥ (fun _ => (-1 / 2 : ℝ)) ≤ supportFun S (fun _ => v) :=
          le_supportFun binSet_compact (fun _ => v) hmem
        simp only [dotProduct, Fin.sum_univ_one] at hle
        rw [abs_of_neg (lt_of_not_ge hv)]
        linarith
  have hw_c : w_star (fun _ => c) 0 = -c / 2 := by
    have hmem := ho (fun _ => c)
    rcases hc with rfl | rfl
    · have hle := hmem.2 (fun _ => (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
      simp only [dotProduct, Fin.sum_univ_one] at hle
      have hhi : w_star (fun _ => (-1 : ℝ)) 0 ≤ 1 / 2 := hmem.1.2
      linarith
    · have hle := hmem.2 (fun _ => (-1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
      simp only [dotProduct, Fin.sum_univ_one] at hle
      have hlo : -1 / 2 ≤ w_star (fun _ => (1 : ℝ)) 0 := hmem.1.1
      linarith
  have hval : optVal S (fun _ => c) = -1 / 2 := by
    have hmem : w_star (fun _ => c) ∈ S ∧ (fun _ : Fin 1 => c) ⬝ᵥ w_star (fun _ => c) = optVal S (fun _ => c) :=
      (mem_optSolSet_iff binSet_nonempty binSet_compact (fun _ => c) _).mp (ho (fun _ => c))
    simp only [dotProduct, Fin.sum_univ_one, hw_c] at hmem
    rcases hc with rfl | rfl <;> linarith [hmem.2]
  have hfun : (fun _ : Fin 1 => c) - (2 : ℝ) • (fun _ : Fin 1 => c_hat) = fun _ => c - 2 * c_hat := by
    funext i; simp
  have habs_eq : |c - 2 * c_hat| = |1 - 2 * c * c_hat| := by
    rcases hc with rfl | rfl
    · rw [show (-1 : ℝ) - 2 * c_hat = -(1 - 2 * (-1) * c_hat) by ring, abs_neg]
    · ring_nf
  simp only [spoPlusLoss, hfun, hsup, hval, dotProduct, Fin.sum_univ_one, hw_c, habs_eq]
  rcases le_or_gt 0 (1 - 2 * c * c_hat) with h | h
  · rw [abs_of_nonneg h, max_eq_right h]; ring
  · rw [abs_of_neg h, max_eq_left (le_of_lt h)]; ring

theorem prove_claim_9 : claim_9 := by
  intro d p S w_star lam Ω xi ci B Ψ hS hK hConv ho hlam hΨ phi B'
  have hsub := (prove_claim_3 d S w_star hS hK hConv ho ci).2.2 (B.mulVec xi) (B'.mulVec xi)
  have hmat : matInner ((2 : ℝ) • Matrix.vecMulVec (w_star ci - w_star ((2 : ℝ) • (B.mulVec xi) - ci)) xi + lam • Ψ) (B' - B) =
      ((2 : ℝ) • (w_star ci - w_star ((2 : ℝ) • (B.mulVec xi) - ci))) ⬝ᵥ (B'.mulVec xi - B.mulVec xi) +
      lam * matInner Ψ (B' - B) := by
    have hmul : (B' - B).mulVec xi = B'.mulVec xi - B.mulVec xi := Matrix.sub_mulVec B' B xi
    have hlin : matInner ((2 : ℝ) • Matrix.vecMulVec (w_star ci - w_star ((2 : ℝ) • (B.mulVec xi) - ci)) xi + lam • Ψ) (B' - B) =
        2 * matInner (Matrix.vecMulVec (w_star ci - w_star ((2 : ℝ) • (B.mulVec xi) - ci)) xi) (B' - B) +
        lam * matInner Ψ (B' - B) := by
      simp only [matInner, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul,
        Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    rw [hlin, matInner_vecMulVec, hmul, smul_dotProduct, smul_eq_mul]
  have hΩ := hΨ B'
  dsimp only [phi]
  nlinarith

theorem prove_claim_2 : claim_2 := by
  intro d S hS hK hConv c_hat c
  let q : ℝ → ℝ := fun α =>
    sSup ((fun w => c ⬝ᵥ w - α * (c_hat ⬝ᵥ w)) '' S) + α * optVal S c_hat
  have hcont_lin : ∀ α : ℝ, Continuous (fun w : Fin d → ℝ => c ⬝ᵥ w - α * (c_hat ⬝ᵥ w)) := by
    intro α
    exact (continuous_dotProduct_right c).sub (continuous_const.mul (continuous_dotProduct_right c_hat))
  have hq_ge : ∀ α : ℝ, ∀ w ∈ S, c ⬝ᵥ w + α * (optVal S c_hat - c_hat ⬝ᵥ w) ≤ q α := by
    intro α w hw
    have hbdd : BddAbove ((fun u => c ⬝ᵥ u - α * (c_hat ⬝ᵥ u)) '' S) :=
      (hK.image (hcont_lin α)).bddAbove
    have hle : c ⬝ᵥ w - α * (c_hat ⬝ᵥ w) ≤ sSup ((fun u => c ⬝ᵥ u - α * (c_hat ⬝ᵥ u)) '' S) :=
      le_csSup hbdd ⟨w, hw, rfl⟩
    dsimp only [q]
    linarith
  have hanti : Antitone q := by
    intro α β hαβ
    have hsup_le : sSup ((fun w => c ⬝ᵥ w - β * (c_hat ⬝ᵥ w)) '' S) ≤ q α - β * optVal S c_hat := by
      apply csSup_le (hS.image _)
      rintro _ ⟨w, hw, rfl⟩
      have hopt : optVal S c_hat ≤ c_hat ⬝ᵥ w := optVal_le hK c_hat hw
      have h1 := hq_ge α w hw
      nlinarith
    dsimp only [q]
    linarith
  refine ⟨hanti, ?_⟩
  let M : ℝ := sSup ((fun w => c ⬝ᵥ w) '' optSolSet S c_hat)
  have hM_le : ∀ α : ℝ, M ≤ q α := by
    intro α
    apply csSup_le ((optSolSet_nonempty hS hK c_hat).image _)
    rintro _ ⟨w, hw, rfl⟩
    have hweq := ((mem_optSolSet_iff hS hK c_hat w).mp hw).2
    have h1 := hq_ge α w hw.1
    rw [hweq, sub_self, mul_zero, add_zero] at h1
    exact h1
  have hM_bdd : BddAbove ((fun w => c ⬝ᵥ w) '' optSolSet S c_hat) :=
    ((optSolSet_compact hS hK c_hat).image (continuous_dotProduct_right c)).bddAbove
  have htend_q : Filter.Tendsto q Filter.atTop (nhds M) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hex : ∃ n : ℕ, q (n : ℝ) ≤ M + ε / 2 := by
      by_contra hno
      push Not at hno
      have hmax : ∀ n : ℕ, ∃ w ∈ S,
          c ⬝ᵥ w - (n : ℝ) * (c_hat ⬝ᵥ w) =
            sSup ((fun u => c ⬝ᵥ u - (n : ℝ) * (c_hat ⬝ᵥ u)) '' S) := by
        intro n
        obtain ⟨w, hwS, hwmax⟩ := hK.exists_isMaxOn hS (hcont_lin (n : ℝ)).continuousOn
        refine ⟨w, hwS, le_antisymm ?_ ?_⟩
        · exact le_csSup (hK.image (hcont_lin (n : ℝ))).bddAbove ⟨w, hwS, rfl⟩
        · exact csSup_le (hS.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hwmax hu)
      choose ws hwsS hwsEq using hmax
      obtain ⟨w0, hw0S, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq hwsS
      have hq_eq : ∀ n : ℕ, q (n : ℝ) = c ⬝ᵥ ws n + (n : ℝ) * (optVal S c_hat - c_hat ⬝ᵥ ws n) := by
        intro n
        dsimp only [q]
        rw [← hwsEq n]
        ring
      have hopt_zero : c_hat ⬝ᵥ w0 - optVal S c_hat = 0 := by
        have hdiff_tend : Filter.Tendsto (fun k => c_hat ⬝ᵥ ws (φ k) - optVal S c_hat)
            Filter.atTop (nhds (c_hat ⬝ᵥ w0 - optVal S c_hat)) :=
          ((continuous_dotProduct_right c_hat).continuousAt.tendsto.comp hφ_tend).sub tendsto_const_nhds
        have hnum_tend : Filter.Tendsto (fun k => c ⬝ᵥ ws (φ k) - (M + ε / 2))
            Filter.atTop (nhds (c ⬝ᵥ w0 - (M + ε / 2))) :=
          ((continuous_dotProduct_right c).continuousAt.tendsto.comp hφ_tend).sub tendsto_const_nhds
        have hφ_atTop : Filter.Tendsto (fun k : ℕ => (φ k : ℝ)) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
        have hub_tend : Filter.Tendsto (fun k => (c ⬝ᵥ ws (φ k) - (M + ε / 2)) / (φ k : ℝ))
            Filter.atTop (nhds 0) :=
          hnum_tend.div_atTop hφ_atTop
        have hsq : Filter.Tendsto (fun k => c_hat ⬝ᵥ ws (φ k) - optVal S c_hat)
            Filter.atTop (nhds 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_tend ?_ ?_
          · exact Filter.Eventually.of_forall fun k =>
              sub_nonneg.mpr (optVal_le hK c_hat (hwsS (φ k)))
          · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
            have hφpos : (0 : ℝ) < (φ k : ℝ) := by
              have h1 : 1 ≤ φ k := le_trans hk (hφ_mono.id_le k)
              exact_mod_cast (show 0 < φ k by omega)
            have hgt := hno (φ k)
            rw [hq_eq (φ k)] at hgt
            rw [le_div_iff₀ hφpos]
            nlinarith
        exact tendsto_nhds_unique hdiff_tend hsq
      have hw0_opt : w0 ∈ optSolSet S c_hat :=
        (mem_optSolSet_iff hS hK c_hat w0).mpr ⟨hw0S, by linarith⟩
      have hw0_le_M : c ⬝ᵥ w0 ≤ M := le_csSup hM_bdd ⟨w0, hw0_opt, rfl⟩
      have hc_tend : Filter.Tendsto (fun k => c ⬝ᵥ ws (φ k)) Filter.atTop (nhds (c ⬝ᵥ w0)) :=
        (continuous_dotProduct_right c).continuousAt.tendsto.comp hφ_tend
      have hc_ge : ∀ k, M + ε / 2 ≤ c ⬝ᵥ ws (φ k) := by
        intro k
        have hgt := hno (φ k)
        rw [hq_eq (φ k)] at hgt
        have hopt := optVal_le hK c_hat (hwsS (φ k))
        have hnn : (0 : ℝ) ≤ (φ k : ℝ) := Nat.cast_nonneg (φ k)
        nlinarith
      have hlim_ge : M + ε / 2 ≤ c ⬝ᵥ w0 := ge_of_tendsto hc_tend (Filter.Eventually.of_forall hc_ge)
      linarith
    obtain ⟨N, hN⟩ := hex
    refine ⟨(N : ℝ), fun α hα => ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hM_le α))]
    have hq_le : q α ≤ q (N : ℝ) := hanti hα
    linarith
  have htend_sub : Filter.Tendsto (fun α => q α - optVal S c) Filter.atTop (nhds (M - optVal S c)) :=
    htend_q.sub tendsto_const_nhds
  exact htend_sub


private lemma abs_dotProduct_le {d : ℕ} (c w : Fin d → ℝ) :
    |c ⬝ᵥ w| ≤ (d : ℝ) * ‖c‖ * ‖w‖ := by
  calc |c ⬝ᵥ w| = |∑ i : Fin d, c i * w i| := rfl
    _ ≤ ∑ i : Fin d, |c i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ‖c‖ * ‖w‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm c i) (norm_le_pi_norm w i) (abs_nonneg _) (norm_nonneg _)
    _ = (d : ℝ) * ‖c‖ * ‖w‖ := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma exists_norm_bound {d : ℕ} {S : Set (Fin d → ℝ)} (hK : IsCompact S) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ w ∈ S, ‖w‖ ≤ R := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Fin d → ℝ)
  refine ⟨max R 0, le_max_right _ _, fun w hw => ?_⟩
  have hmem := hR hw
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact le_trans hmem (le_max_left _ _)

private lemma abs_supportFun_sub_le {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : S.Nonempty) (hK : IsCompact S) {R : ℝ} (hR : ∀ w ∈ S, ‖w‖ ≤ R)
    (c1 c2 : Fin d → ℝ) :
    |supportFun S c1 - supportFun S c2| ≤ (d : ℝ) * R * ‖c1 - c2‖ := by
  have h12 : supportFun S c1 - supportFun S c2 ≤ (d : ℝ) * R * ‖c1 - c2‖ := by
    have hsup : supportFun S c1 ≤ supportFun S c2 + (d : ℝ) * R * ‖c1 - c2‖ := by
      apply supportFun_le hS
      intro w hw
      have h2 := le_supportFun hK c2 hw
      have hdiff : c1 ⬝ᵥ w - c2 ⬝ᵥ w = (c1 - c2) ⬝ᵥ w := (sub_dotProduct c1 c2 w).symm
      have habs : |(c1 - c2) ⬝ᵥ w| ≤ (d : ℝ) * ‖c1 - c2‖ * ‖w‖ := abs_dotProduct_le (c1 - c2) w
      have hbd : (d : ℝ) * ‖c1 - c2‖ * ‖w‖ ≤ (d : ℝ) * R * ‖c1 - c2‖ := by
        have hdn : (0 : ℝ) ≤ (d : ℝ) * ‖c1 - c2‖ := by positivity
        calc (d : ℝ) * ‖c1 - c2‖ * ‖w‖ ≤ (d : ℝ) * ‖c1 - c2‖ * R := mul_le_mul_of_nonneg_left (hR w hw) hdn
          _ = (d : ℝ) * R * ‖c1 - c2‖ := by ring
      have hle := le_trans (le_abs_self _) (le_trans habs hbd)
      linarith
    linarith
  have h21 : supportFun S c2 - supportFun S c1 ≤ (d : ℝ) * R * ‖c1 - c2‖ := by
    have hsup : supportFun S c2 ≤ supportFun S c1 + (d : ℝ) * R * ‖c2 - c1‖ := by
      apply supportFun_le hS
      intro w hw
      have h1 := le_supportFun hK c1 hw
      have hdiff : c2 ⬝ᵥ w - c1 ⬝ᵥ w = (c2 - c1) ⬝ᵥ w := (sub_dotProduct c2 c1 w).symm
      have habs : |(c2 - c1) ⬝ᵥ w| ≤ (d : ℝ) * ‖c2 - c1‖ * ‖w‖ := abs_dotProduct_le (c2 - c1) w
      have hbd : (d : ℝ) * ‖c2 - c1‖ * ‖w‖ ≤ (d : ℝ) * R * ‖c2 - c1‖ := by
        have hdn : (0 : ℝ) ≤ (d : ℝ) * ‖c2 - c1‖ := by positivity
        calc (d : ℝ) * ‖c2 - c1‖ * ‖w‖ ≤ (d : ℝ) * ‖c2 - c1‖ * R := mul_le_mul_of_nonneg_left (hR w hw) hdn
          _ = (d : ℝ) * R * ‖c2 - c1‖ := by ring
      have hle := le_trans (le_abs_self _) (le_trans habs hbd)
      linarith
    rw [norm_sub_rev] at hsup
    linarith
  exact abs_le.mpr ⟨by linarith, h12⟩

private lemma continuous_supportFun {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : S.Nonempty) (hK : IsCompact S) :
    Continuous (fun c : Fin d → ℝ => supportFun S c) := by
  obtain ⟨R, hR0, hR⟩ := exists_norm_bound hK
  rw [Metric.continuous_iff]
  intro c ε hε
  refine ⟨ε / ((d : ℝ) * R + 1), by positivity, fun c' hc' => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hc'
  have hle := abs_supportFun_sub_le hS hK hR c' c
  have hpos : (0 : ℝ) < (d : ℝ) * R + 1 := by positivity
  have h1 : (d : ℝ) * R * ‖c' - c‖ ≤ ((d : ℝ) * R + 1) * ‖c' - c‖ := by
    have : (0 : ℝ) ≤ ‖c' - c‖ := norm_nonneg _
    nlinarith
  have h2 : ((d : ℝ) * R + 1) * ‖c' - c‖ < ε := by
    have hmul := (lt_div_iff₀' hpos).mp hc'
    linarith
  linarith

private lemma optVal_eq_neg_supportFun {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : S.Nonempty) (hK : IsCompact S) (c : Fin d → ℝ) :
    optVal S c = -supportFun S (-c) := by
  apply le_antisymm
  · have hsup : supportFun S (-c) ≤ -optVal S c := by
      apply supportFun_le hS
      intro w hw
      rw [neg_dotProduct]
      linarith [optVal_le hK c hw]
    linarith
  · obtain ⟨w, hwS, hweq⟩ := exists_mem_optSolSet hS hK c
    have hle : (-c) ⬝ᵥ w ≤ supportFun S (-c) := le_supportFun hK (-c) hwS.1
    rw [neg_dotProduct] at hle
    linarith

private lemma continuous_optVal {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : S.Nonempty) (hK : IsCompact S) :
    Continuous (fun c : Fin d → ℝ => optVal S c) := by
  have heq : (fun c : Fin d → ℝ => optVal S c) = fun c => -supportFun S (-c) := by
    funext c; exact optVal_eq_neg_supportFun hS hK c
  rw [heq]
  exact ((continuous_supportFun hS hK).comp continuous_neg).neg

private lemma abs_supportFun_le {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : S.Nonempty) (hK : IsCompact S) {R : ℝ} (hR : ∀ w ∈ S, ‖w‖ ≤ R) (c : Fin d → ℝ) :
    |supportFun S c| ≤ (d : ℝ) * R * ‖c‖ := by
  have h0 : supportFun S 0 = 0 := by
    apply le_antisymm
    · exact supportFun_le hS 0 fun w _ => by simp
    · obtain ⟨w, hw⟩ := hS
      have hle := le_supportFun hK 0 hw
      simpa using hle
  have hsub := abs_supportFun_sub_le hS hK hR c 0
  simpa [h0] using hsub

private lemma integrable_supportFun {d : ℕ} {S : Set (Fin d → ℝ)}
    {μ : MeasureTheory.Measure (Fin d → ℝ)}
    (hS : S.Nonempty) (hK : IsCompact S) (hμ : MeasureTheory.Integrable id μ) :
    MeasureTheory.Integrable (fun c => supportFun S c) μ := by
  obtain ⟨R, hR0, hR⟩ := exists_norm_bound hK
  refine MeasureTheory.Integrable.mono' (hμ.norm.const_mul ((d : ℝ) * R))
    (continuous_supportFun hS hK).aestronglyMeasurable ?_
  filter_upwards with c
  rw [Real.norm_eq_abs]
  exact abs_supportFun_le hS hK hR c

private lemma integrable_optVal {d : ℕ} {S : Set (Fin d → ℝ)}
    {μ : MeasureTheory.Measure (Fin d → ℝ)}
    (hS : S.Nonempty) (hK : IsCompact S) (hμ : MeasureTheory.Integrable id μ) :
    MeasureTheory.Integrable (fun c => optVal S c) μ := by
  obtain ⟨R, hR0, hR⟩ := exists_norm_bound hK
  refine MeasureTheory.Integrable.mono' (hμ.norm.const_mul ((d : ℝ) * R))
    (continuous_optVal hS hK).aestronglyMeasurable ?_
  filter_upwards with c
  rw [Real.norm_eq_abs, optVal_eq_neg_supportFun hS hK c, abs_neg]
  simpa [norm_neg] using abs_supportFun_le hS hK hR (-c)

private lemma spoLoss_nonneg {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : S.Nonempty) (hK : IsCompact S) (c_hat c : Fin d → ℝ) :
    0 ≤ spoLoss S c_hat c := by
  obtain ⟨w, hw⟩ := optSolSet_nonempty hS hK c_hat
  have hbdd : BddAbove ((fun u => c ⬝ᵥ u) '' optSolSet S c_hat) :=
    ((optSolSet_compact hS hK c_hat).image (continuous_dotProduct_right c)).bddAbove
  have h1 : c ⬝ᵥ w ≤ sSup ((fun u => c ⬝ᵥ u) '' optSolSet S c_hat) := le_csSup hbdd ⟨w, hw, rfl⟩
  have h2 : optVal S c ≤ c ⬝ᵥ w := optVal_le hK c hw.1
  unfold spoLoss
  linarith

private lemma integral_dotProduct_right {d : ℕ}
    {μ : MeasureTheory.Measure (Fin d → ℝ)}
    (hμ : MeasureTheory.Integrable id μ) (w : Fin d → ℝ) :
    ∫ c, c ⬝ᵥ w ∂μ = (∫ c, c ∂μ) ⬝ᵥ w := by
  let L : (Fin d → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun c => c ⬝ᵥ w
        map_add' := fun x y => add_dotProduct x y w
        map_smul' := fun r x => by simp [smul_dotProduct] }
  exact L.integral_comp_comm hμ

private lemma integrable_dotProduct_right {d : ℕ}
    {μ : MeasureTheory.Measure (Fin d → ℝ)}
    (hμ : MeasureTheory.Integrable id μ) (w : Fin d → ℝ) :
    MeasureTheory.Integrable (fun c => c ⬝ᵥ w) μ := by
  let L : (Fin d → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun c => c ⬝ᵥ w
        map_add' := fun x y => add_dotProduct x y w
        map_smul' := fun r x => by simp [smul_dotProduct] }
  exact L.integrable_comp hμ

private lemma exists_exposed_near_optVal {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : S.Nonempty) (hK : IsCompact S) (c_bar : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c_tilde w0 : Fin d → ℝ), optSolSet S c_tilde = {w0} ∧ c_bar ⬝ᵥ w0 ≤ optVal S c_bar + ε := by
  have hcont_sq : Continuous (fun w : Fin d → ℝ => w ⬝ᵥ w) := by
    have : (fun w : Fin d → ℝ => w ⬝ᵥ w) = fun w => ∑ i : Fin d, w i * w i := rfl
    rw [this]; fun_prop
  obtain ⟨wM, hwMS, hwMmax⟩ := hK.exists_isMaxOn hS hcont_sq.continuousOn
  set R : ℝ := wM ⬝ᵥ wM
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => mul_self_nonneg (wM i)
  have hR : ∀ w ∈ S, w ⬝ᵥ w ≤ R := fun w hw => hwMmax hw
  set t : ℝ := (R + 1) / (2 * ε)
  have ht : 0 < t := by positivity
  set x0 : Fin d → ℝ := t • c_bar
  have hcont_dist : Continuous (fun w : Fin d → ℝ => (w - x0) ⬝ᵥ (w - x0)) := by
    have : (fun w : Fin d → ℝ => (w - x0) ⬝ᵥ (w - x0)) = fun w => ∑ i : Fin d, (w i - x0 i) * (w i - x0 i) := rfl
    rw [this]; fun_prop
  obtain ⟨w0, hw0S, hw0max⟩ := hK.exists_isMaxOn hS hcont_dist.continuousOn
  refine ⟨x0 - w0, w0, ?_, ?_⟩
  · ext w
    simp only [optSolSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    have hident : ∀ u : Fin d → ℝ,
        2 * ((x0 - w0) ⬝ᵥ u - (x0 - w0) ⬝ᵥ w0) =
          (u - w0) ⬝ᵥ (u - w0) + (w0 - x0) ⬝ᵥ (w0 - x0) - (u - x0) ⬝ᵥ (u - x0) := by
      intro u
      simp only [dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    constructor
    · rintro ⟨hwS, hmin⟩
      have hle1 : (x0 - w0) ⬝ᵥ w ≤ (x0 - w0) ⬝ᵥ w0 := hmin w0 hw0S
      have hle2 : (w - x0) ⬝ᵥ (w - x0) ≤ (w0 - x0) ⬝ᵥ (w0 - x0) := hw0max hwS
      have hid := hident w
      have hsq0 : (w - w0) ⬝ᵥ (w - w0) ≤ 0 := by linarith
      have hsq_nn : 0 ≤ (w - w0) ⬝ᵥ (w - w0) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have hsq_eq : ∑ i : Fin d, (w i - w0 i) * (w i - w0 i) = 0 := le_antisymm hsq0 hsq_nn
      funext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (w j - w0 j)).mp
        hsq_eq i (Finset.mem_univ i)
      have hdiff : w i - w0 i = 0 := mul_self_eq_zero.mp hi
      linarith
    · intro hw_eq
      rw [hw_eq]
      refine ⟨hw0S, fun u hu => ?_⟩
      have hid := hident u
      have hle2 : (u - x0) ⬝ᵥ (u - x0) ≤ (w0 - x0) ⬝ᵥ (w0 - x0) := hw0max hu
      have hsq_nn : 0 ≤ (u - w0) ⬝ᵥ (u - w0) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      linarith
  · obtain ⟨w_bar, hw_bar_opt, hw_bar_val⟩ := exists_mem_optSolSet hS hK c_bar
    have hmax : (w_bar - x0) ⬝ᵥ (w_bar - x0) ≤ (w0 - x0) ⬝ᵥ (w0 - x0) := hw0max hw_bar_opt.1
    have hexp : ∀ u : Fin d → ℝ, (u - x0) ⬝ᵥ (u - x0) = u ⬝ᵥ u - 2 * t * (c_bar ⬝ᵥ u) + x0 ⬝ᵥ x0 := by
      intro u
      simp only [dotProduct, x0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hexp w_bar, hexp w0, hw_bar_val] at hmax
    have hwb_nn : 0 ≤ w_bar ⬝ᵥ w_bar := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hw0_le : w0 ⬝ᵥ w0 ≤ R := hR w0 hw0S
    have ht_eq : 2 * t * ε = R + 1 := by
      dsimp only [t]
      field_simp
    nlinarith

theorem prove_claim_6 : claim_6 := by
  intro d S μ hprob hS hK hConv hμ c_bar c_star
  have hopt_int : MeasureTheory.Integrable (fun c => optVal S c) μ := integrable_optVal hS hK hμ
  have hsup_int : ∀ c_hat : Fin d → ℝ,
      MeasureTheory.Integrable (fun c => sSup ((fun w => c ⬝ᵥ w) '' optSolSet S c_hat)) μ := by
    intro c_hat
    exact integrable_supportFun (optSolSet_nonempty hS hK c_hat) (optSolSet_compact hS hK c_hat) hμ
  have hjensen : ∀ c_hat : Fin d → ℝ, ∀ w ∈ optSolSet S c_hat,
      c_bar ⬝ᵥ w - ∫ c, optVal S c ∂μ ≤ spoRisk S μ c_hat := by
    intro c_hat w hw
    have hle : ∫ c, c ⬝ᵥ w ∂μ ≤ ∫ c, sSup ((fun u => c ⬝ᵥ u) '' optSolSet S c_hat) ∂μ := by
      apply MeasureTheory.integral_mono (integrable_dotProduct_right hμ w) (hsup_int c_hat)
      intro c
      exact le_supportFun (optSolSet_compact hS hK c_hat) c hw
    rw [integral_dotProduct_right hμ w] at hle
    have hsub : spoRisk S μ c_hat =
        (∫ c, sSup ((fun u => c ⬝ᵥ u) '' optSolSet S c_hat) ∂μ) - ∫ c, optVal S c ∂μ :=
      MeasureTheory.integral_sub (hsup_int c_hat) hopt_int
    linarith
  have hsing : ∀ (c_hat w0 : Fin d → ℝ), optSolSet S c_hat = {w0} →
      spoRisk S μ c_hat = c_bar ⬝ᵥ w0 - ∫ c, optVal S c ∂μ := by
    intro c_hat w0 hsing_eq
    have heq : (fun c => spoLoss S c_hat c) = fun c => c ⬝ᵥ w0 - optVal S c := by
      funext c
      simp [spoLoss, hsing_eq]
    rw [spoRisk, heq, MeasureTheory.integral_sub (integrable_dotProduct_right hμ w0) hopt_int,
      integral_dotProduct_right hμ w0]
  constructor
  · intro hmin w hw
    have hle_opt : c_bar ⬝ᵥ w ≤ optVal S c_bar := by
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨c_tilde, w0, hsing_eq, hw0_le⟩ := exists_exposed_near_optVal hS hK c_bar hε
      have h1 := hjensen c_star w hw
      have h2 := hmin c_tilde
      have h3 := hsing c_tilde w0 hsing_eq
      linarith
    exact (mem_optSolSet_iff hS hK c_bar w).mpr ⟨hw.1, le_antisymm hle_opt (optVal_le hK c_bar hw.1)⟩
  · rintro ⟨⟨w0, hw0_eq⟩, hsub⟩ c_hat
    have hw0_in : w0 ∈ optSolSet S c_bar := hsub (by rw [hw0_eq]; rfl)
    have hw0_val := ((mem_optSolSet_iff hS hK c_bar w0).mp hw0_in).2
    obtain ⟨w1, hw1⟩ := optSolSet_nonempty hS hK c_hat
    have h1 := hjensen c_hat w1 hw1
    have h2 := hsing c_star w0 hw0_eq
    have h3 : optVal S c_bar ≤ c_bar ⬝ᵥ w1 := optVal_le hK c_bar hw1.1
    linarith


private lemma spoPlusLoss_nonneg {d : ℕ} {S : Set (Fin d → ℝ)}
    {w_star : (Fin d → ℝ) → (Fin d → ℝ)}
    (hS : S.Nonempty) (hK : IsCompact S) (hConv : Convex ℝ S) (ho : isOracle S w_star)
    (c_hat c : Fin d → ℝ) :
    0 ≤ spoPlusLoss S w_star c_hat c :=
  le_trans (spoLoss_nonneg hS hK c_hat c) ((prove_claim_3 d S w_star hS hK hConv ho c).1 c_hat)

private lemma integrable_dotProduct_oracle {d : ℕ} {S : Set (Fin d → ℝ)}
    {w_star : (Fin d → ℝ) → (Fin d → ℝ)} {μ : MeasureTheory.Measure (Fin d → ℝ)}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hK : IsCompact S) (ho : isOracle S w_star) (hm : Measurable w_star) (v : Fin d → ℝ) :
    MeasureTheory.Integrable (fun c => v ⬝ᵥ w_star c) μ := by
  obtain ⟨R, hR0, hR⟩ := exists_norm_bound hK
  have hmeas : Measurable (fun c => v ⬝ᵥ w_star c) :=
    (continuous_dotProduct_right v).measurable.comp hm
  refine MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const ((d : ℝ) * ‖v‖ * R))
    hmeas.aestronglyMeasurable ?_
  filter_upwards with c
  rw [Real.norm_eq_abs]
  have habs := abs_dotProduct_le v (w_star c)
  have hbd : (d : ℝ) * ‖v‖ * ‖w_star c‖ ≤ (d : ℝ) * ‖v‖ * R :=
    mul_le_mul_of_nonneg_left (hR (w_star c) (ho c).1) (by positivity)
  exact le_trans habs hbd

private lemma integrable_supportFun_sub_const {d : ℕ} {S : Set (Fin d → ℝ)}
    {μ : MeasureTheory.Measure (Fin d → ℝ)} [MeasureTheory.IsProbabilityMeasure μ]
    (hS : S.Nonempty) (hK : IsCompact S) (hμ : MeasureTheory.Integrable id μ) (v : Fin d → ℝ) :
    MeasureTheory.Integrable (fun c => supportFun S (c - v)) μ := by
  obtain ⟨R, hR0, hR⟩ := exists_norm_bound hK
  have hcont : Continuous (fun c : Fin d → ℝ => supportFun S (c - v)) :=
    (continuous_supportFun hS hK).comp (continuous_id.sub continuous_const)
  have hdom : MeasureTheory.Integrable (fun c : Fin d → ℝ => (d : ℝ) * R * (‖c‖ + ‖v‖)) μ :=
    (hμ.norm.add (MeasureTheory.integrable_const ‖v‖)).const_mul ((d : ℝ) * R)
  refine MeasureTheory.Integrable.mono' hdom hcont.aestronglyMeasurable ?_
  filter_upwards with c
  rw [Real.norm_eq_abs]
  have h1 := abs_supportFun_le hS hK hR (c - v)
  have h2 : ‖c - v‖ ≤ ‖c‖ + ‖v‖ := norm_sub_le c v
  have hnn : (0 : ℝ) ≤ (d : ℝ) * R := by positivity
  exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hnn)

private lemma integrable_spoPlusLoss {d : ℕ} {S : Set (Fin d → ℝ)}
    {w_star : (Fin d → ℝ) → (Fin d → ℝ)} {μ : MeasureTheory.Measure (Fin d → ℝ)}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hS : S.Nonempty) (hK : IsCompact S) (ho : isOracle S w_star) (hm : Measurable w_star)
    (hμ : MeasureTheory.Integrable id μ) (c_hat : Fin d → ℝ) :
    MeasureTheory.Integrable (fun c => spoPlusLoss S w_star c_hat c) μ := by
  have h1 := integrable_supportFun_sub_const hS hK hμ ((2 : ℝ) • c_hat)
  have h2 := (integrable_dotProduct_oracle (μ := μ) hK ho hm c_hat).const_mul (2 : ℝ)
  have h3 := integrable_optVal hS hK hμ
  exact (h1.add h2).sub h3

private lemma spoPlusRisk_sub_mean_eq {d : ℕ} {S : Set (Fin d → ℝ)}
    {w_star : (Fin d → ℝ) → (Fin d → ℝ)} {μ : MeasureTheory.Measure (Fin d → ℝ)}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hS : S.Nonempty) (hK : IsCompact S) (ho : isOracle S w_star) (hm : Measurable w_star)
    (hμ : MeasureTheory.Integrable id μ)
    (hsym : μ.map (fun c => (2 : ℝ) • (∫ y, y ∂μ) - c) = μ)
    (Δ : Fin d → ℝ) :
    spoPlusRisk S w_star μ ((∫ y, y ∂μ) + Δ) - spoPlusRisk S w_star μ (∫ y, y ∂μ) =
      ∫ c, (supportFun S (c - (2 : ℝ) • ((∫ y, y ∂μ) + Δ)) -
        (c - (2 : ℝ) • ((∫ y, y ∂μ) + Δ)) ⬝ᵥ w_star ((2 : ℝ) • (∫ y, y ∂μ) - c)) ∂μ := by
  set c_bar : Fin d → ℝ := ∫ y, y ∂μ
  have hi1 := integrable_spoPlusLoss hS hK ho hm hμ (c_bar + Δ)
  have hi2 := integrable_spoPlusLoss hS hK ho hm hμ c_bar
  have hsub : spoPlusRisk S w_star μ (c_bar + Δ) - spoPlusRisk S w_star μ c_bar =
      ∫ c, (supportFun S (c - (2 : ℝ) • (c_bar + Δ)) - supportFun S (c - (2 : ℝ) • c_bar) +
        2 * (Δ ⬝ᵥ w_star c)) ∂μ := by
    rw [spoPlusRisk, spoPlusRisk, ← MeasureTheory.integral_sub hi1 hi2]
    congr 1; funext c
    unfold spoPlusLoss
    have hdot : (c_bar + Δ) ⬝ᵥ w_star c = c_bar ⬝ᵥ w_star c + Δ ⬝ᵥ w_star c :=
      add_dotProduct c_bar Δ (w_star c)
    linarith
  have hsym_w : ∫ c, (2 * (Δ ⬝ᵥ w_star c)) ∂μ =
      ∫ c, (2 * (Δ ⬝ᵥ w_star ((2 : ℝ) • c_bar - c))) ∂μ := by
    have hmeas_map : Measurable (fun c : Fin d → ℝ => (2 : ℝ) • c_bar - c) :=
      continuous_const.sub continuous_id |>.measurable
    have hmeas_f : Measurable (fun c : Fin d → ℝ => 2 * (Δ ⬝ᵥ w_star c)) :=
      measurable_const.mul ((continuous_dotProduct_right Δ).measurable.comp hm)
    conv_lhs => rw [← hsym]
    rw [MeasureTheory.integral_map hmeas_map.aemeasurable hmeas_f.aestronglyMeasurable]
  have hs1 := integrable_supportFun_sub_const hS hK hμ ((2 : ℝ) • (c_bar + Δ))
  have hs2 := integrable_supportFun_sub_const hS hK hμ ((2 : ℝ) • c_bar)
  have hw1 : MeasureTheory.Integrable (fun c => 2 * (Δ ⬝ᵥ w_star c)) μ :=
    (integrable_dotProduct_oracle (μ := μ) hK ho hm Δ).const_mul (2 : ℝ)
  have hw2 : MeasureTheory.Integrable (fun c => 2 * (Δ ⬝ᵥ w_star ((2 : ℝ) • c_bar - c))) μ := by
    obtain ⟨R, hR0, hR⟩ := exists_norm_bound hK
    have hm2 : Measurable (fun c => 2 * (Δ ⬝ᵥ w_star ((2 : ℝ) • c_bar - c))) :=
      measurable_const.mul ((continuous_dotProduct_right Δ).measurable.comp
        (hm.comp (continuous_const.sub continuous_id).measurable))
    refine MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const (2 * ((d : ℝ) * ‖Δ‖ * R)))
      hm2.aestronglyMeasurable ?_
    filter_upwards with c
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have habs := abs_dotProduct_le Δ (w_star ((2 : ℝ) • c_bar - c))
    have hbd : (d : ℝ) * ‖Δ‖ * ‖w_star ((2 : ℝ) • c_bar - c)‖ ≤ (d : ℝ) * ‖Δ‖ * R :=
      mul_le_mul_of_nonneg_left (hR _ (ho _).1) (by positivity)
    linarith
  have hadd1 : ∫ c, (supportFun S (c - (2 : ℝ) • (c_bar + Δ)) - supportFun S (c - (2 : ℝ) • c_bar) +
        2 * (Δ ⬝ᵥ w_star c)) ∂μ =
      (∫ c, (supportFun S (c - (2 : ℝ) • (c_bar + Δ)) - supportFun S (c - (2 : ℝ) • c_bar)) ∂μ) +
        ∫ c, (2 * (Δ ⬝ᵥ w_star c)) ∂μ :=
    MeasureTheory.integral_add (hs1.sub hs2) hw1
  have hadd2 : (∫ c, (supportFun S (c - (2 : ℝ) • (c_bar + Δ)) - supportFun S (c - (2 : ℝ) • c_bar)) ∂μ) +
        ∫ c, (2 * (Δ ⬝ᵥ w_star ((2 : ℝ) • c_bar - c))) ∂μ =
      ∫ c, (supportFun S (c - (2 : ℝ) • (c_bar + Δ)) - supportFun S (c - (2 : ℝ) • c_bar) +
        2 * (Δ ⬝ᵥ w_star ((2 : ℝ) • c_bar - c))) ∂μ :=
    (MeasureTheory.integral_add (hs1.sub hs2) hw2).symm
  rw [hsub, hadd1, hsym_w, hadd2]
  congr 1; funext c
  have hsup_eq : supportFun S (c - (2 : ℝ) • c_bar) =
      (c - (2 : ℝ) • c_bar) ⬝ᵥ w_star ((2 : ℝ) • c_bar - c) := by
    have hneg : -(c - (2 : ℝ) • c_bar) = (2 : ℝ) • c_bar - c := by abel
    rw [supportFun_eq_oracle hS hK ho, hneg]
  rw [hsup_eq]
  have hlin : (c - (2 : ℝ) • (c_bar + Δ)) ⬝ᵥ w_star ((2 : ℝ) • c_bar - c) =
      (c - (2 : ℝ) • c_bar) ⬝ᵥ w_star ((2 : ℝ) • c_bar - c) -
        2 * (Δ ⬝ᵥ w_star ((2 : ℝ) • c_bar - c)) := by
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  linarith

private lemma spoPlusRisk_ge_mean {d : ℕ} {S : Set (Fin d → ℝ)}
    {w_star : (Fin d → ℝ) → (Fin d → ℝ)} {μ : MeasureTheory.Measure (Fin d → ℝ)}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hS : S.Nonempty) (hK : IsCompact S) (ho : isOracle S w_star) (hm : Measurable w_star)
    (hμ : MeasureTheory.Integrable id μ)
    (hsym : μ.map (fun c => (2 : ℝ) • (∫ y, y ∂μ) - c) = μ)
    (c_hat : Fin d → ℝ) :
    spoPlusRisk S w_star μ (∫ y, y ∂μ) ≤ spoPlusRisk S w_star μ c_hat := by
  set c_bar : Fin d → ℝ := ∫ y, y ∂μ
  set Δ : Fin d → ℝ := c_hat - c_bar
  have hc_eq : c_bar + Δ = c_hat := by dsimp only [Δ]; abel
  have hdiff : spoPlusRisk S w_star μ (c_bar + Δ) - spoPlusRisk S w_star μ c_bar =
      ∫ c, (supportFun S (c - (2 : ℝ) • (c_bar + Δ)) -
        (c - (2 : ℝ) • (c_bar + Δ)) ⬝ᵥ w_star ((2 : ℝ) • c_bar - c)) ∂μ :=
    spoPlusRisk_sub_mean_eq hS hK ho hm hμ hsym Δ
  rw [hc_eq] at hdiff
  have hnn : 0 ≤ ∫ c, (supportFun S (c - (2 : ℝ) • c_hat) -
      (c - (2 : ℝ) • c_hat) ⬝ᵥ w_star ((2 : ℝ) • c_bar - c)) ∂μ :=
    MeasureTheory.integral_nonneg fun c =>
      sub_nonneg.mpr (le_supportFun hK (c - (2 : ℝ) • c_hat) (ho ((2 : ℝ) • c_bar - c)).1)
  dsimp only [c_bar] at hdiff hnn ⊢
  linarith

private lemma spoPlusRisk_gt_mean {d : ℕ} {S : Set (Fin d → ℝ)}
    {w_star : (Fin d → ℝ) → (Fin d → ℝ)} {μ : MeasureTheory.Measure (Fin d → ℝ)}
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.Measure.IsOpenPosMeasure μ]
    (hS : S.Nonempty) (hK : IsCompact S) (ho : isOracle S w_star) (hm : Measurable w_star)
    (hμ : MeasureTheory.Integrable id μ)
    (hsym : μ.map (fun c => (2 : ℝ) • (∫ y, y ∂μ) - c) = μ)
    (hint : (interior S).Nonempty) {c_hat : Fin d → ℝ} (hne : c_hat ≠ ∫ y, y ∂μ) :
    spoPlusRisk S w_star μ (∫ y, y ∂μ) < spoPlusRisk S w_star μ c_hat := by
  set c_bar : Fin d → ℝ := ∫ y, y ∂μ
  set Δ : Fin d → ℝ := c_hat - c_bar
  have hΔne : Δ ≠ 0 := sub_ne_zero.mpr hne
  have hΔnorm : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔne
  have hΔsq : 0 < Δ ⬝ᵥ Δ := by
    have hnn : 0 ≤ Δ ⬝ᵥ Δ := Finset.sum_nonneg fun i _ => mul_self_nonneg (Δ i)
    refine lt_of_le_of_ne hnn (fun h0 => hΔne ?_)
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (Δ j)).mp
      h0.symm i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  obtain ⟨w0, hw0_int⟩ := hint
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior w0 hw0_int
  have hball_S : Metric.ball w0 r ⊆ S := subset_trans hr_sub interior_subset
  set u : Fin d → ℝ := (r / (2 * ‖Δ‖)) • Δ
  have hu_norm : ‖u‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have : r / (2 * ‖Δ‖) * ‖Δ‖ = r / 2 := by field_simp
    linarith
  have hw0_plus : w0 + u ∈ S := hball_S (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hu_norm)
  have hw0_minus : w0 - u ∈ S := hball_S (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hu_norm)
  set η : ℝ := 2 * (Δ ⬝ᵥ u)
  have hη_pos : 0 < η := by
    have hdu : Δ ⬝ᵥ u = (r / (2 * ‖Δ‖)) * (Δ ⬝ᵥ Δ) := by
      rw [dotProduct_comm, smul_dotProduct, smul_eq_mul]
    dsimp only [η]
    rw [hdu]
    positivity
  obtain ⟨R, hR0, hR⟩ := exists_norm_bound hK
  set M : ℝ := R + ‖w0‖
  have hM0 : 0 ≤ M := by positivity
  set δ : ℝ := η / (4 * ((d : ℝ) * M + 1))
  have hδ_pos : 0 < δ := by positivity
  set g : (Fin d → ℝ) → ℝ := fun c =>
    supportFun S (c - (2 : ℝ) • c_hat) - (c - (2 : ℝ) • c_hat) ⬝ᵥ w_star ((2 : ℝ) • c_bar - c)
  have hg_nn : 0 ≤ g := fun c =>
    sub_nonneg.mpr (le_supportFun hK (c - (2 : ℝ) • c_hat) (ho ((2 : ℝ) • c_bar - c)).1)
  have hg_int : MeasureTheory.Integrable g μ := by
    have hs1 := integrable_supportFun_sub_const hS hK hμ ((2 : ℝ) • c_hat)
    have hdot_int : MeasureTheory.Integrable
        (fun c => (c - (2 : ℝ) • c_hat) ⬝ᵥ w_star ((2 : ℝ) • c_bar - c)) μ := by
      have hm_dot : Measurable (fun c => (c - (2 : ℝ) • c_hat) ⬝ᵥ w_star ((2 : ℝ) • c_bar - c)) := by
        have h1 : (fun c => (c - (2 : ℝ) • c_hat) ⬝ᵥ w_star ((2 : ℝ) • c_bar - c)) =
            fun c => ∑ i : Fin d, (c i - 2 * c_hat i) * w_star ((2 : ℝ) • c_bar - c) i := by
          funext c; simp [dotProduct]
        rw [h1]
        refine Finset.measurable_sum Finset.univ fun i _ => Measurable.mul ?_ ?_
        · exact ((continuous_apply i).measurable).sub measurable_const
        · exact (continuous_apply i).measurable.comp (hm.comp (continuous_const.sub continuous_id).measurable)
      have hdom : MeasureTheory.Integrable (fun c : Fin d → ℝ => (d : ℝ) * R * (‖c‖ + ‖(2 : ℝ) • c_hat‖)) μ :=
        (hμ.norm.add (MeasureTheory.integrable_const _)).const_mul ((d : ℝ) * R)
      refine MeasureTheory.Integrable.mono' hdom hm_dot.aestronglyMeasurable ?_
      filter_upwards with c
      rw [Real.norm_eq_abs]
      have habs := abs_dotProduct_le (c - (2 : ℝ) • c_hat) (w_star ((2 : ℝ) • c_bar - c))
      have hbd1 : ‖w_star ((2 : ℝ) • c_bar - c)‖ ≤ R := hR _ (ho _).1
      have hbd2 : ‖c - (2 : ℝ) • c_hat‖ ≤ ‖c‖ + ‖(2 : ℝ) • c_hat‖ := norm_sub_le _ _
      have hdn : (0 : ℝ) ≤ (d : ℝ) * ‖c - (2 : ℝ) • c_hat‖ := by positivity
      calc |(c - (2 : ℝ) • c_hat) ⬝ᵥ w_star ((2 : ℝ) • c_bar - c)|
          ≤ (d : ℝ) * ‖c - (2 : ℝ) • c_hat‖ * ‖w_star ((2 : ℝ) • c_bar - c)‖ := habs
        _ ≤ (d : ℝ) * ‖c - (2 : ℝ) • c_hat‖ * R := mul_le_mul_of_nonneg_left hbd1 hdn
        _ = (d : ℝ) * R * ‖c - (2 : ℝ) • c_hat‖ := by ring
        _ ≤ (d : ℝ) * R * (‖c‖ + ‖(2 : ℝ) • c_hat‖) := mul_le_mul_of_nonneg_left hbd2 (by positivity)
    exact hs1.sub hdot_int
  have hball_supp : Metric.ball ((2 : ℝ) • c_bar + Δ) δ ⊆ Function.support g := by
    intro c hc
    rw [Metric.mem_ball, dist_eq_norm] at hc
    set v : Fin d → ℝ := c - (2 : ℝ) • c_bar
    have hv_dist : ‖v - Δ‖ < δ := by
      have heq : v - Δ = c - ((2 : ℝ) • c_bar + Δ) := by dsimp only [v]; abel
      rw [heq]; exact hc
    set w1 : Fin d → ℝ := w_star ((2 : ℝ) • c_bar - c)
    have hw1_S : w1 ∈ S := (ho ((2 : ℝ) • c_bar - c)).1
    have hw1_max : v ⬝ᵥ (w0 + u) ≤ v ⬝ᵥ w1 := by
      have hmin : ((2 : ℝ) • c_bar - c) ⬝ᵥ w1 ≤ ((2 : ℝ) • c_bar - c) ⬝ᵥ (w0 + u) :=
        (ho ((2 : ℝ) • c_bar - c)).2 (w0 + u) hw0_plus
      have hneg : (2 : ℝ) • c_bar - c = -v := by dsimp only [v]; abel
      rw [hneg, neg_dotProduct, neg_dotProduct] at hmin
      linarith
    have hsup_ge : (v - (2 : ℝ) • Δ) ⬝ᵥ (w0 - u) ≤ supportFun S (c - (2 : ℝ) • c_hat) := by
      have heq : c - (2 : ℝ) • c_hat = v - (2 : ℝ) • Δ := by dsimp only [v, Δ]; module
      rw [heq]
      exact le_supportFun hK _ hw0_minus
    have hrem_bd : |2 * ((v - Δ) ⬝ᵥ (w1 - w0))| ≤ η / 2 := by
      have habs := abs_dotProduct_le (v - Δ) (w1 - w0)
      have hw1_bd : ‖w1 - w0‖ ≤ M := by linarith [norm_sub_le w1 w0, hR w1 hw1_S]
      have h1 : |(v - Δ) ⬝ᵥ (w1 - w0)| ≤ (d : ℝ) * M * ‖v - Δ‖ := by
        have hdn : (0 : ℝ) ≤ (d : ℝ) * ‖v - Δ‖ := by positivity
        calc |(v - Δ) ⬝ᵥ (w1 - w0)| ≤ (d : ℝ) * ‖v - Δ‖ * ‖w1 - w0‖ := habs
          _ ≤ (d : ℝ) * ‖v - Δ‖ * M := mul_le_mul_of_nonneg_left hw1_bd hdn
          _ = (d : ℝ) * M * ‖v - Δ‖ := by ring
      have h2 : (d : ℝ) * M * ‖v - Δ‖ ≤ ((d : ℝ) * M + 1) * δ := by
        have hnn : (0 : ℝ) ≤ ‖v - Δ‖ := norm_nonneg _
        have hdM : (0 : ℝ) ≤ (d : ℝ) * M := by positivity
        nlinarith
      have h3 : 2 * (((d : ℝ) * M + 1) * δ) = η / 2 := by
        dsimp only [δ]
        have hpos : (0 : ℝ) < (d : ℝ) * M + 1 := by positivity
        field_simp
        ring
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have halg : (v - (2 : ℝ) • Δ) ⬝ᵥ (w0 - u) - (v - (2 : ℝ) • Δ) ⬝ᵥ w1 =
        2 * (Δ ⬝ᵥ u) + (v ⬝ᵥ w1 - v ⬝ᵥ (w0 + u)) - 2 * ((v - Δ) ⬝ᵥ (w1 - w0)) := by
      simp only [dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hgc : η / 2 ≤ g c := by
      have heq : c - (2 : ℝ) • c_hat = v - (2 : ℝ) • Δ := by dsimp only [v, Δ]; module
      have hgc_eq : g c = supportFun S (c - (2 : ℝ) • c_hat) - (v - (2 : ℝ) • Δ) ⬝ᵥ w1 := by
        dsimp only [g, w1]; rw [heq]
      have hrem_le : 2 * ((v - Δ) ⬝ᵥ (w1 - w0)) ≤ η / 2 := le_trans (le_abs_self _) hrem_bd
      linarith
    exact ne_of_gt (lt_of_lt_of_le (by positivity : (0 : ℝ) < η / 2) hgc)
  have hpos_meas : 0 < μ (Function.support g) := by
    have hball_pos : 0 < μ (Metric.ball ((2 : ℝ) • c_bar + Δ) δ) :=
      Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hδ_pos)
    exact lt_of_lt_of_le hball_pos (MeasureTheory.measure_mono hball_supp)
  have hint_pos : 0 < ∫ c, g c ∂μ :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg hg_nn hg_int).mpr hpos_meas
  have hc_eq : c_bar + Δ = c_hat := by dsimp only [Δ]; abel
  have hdiff : spoPlusRisk S w_star μ c_hat - spoPlusRisk S w_star μ c_bar = ∫ c, g c ∂μ := by
    have h0 := spoPlusRisk_sub_mean_eq hS hK ho hm hμ hsym Δ
    rw [show (∫ y, y ∂μ) + Δ = c_hat from hc_eq] at h0
    exact h0
  dsimp only [c_bar] at hdiff ⊢
  linarith

private lemma measurable_spoPlusLoss_comp {d : ℕ} {X : Type} [MeasurableSpace X]
    {S : Set (Fin d → ℝ)} {w_star : (Fin d → ℝ) → (Fin d → ℝ)}
    (hS : S.Nonempty) (hK : IsCompact S) (hm : Measurable w_star)
    {f : X → (Fin d → ℝ)} (hf : Measurable f) :
    Measurable (fun p : X × (Fin d → ℝ) => spoPlusLoss S w_star (f p.1) p.2) := by
  have hf1 : Measurable (fun p : X × (Fin d → ℝ) => f p.1) := hf.comp measurable_fst
  have hm_arg : Measurable (fun p : X × (Fin d → ℝ) => p.2 - (2 : ℝ) • f p.1) :=
    measurable_snd.sub (hf1.const_smul (2 : ℝ))
  have h1 : Measurable (fun p : X × (Fin d → ℝ) => supportFun S (p.2 - (2 : ℝ) • f p.1)) :=
    (continuous_supportFun hS hK).measurable.comp hm_arg
  have h2 : Measurable (fun p : X × (Fin d → ℝ) => 2 * (f p.1 ⬝ᵥ w_star p.2)) := by
    have hsum : Measurable (fun p : X × (Fin d → ℝ) => ∑ i : Fin d, f p.1 i * w_star p.2 i) :=
      Finset.measurable_sum Finset.univ fun i _ =>
        ((continuous_apply i).measurable.comp hf1).mul
          ((continuous_apply i).measurable.comp (hm.comp measurable_snd))
    exact measurable_const.mul hsum
  have h3 : Measurable (fun p : X × (Fin d → ℝ) => optVal S p.2) :=
    (continuous_optVal hS hK).measurable.comp measurable_snd
  change Measurable (fun p : X × (Fin d → ℝ) =>
    supportFun S (p.2 - (2 : ℝ) • f p.1) + 2 * (f p.1 ⬝ᵥ w_star p.2) - optVal S p.2)
  exact (h1.add h2).sub h3

private lemma measurable_spoLoss_comp {d : ℕ} {X : Type} [MeasurableSpace X]
    {S : Set (Fin d → ℝ)}
    (hS : S.Nonempty) (hK : IsCompact S) (hConv : Convex ℝ S)
    {f : X → (Fin d → ℝ)} (hf : Measurable f) :
    Measurable (fun p : X × (Fin d → ℝ) => spoLoss S (f p.1) p.2) := by
  have hf1 : Measurable (fun p : X × (Fin d → ℝ) => f p.1) := hf.comp measurable_fst
  let fn : ℕ → X × (Fin d → ℝ) → ℝ := fun n p =>
    supportFun S (p.2 - (n : ℝ) • f p.1) + (n : ℝ) * optVal S (f p.1) - optVal S p.2
  have hmeas_n : ∀ n : ℕ, Measurable (fn n) := by
    intro n
    have hm_arg : Measurable (fun p : X × (Fin d → ℝ) => p.2 - (n : ℝ) • f p.1) :=
      measurable_snd.sub (hf1.const_smul (n : ℝ))
    have h1 : Measurable (fun p : X × (Fin d → ℝ) => supportFun S (p.2 - (n : ℝ) • f p.1)) :=
      (continuous_supportFun hS hK).measurable.comp hm_arg
    have h2 : Measurable (fun p : X × (Fin d → ℝ) => (n : ℝ) * optVal S (f p.1)) :=
      measurable_const.mul ((continuous_optVal hS hK).measurable.comp hf1)
    have h3 : Measurable (fun p : X × (Fin d → ℝ) => optVal S p.2) :=
      (continuous_optVal hS hK).measurable.comp measurable_snd
    exact (h1.add h2).sub h3
  refine measurable_of_tendsto_metrizable hmeas_n (tendsto_pi_nhds.mpr fun p => ?_)
  have htend := (prove_claim_2 d S hS hK hConv (f p.1) p.2).2
  have hcomp := htend.comp tendsto_natCast_atTop_atTop
  have heq : (fun n : ℕ => fn n p) = fun n : ℕ =>

      sSup ((fun w => p.2 ⬝ᵥ w - (n : ℝ) * (f p.1 ⬝ᵥ w)) '' S) +
        (n : ℝ) * optVal S (f p.1) - optVal S p.2 := by
    funext n
    dsimp only [fn, supportFun]
    congr 3
    ext y
    constructor <;> (rintro ⟨w, hw, rfl⟩; refine ⟨w, hw, ?_⟩; simp)
  rw [heq]
  exact hcomp

private lemma spoPlusRiskJoint_eq_lintegral {d : ℕ} {X : Type} [MeasurableSpace X]
    {S : Set (Fin d → ℝ)} {w_star : (Fin d → ℝ) → (Fin d → ℝ)}
    {ν : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure ν]
    {κ : ProbabilityTheory.Kernel X (Fin d → ℝ)} [ProbabilityTheory.IsMarkovKernel κ]
    (hS : S.Nonempty) (hK : IsCompact S) (hConv : Convex ℝ S)
    (ho : isOracle S w_star) (hm : Measurable w_star)
    (hint_x : ∀ x, MeasureTheory.Integrable id (κ x))
    {f : X → (Fin d → ℝ)} (hf : Measurable f) :
    spoPlusRiskJoint S w_star ν κ f =
      ∫⁻ x, ENNReal.ofReal (spoPlusRisk S w_star (κ x) (f x)) ∂ν := by
  unfold spoPlusRiskJoint
  have hm_pair : Measurable (fun p : X × (Fin d → ℝ) =>
      ENNReal.ofReal (spoPlusLoss S w_star (f p.1) p.2)) :=
    ENNReal.measurable_ofReal.comp (measurable_spoPlusLoss_comp hS hK hm hf)
  rw [MeasureTheory.Measure.lintegral_compProd hm_pair]
  refine MeasureTheory.lintegral_congr fun x => ?_
  have hi := integrable_spoPlusLoss hS hK ho hm (hint_x x) (f x)
  have hnn : 0 ≤ᵐ[κ x] fun c => spoPlusLoss S w_star (f x) c :=
    Filter.Eventually.of_forall fun c => spoPlusLoss_nonneg hS hK hConv ho (f x) c
  exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hi hnn).symm

private lemma spoPlusRiskJoint_fbar_ne_top {d : ℕ} {X : Type} [MeasurableSpace X]
    {S : Set (Fin d → ℝ)} {w_star : (Fin d → ℝ) → (Fin d → ℝ)}
    {ν : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure ν]
    {κ : ProbabilityTheory.Kernel X (Fin d → ℝ)} [ProbabilityTheory.IsMarkovKernel κ]
    (hS : S.Nonempty) (hK : IsCompact S) (hConv : Convex ℝ S)
    (ho : isOracle S w_star) (hm : Measurable w_star)
    (hint_joint : MeasureTheory.Integrable (fun p : X × (Fin d → ℝ) => p.2) (ν.compProd κ)) :
    spoPlusRiskJoint S w_star ν κ (fun x => ∫ c, c ∂(κ x)) ≠ ⊤ := by
  set f_bar : X → (Fin d → ℝ) := fun x => ∫ c, c ∂(κ x)
  have hf_bar_meas : Measurable f_bar :=
    (MeasureTheory.StronglyMeasurable.integral_kernel (κ := κ) stronglyMeasurable_id).measurable
  obtain ⟨R, hR0, hR⟩ := exists_norm_bound hK
  have hf_bar_int : MeasureTheory.Integrable f_bar ν := by
    have h1 : MeasureTheory.Integrable (fun x => ∫ c, ‖c‖ ∂(κ x)) ν :=
      hint_joint.norm.integral_compProd
    refine MeasureTheory.Integrable.mono' h1 hf_bar_meas.aestronglyMeasurable ?_
    filter_upwards with x
    exact MeasureTheory.norm_integral_le_integral_norm _
  have hdom_int : MeasureTheory.Integrable
      (fun p : X × (Fin d → ℝ) => (d : ℝ) * R * (2 * ‖p.2‖ + 4 * ‖f_bar p.1‖)) (ν.compProd κ) := by
    have hnorm_p2 : MeasureTheory.Integrable (fun p : X × (Fin d → ℝ) => ‖p.2‖) (ν.compProd κ) :=
      hint_joint.norm
    have hnorm_fbar : MeasureTheory.Integrable (fun p : X × (Fin d → ℝ) => ‖f_bar p.1‖) (ν.compProd κ) := by
      have hm1 : Measurable (fun p : X × (Fin d → ℝ) => ‖f_bar p.1‖) :=
        hf_bar_meas.norm.comp measurable_fst
      rw [MeasureTheory.Measure.integrable_compProd_iff hm1.aestronglyMeasurable]
      refine ⟨Filter.Eventually.of_forall fun x => MeasureTheory.integrable_const ‖f_bar x‖, ?_⟩
      simpa [MeasureTheory.integral_const, MeasureTheory.measureReal_def,
        MeasureTheory.measure_univ] using hf_bar_int.norm
    exact ((hnorm_p2.const_mul 2).add (hnorm_fbar.const_mul 4)).const_mul ((d : ℝ) * R)
  have hloss_int : MeasureTheory.Integrable
      (fun p : X × (Fin d → ℝ) => spoPlusLoss S w_star (f_bar p.1) p.2) (ν.compProd κ) := by
    have hm_loss : Measurable (fun p : X × (Fin d → ℝ) => spoPlusLoss S w_star (f_bar p.1) p.2) :=
      measurable_spoPlusLoss_comp hS hK hm hf_bar_meas
    refine MeasureTheory.Integrable.mono' hdom_int hm_loss.aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (spoPlusLoss_nonneg hS hK hConv ho (f_bar p.1) p.2)]
    unfold spoPlusLoss
    have h1 : |supportFun S (p.2 - (2 : ℝ) • f_bar p.1)| ≤ (d : ℝ) * R * (‖p.2‖ + 2 * ‖f_bar p.1‖) := by
      have ha := abs_supportFun_le hS hK hR (p.2 - (2 : ℝ) • f_bar p.1)
      have hb : ‖p.2 - (2 : ℝ) • f_bar p.1‖ ≤ ‖p.2‖ + 2 * ‖f_bar p.1‖ := by
        calc ‖p.2 - (2 : ℝ) • f_bar p.1‖ ≤ ‖p.2‖ + ‖(2 : ℝ) • f_bar p.1‖ := norm_sub_le _ _
          _ = ‖p.2‖ + 2 * ‖f_bar p.1‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact le_trans ha (mul_le_mul_of_nonneg_left hb (by positivity))
    have h2 : |2 * (f_bar p.1 ⬝ᵥ w_star p.2)| ≤ 2 * ((d : ℝ) * R * ‖f_bar p.1‖) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have ha := abs_dotProduct_le (f_bar p.1) (w_star p.2)
      have hb : (d : ℝ) * ‖f_bar p.1‖ * ‖w_star p.2‖ ≤ (d : ℝ) * R * ‖f_bar p.1‖ := by
        calc (d : ℝ) * ‖f_bar p.1‖ * ‖w_star p.2‖ ≤ (d : ℝ) * ‖f_bar p.1‖ * R :=
              mul_le_mul_of_nonneg_left (hR _ (ho _).1) (by positivity)
          _ = (d : ℝ) * R * ‖f_bar p.1‖ := by ring
      linarith
    have h3 : |optVal S p.2| ≤ (d : ℝ) * R * ‖p.2‖ := by
      rw [optVal_eq_neg_supportFun hS hK p.2, abs_neg]
      simpa [norm_neg] using abs_supportFun_le hS hK hR (-p.2)
    have ha1 := le_trans (le_abs_self _) h1
    have ha2 := le_trans (le_abs_self _) h2
    have ha3 := le_trans (neg_le_abs _) h3
    linarith
  have hnn : 0 ≤ᵐ[ν.compProd κ] fun p => spoPlusLoss S w_star (f_bar p.1) p.2 :=
    Filter.Eventually.of_forall fun p => spoPlusLoss_nonneg hS hK hConv ho (f_bar p.1) p.2
  rw [spoPlusRiskJoint, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hloss_int hnn]
  exact ENNReal.ofReal_ne_top

private lemma spoRiskJoint_eq_lintegral {d : ℕ} {X : Type} [MeasurableSpace X]
    {S : Set (Fin d → ℝ)}
    {ν : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure ν]
    {κ : ProbabilityTheory.Kernel X (Fin d → ℝ)} [ProbabilityTheory.IsMarkovKernel κ]
    (hS : S.Nonempty) (hK : IsCompact S) (hConv : Convex ℝ S)
    (hint_x : ∀ x, MeasureTheory.Integrable id (κ x))
    {g : X → (Fin d → ℝ)} (hg : Measurable g) :
    spoRiskJoint S ν κ g = ∫⁻ x, ENNReal.ofReal (spoRisk S (κ x) (g x)) ∂ν := by
  unfold spoRiskJoint
  have hm_pair : Measurable (fun p : X × (Fin d → ℝ) => ENNReal.ofReal (spoLoss S (g p.1) p.2)) :=
    ENNReal.measurable_ofReal.comp (measurable_spoLoss_comp hS hK hConv hg)
  rw [MeasureTheory.Measure.lintegral_compProd hm_pair]
  refine MeasureTheory.lintegral_congr fun x => ?_
  have hi : MeasureTheory.Integrable (fun c => spoLoss S (g x) c) (κ x) :=
    (integrable_supportFun (optSolSet_nonempty hS hK (g x)) (optSolSet_compact hS hK (g x)) (hint_x x)).sub
      (integrable_optVal hS hK (hint_x x))
  have hnn : 0 ≤ᵐ[κ x] fun c => spoLoss S (g x) c :=
    Filter.Eventually.of_forall fun c => spoLoss_nonneg hS hK (g x) c
  exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hi hnn).symm

theorem prove_claim_5 : claim_5 := by
  intro d S w_star X _ ν _ κ _ hS hK hConv ho hm hint_joint hint_x hsing hsym hcont hint_S f_star hf_star hmin_plus
  let f_bar : X → (Fin d → ℝ) := fun x => ∫ c, c ∂(κ x)
  have hf_bar_meas : Measurable f_bar :=
    (MeasureTheory.StronglyMeasurable.integral_kernel (κ := κ) stronglyMeasurable_id).measurable
  have hfin_bar : spoPlusRiskJoint S w_star ν κ f_bar ≠ ⊤ :=
    spoPlusRiskJoint_fbar_ne_top hS hK hConv ho hm hint_joint
  have hmeas_g : ∀ f : X → (Fin d → ℝ), Measurable f →
      Measurable (fun x => ENNReal.ofReal (spoPlusRisk S w_star (κ x) (f x))) := by
    intro f hf
    have hm_pair : Measurable (fun p : X × (Fin d → ℝ) =>
        ENNReal.ofReal (spoPlusLoss S w_star (f p.1) p.2)) :=
      ENNReal.measurable_ofReal.comp (measurable_spoPlusLoss_comp hS hK hm hf)
    have heq : (fun x => ENNReal.ofReal (spoPlusRisk S w_star (κ x) (f x))) =
        fun x => ∫⁻ c, ENNReal.ofReal (spoPlusLoss S w_star (f x) c) ∂(κ x) := by
      funext x
      exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (integrable_spoPlusLoss hS hK ho hm (hint_x x) (f x))
        (Filter.Eventually.of_forall fun c => spoPlusLoss_nonneg hS hK hConv ho (f x) c)
    rw [heq]
    exact hm_pair.lintegral_kernel_prod_right
  have hae_eq : ∀ᵐ x ∂ν, f_star x = f_bar x := by
    set g1 : X → ENNReal := fun x => ENNReal.ofReal (spoPlusRisk S w_star (κ x) (f_star x))
    set g0 : X → ENNReal := fun x => ENNReal.ofReal (spoPlusRisk S w_star (κ x) (f_bar x))
    have hg0_meas : Measurable g0 := hmeas_g f_bar hf_bar_meas
    have hg1_meas : Measurable g1 := hmeas_g f_star hf_star
    have hle_pt : ∀ x, g0 x ≤ g1 x := fun x =>
      ENNReal.ofReal_le_ofReal (spoPlusRisk_ge_mean hS hK ho hm (hint_x x) (hsym x) (f_star x))
    have hle_int : ∫⁻ x, g1 x ∂ν ≤ ∫⁻ x, g0 x ∂ν := by
      rw [← spoPlusRiskJoint_eq_lintegral hS hK hConv ho hm hint_x hf_star,
        ← spoPlusRiskJoint_eq_lintegral hS hK hConv ho hm hint_x hf_bar_meas]
      exact hmin_plus f_bar hf_bar_meas
    have hfin0 : ∫⁻ x, g0 x ∂ν ≠ ⊤ := by
      rw [← spoPlusRiskJoint_eq_lintegral hS hK hConv ho hm hint_x hf_bar_meas]; exact hfin_bar
    have hdiff_zero : ∫⁻ x, (g1 x - g0 x) ∂ν = 0 := by
      rw [MeasureTheory.lintegral_sub hg0_meas hfin0 (Filter.Eventually.of_forall hle_pt)]
      exact tsub_eq_zero_of_le hle_int
    have hae_sub : (fun x => g1 x - g0 x) =ᵐ[ν] 0 :=
      (MeasureTheory.lintegral_eq_zero_iff (hg1_meas.sub hg0_meas)).mp hdiff_zero
    filter_upwards [hae_sub] with x hx
    by_contra hne
    have : MeasureTheory.Measure.IsOpenPosMeasure (κ x) := (hcont x).2
    have hgt : spoPlusRisk S w_star (κ x) (f_bar x) < spoPlusRisk S w_star (κ x) (f_star x) :=
      spoPlusRisk_gt_mean hS hK ho hm (hint_x x) (hsym x) hint_S hne
    have hnn1 : 0 < spoPlusRisk S w_star (κ x) (f_star x) := by
      have hnn0 : 0 ≤ spoPlusRisk S w_star (κ x) (f_bar x) :=
        MeasureTheory.integral_nonneg fun c => spoPlusLoss_nonneg hS hK hConv ho (f_bar x) c
      linarith
    have hgt_enn : g0 x < g1 x := (ENNReal.ofReal_lt_ofReal_iff hnn1).mpr hgt
    exact (tsub_pos_of_lt hgt_enn).ne' hx
  refine ⟨hae_eq, fun f hf => ?_⟩
  rw [spoRiskJoint_eq_lintegral hS hK hConv hint_x hf_star,
    spoRiskJoint_eq_lintegral hS hK hConv hint_x hf]
  refine MeasureTheory.lintegral_mono_ae ?_
  filter_upwards [hae_eq, hsing] with x hx_eq hx_sing
  rw [hx_eq]
  apply ENNReal.ofReal_le_ofReal
  exact (prove_claim_6 d S (κ x) hS hK hConv (hint_x x) (f_bar x)).2 ⟨hx_sing, subset_rfl⟩ (f x)

theorem refute_claim_7 : ¬ claim_7 := by
  intro hclaim
  set S : Set (Fin 1 → ℝ) := {w : Fin 1 → ℝ | (-1 / 2 : ℝ) ≤ w 0 ∧ w 0 ≤ 1 / 2}
  set w_star : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun c _ => if 0 ≤ c 0 then (-1 / 2 : ℝ) else 1 / 2
  have hConv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    exact ⟨by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx.1, hy.1],
      by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx.2, hy.2]⟩
  have ho : isOracle S w_star := by
    intro c
    by_cases hc : 0 ≤ c 0
    · refine ⟨⟨by simp [w_star, hc], by simp [w_star, hc]; norm_num⟩, fun u hu => ?_⟩
      simp only [dotProduct, Fin.sum_univ_one, w_star, hc, ite_true]
      nlinarith [hu.1]
    · refine ⟨⟨by simp [w_star, hc]; norm_num, by simp [w_star, hc]⟩, fun u hu => ?_⟩
      simp only [dotProduct, Fin.sum_univ_one, w_star, hc, ite_false]
      nlinarith [hu.2]
  have hm_w : Measurable w_star := by
    rw [measurable_pi_iff]
    intro _
    exact Measurable.ite (measurableSet_le measurable_const (continuous_apply 0).measurable)
      measurable_const measurable_const
  set A : Set (Fin 1 → ℝ) := Set.univ.pi (fun _ : Fin 1 => Set.Icc (1 : ℝ) 3)
  have hA_meas : MeasurableSet A := MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Icc
  have hA_vol : MeasureTheory.volume A = 2 := by
    rw [MeasureTheory.volume_pi_pi]
    simp [Real.volume_Icc]
    norm_num
  set μ : MeasureTheory.Measure (Fin 1 → ℝ) := (2⁻¹ : ENNReal) • MeasureTheory.volume.restrict A
  have hprob : MeasureTheory.IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_smul, Pi.smul_apply, MeasureTheory.Measure.restrict_apply_univ,
      hA_vol, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hll : μ ≪ MeasureTheory.volume :=
    (MeasureTheory.Measure.restrict_le_self.absolutelyContinuous).smul_left _
  have hA_comp : IsCompact A := isCompact_univ_pi fun _ => isCompact_Icc
  have hint_id : MeasureTheory.Integrable id μ := by
    have h1 : MeasureTheory.IntegrableOn id A MeasureTheory.volume :=
      continuous_id.continuousOn.integrableOn_compact hA_comp
    exact h1.smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
  have hmap_μ : μ.map (fun c : Fin 1 → ℝ => (fun _ => (4 : ℝ)) - c) = μ := by
    have hpres : MeasureTheory.MeasurePreserving (fun c : Fin 1 → ℝ => (fun _ => (4 : ℝ)) - c)
        MeasureTheory.volume MeasureTheory.volume :=
      MeasureTheory.Measure.measurePreserving_sub_left MeasureTheory.volume (fun _ => (4 : ℝ))
    have hpreA : (fun c : Fin 1 → ℝ => (fun _ => (4 : ℝ)) - c) ⁻¹' A = A := by
      ext c
      simp only [Set.mem_preimage, A, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
        Pi.sub_apply, Fin.forall_fin_one]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hm_sub : Measurable (fun c : Fin 1 → ℝ => (fun _ => (4 : ℝ)) - c) :=
      continuous_const.sub continuous_id |>.measurable
    have hmap_vol : (MeasureTheory.volume.restrict A).map (fun c : Fin 1 → ℝ => (fun _ => (4 : ℝ)) - c) =
        MeasureTheory.volume.restrict A := by
      ext s hs
      rw [MeasureTheory.Measure.map_apply hm_sub hs, MeasureTheory.Measure.restrict_apply (hm_sub hs),
        MeasureTheory.Measure.restrict_apply hs]
      nth_rw 1 [← hpreA]
      rw [← Set.preimage_inter, hpres.measure_preimage (hs.inter hA_meas).nullMeasurableSet]
    dsimp only [μ]
    rw [MeasureTheory.Measure.map_smul, hmap_vol]
    exact hm_sub.aemeasurable
  have hmean : (∫ c, c ∂μ) = fun _ => (2 : ℝ) := by
    have heq_int : ∫ c, c ∂μ = ∫ c, ((fun _ => (4 : ℝ)) - c) ∂μ := by
      conv_lhs => rw [← hmap_μ]
      exact MeasureTheory.integral_map
        (continuous_const.sub continuous_id).measurable.aemeasurable
        continuous_id.aestronglyMeasurable
    have hsub_int : ∫ c, ((fun _ : Fin 1 => (4 : ℝ)) - c) ∂μ =
        (∫ _c, (fun _ : Fin 1 => (4 : ℝ)) ∂μ) - ∫ c, c ∂μ :=
      MeasureTheory.integral_sub (MeasureTheory.integrable_const _) hint_id
    rw [hsub_int, MeasureTheory.integral_const, MeasureTheory.measureReal_def,
      MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul] at heq_int
    funext i
    have hi := congr_fun heq_int i
    simp only [Pi.sub_apply] at hi
    linarith
  have hsym : μ.map (fun c => (2 : ℝ) • (∫ y, y ∂μ) - c) = μ := by
    have h4 : (2 : ℝ) • (∫ y, y ∂μ) = fun _ => (4 : ℝ) := by
      rw [hmean]; funext i; simp; norm_num
    rw [h4]
    exact hmap_μ
  have hint_S : (interior S).Nonempty := by
    refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 (1 / 2), ?_, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have h0 : |w 0| < 1 / 2 := lt_of_le_of_lt (norm_le_pi_norm w 0) hw
    have habs := abs_lt.mp h0
    exact ⟨by linarith, by linarith⟩
  have huniq := (hclaim 1 S w_star μ binSet_nonempty binSet_compact hConv ho hm_w hint_id hll hsym).2 hint_S
  have hzero : spoPlusRisk S w_star μ (fun _ => (3 / 2 : ℝ)) = 0 := by
    have hae : ∀ᵐ c ∂μ, spoPlusLoss S w_star (fun _ => (3 / 2 : ℝ)) c = 0 := by
      have hae_A : ∀ᵐ c ∂μ, c ∈ A := by
        rw [MeasureTheory.ae_iff]
        simp only [μ, FunLike.coe_smul, Pi.smul_apply, MeasureTheory.Measure.restrict_apply' hA_meas,
          smul_eq_mul]
        have hempty : {a : Fin 1 → ℝ | ¬ a ∈ A} ∩ A = ∅ := Set.compl_inter_self A
        rw [hempty, MeasureTheory.measure_empty, mul_zero]
      filter_upwards [hae_A] with c hc
      have hc1 : (1 : ℝ) ≤ c 0 ∧ c 0 ≤ 3 := hc 0 (Set.mem_univ 0)
      have hc0 : 0 ≤ c 0 := by linarith
      have hw_eq : w_star c = fun _ => (-1 / 2 : ℝ) := by funext i; simp [w_star, hc0]
      have hopt_eq : optVal S c = -c 0 / 2 := by
        have hm : w_star c ∈ S ∧ c ⬝ᵥ w_star c = optVal S c :=
          (mem_optSolSet_iff binSet_nonempty binSet_compact c _).mp (ho c)
        rw [hw_eq] at hm
        simp only [dotProduct, Fin.sum_univ_one] at hm
        linarith [hm.2]
      have hsup_eq : supportFun S (c - (2 : ℝ) • (fun _ => (3 / 2 : ℝ))) = (3 - c 0) / 2 := by
        apply le_antisymm
        · apply supportFun_le binSet_nonempty
          intro w hw
          simp only [dotProduct, Fin.sum_univ_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          nlinarith [hw.1, hc1.2]
        · have hmem : (fun _ : Fin 1 => (-1 / 2 : ℝ)) ∈ S := ⟨by norm_num, by norm_num⟩
          have hle : (c - (2 : ℝ) • (fun _ => (3 / 2 : ℝ))) ⬝ᵥ (fun _ => (-1 / 2 : ℝ)) ≤
              supportFun S (c - (2 : ℝ) • (fun _ => (3 / 2 : ℝ))) :=
            le_supportFun binSet_compact (c - (2 : ℝ) • (fun _ => (3 / 2 : ℝ))) hmem
          simp only [dotProduct, Fin.sum_univ_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hle
          linarith
      simp only [spoPlusLoss, hsup_eq, hopt_eq, hw_eq, dotProduct, Fin.sum_univ_one]
      ring
    rw [spoPlusRisk, MeasureTheory.integral_eq_zero_of_ae hae]
  have hmin_32 : ∀ u, spoPlusRisk S w_star μ (fun _ => (3 / 2 : ℝ)) ≤ spoPlusRisk S w_star μ u := by
    intro u
    rw [hzero]
    exact MeasureTheory.integral_nonneg fun c => spoPlusLoss_nonneg binSet_nonempty binSet_compact hConv ho u c
  have heq := huniq (fun _ => (3 / 2 : ℝ)) hmin_32
  rw [hmean] at heq
  have h0 := congr_fun heq 0
  norm_num at h0
private def finCone {k : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] (g : Fin k → E) : Set E :=
  {y | ∃ p : Fin k → ℝ, (∀ j, 0 ≤ p j) ∧ ∑ j : Fin k, p j • g j = y}

private lemma conic_caratheodory_aux {k : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]
    (g : Fin k → E) :
    ∀ (n : ℕ) (I : Finset (Fin k)) (_hcard : I.card ≤ n) (p : Fin k → ℝ)
      (_hp : ∀ j ∈ I, 0 ≤ p j),
      ∃ (J : Finset (Fin k)) (q : Fin k → ℝ),
        J ⊆ I ∧ LinearIndependent ℝ (fun j : J => g j.1) ∧
        (∀ j ∈ J, 0 ≤ q j) ∧ ∑ j ∈ J, q j • g j = ∑ j ∈ I, p j • g j := by
  intro n
  induction n with
  | zero =>
    intro I hcard p hp
    have hI : I = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hI
    refine ⟨∅, p, subset_rfl, ?_, fun _ h => (Finset.notMem_empty _ h).elim, rfl⟩
    rw [Fintype.linearIndependent_iff]
    intro _ _ i
    exact (Finset.notMem_empty i.1 i.2).elim
  | succ n ih =>
    intro I hcard p hp
    by_cases hli : LinearIndependent ℝ (fun j : I => g j.1)
    · exact ⟨I, p, subset_rfl, hli, hp, rfl⟩
    · rw [Fintype.not_linearIndependent_iff] at hli
      obtain ⟨α0, hα0_sum, j0, hj0_ne⟩ := hli
      have hex_pos : ∃ (α : I → ℝ), (∑ j : I, α j • g j.1 = 0) ∧ ∃ j1 : I, 0 < α j1 := by
        rcases lt_or_gt_of_ne hj0_ne with hlt | hgt
        · refine ⟨fun j => -α0 j, ?_, j0, by linarith⟩
          simp only [neg_smul, Finset.sum_neg_distrib, hα0_sum, neg_zero]
        · exact ⟨α0, hα0_sum, j0, hgt⟩
      obtain ⟨α, hα_sum, j1, hj1_pos⟩ := hex_pos
      let posSet : Finset I := Finset.univ.filter (fun j : I => 0 < α j)
      have hpos_ne : posSet.Nonempty := ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1_pos⟩⟩
      obtain ⟨jm, hjm_mem, hjm_min⟩ := Finset.exists_min_image posSet (fun j : I => p j.1 / α j) hpos_ne
      have hjm_pos : 0 < α jm := (Finset.mem_filter.mp hjm_mem).2
      let t : ℝ := p jm.1 / α jm
      have ht_nn : 0 ≤ t := div_nonneg (hp jm.1 jm.2) (le_of_lt hjm_pos)
      let p' : Fin k → ℝ := fun j => if h : j ∈ I then p j - t * α ⟨j, h⟩ else 0
      have hp'_nn : ∀ j ∈ I.erase jm.1, 0 ≤ p' j := by
        intro j hj
        have hjI : j ∈ I := Finset.mem_of_mem_erase hj
        simp only [p', hjI, dite_eq_left]
        by_cases hαj : 0 < α ⟨j, hjI⟩
        · have hj_mem : (⟨j, hjI⟩ : I) ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαj⟩
          have hle : t ≤ p j / α ⟨j, hjI⟩ := hjm_min ⟨j, hjI⟩ hj_mem
          have hmul : t * α ⟨j, hjI⟩ ≤ p j := (le_div_iff₀ hαj).mp hle
          linarith
        · have hle0 : α ⟨j, hjI⟩ ≤ 0 := not_lt.mp hαj
          have hpj : 0 ≤ p j := hp j hjI
          nlinarith
      have hp'_jm : p' jm.1 = 0 := by
        simp only [p', jm.2, dite_eq_left, t]
        have hne : α jm ≠ 0 := ne_of_gt hjm_pos
        field_simp
        ring
      have hsum_eq : ∑ j ∈ I.erase jm.1, p' j • g j = ∑ j ∈ I, p j • g j := by
        have h1 : ∑ j ∈ I.erase jm.1, p' j • g j = ∑ j ∈ I, p' j • g j := by
          rw [← Finset.add_sum_erase I (fun j => p' j • g j) jm.2, hp'_jm, zero_smul, zero_add]
        rw [h1]
        have h2 : ∑ j ∈ I, p' j • g j = (∑ j ∈ I, p j • g j) - t • ∑ j : I, α j • g j.1 := by
          have hattach : ∑ j ∈ I, p' j • g j = ∑ j : I, (p j.1 - t * α j) • g j.1 := by
            rw [← Finset.sum_attach I (fun j => p' j • g j)]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [p', j.2]
          have hattach2 : ∑ j ∈ I, p j • g j = ∑ j : I, p j.1 • g j.1 :=
            (Finset.sum_attach I (fun j => p j • g j)).symm
          rw [hattach, hattach2, Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sub_smul, mul_smul]
        rw [h2, hα_sum, smul_zero, sub_zero]
      have hcard' : (I.erase jm.1).card ≤ n := by
        have hlt : (I.erase jm.1).card < I.card := Finset.card_erase_lt_of_mem jm.2
        omega
      obtain ⟨J, q, hJI, hJli, hq_nn, hq_sum⟩ := ih (I.erase jm.1) hcard' p' hp'_nn
      exact ⟨J, q, subset_trans hJI (Finset.erase_subset _ _), hJli, hq_nn, hq_sum.trans hsum_eq⟩

private lemma isClosed_finCone {k d : ℕ} (g : Fin k → (Fin d → ℝ) × ℝ) :
    IsClosed (finCone g) := by
  classical
  let subCone : Finset (Fin k) → Set ((Fin d → ℝ) × ℝ) := fun I =>
    (fun p : I → ℝ => ∑ j : I, p j • g j.1) '' {p : I → ℝ | ∀ j, 0 ≤ p j}
  let good : Finset (Finset (Fin k)) :=
    Finset.univ.filter (fun I => LinearIndependent ℝ (fun j : I => g j.1))
  have hunion : finCone g = ⋃ I ∈ good, subCone I := by
    ext y
    simp only [Set.mem_iUnion, good, Finset.mem_filter, Finset.mem_univ, true_and, subCone,
      Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨J, q, _, hJli, hq_nn, hq_sum⟩ :=
        conic_caratheodory_aux g k Finset.univ (by simp) p (fun j _ => hp j)
      refine ⟨J, hJli, fun j => q j.1, fun j => hq_nn j.1 j.2, ?_⟩
      rw [← hq_sum]
      exact Finset.sum_attach J (fun j => q j • g j)
    · rintro ⟨I, _, q, hq_nn, rfl⟩
      refine ⟨fun j => if h : j ∈ I then q ⟨j, h⟩ else 0, fun j => ?_, ?_⟩
      · by_cases h : j ∈ I
        · simp only [h, dite_eq_left]; exact hq_nn ⟨j, h⟩
        · simp only [h, dite_eq_right, not_false_eq_true]; exact le_rfl
      · have hsplit : ∑ j : Fin k, (if h : j ∈ I then q ⟨j, h⟩ else (0 : ℝ)) • g j =
            ∑ j ∈ I, (if h : j ∈ I then q ⟨j, h⟩ else (0 : ℝ)) • g j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ I) fun j _ hj => ?_
          simp [hj]
        rw [hsplit, ← Finset.sum_attach I]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [j.2]
  rw [hunion]
  refine isClosed_biUnion_finset fun I hI => ?_
  have hli : LinearIndependent ℝ (fun j : I => g j.1) := (Finset.mem_filter.mp hI).2
  let L : (I → ℝ) →ₗ[ℝ] ((Fin d → ℝ) × ℝ) :=
    { toFun := fun p => ∑ j : I, p j • g j.1
      map_add' := fun p1 p2 => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r p => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro p hp
    funext i
    exact (Fintype.linearIndependent_iff.mp hli) p hp i
  have hclosed_orthant : IsClosed ({p : I → ℝ | ∀ j : I, 0 ≤ p j}) := by
    have heq : {p : I → ℝ | ∀ j : I, 0 ≤ p j} = ⋂ j : I, {p : I → ℝ | 0 ≤ p j} := by
      ext p; simp
    rw [heq]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  exact (LinearMap.isClosedEmbedding_of_injective hker).isClosedMap _ hclosed_orthant

private lemma convex_finCone {k : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] (g : Fin k → E) :
    Convex ℝ (finCone g) := by
  rintro x ⟨px, hpx, rfl⟩ y ⟨py, hpy, rfl⟩ a b ha hb _
  refine ⟨fun j => a * px j + b * py j, fun j => add_nonneg (mul_nonneg ha (hpx j)) (mul_nonneg hb (hpy j)), ?_⟩
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

private lemma farkas_lp_strong_duality {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (hS : ({w : Fin d → ℝ | ∀ j : Fin m, b j ≤ (A.mulVec w) j}).Nonempty)
    (hK : IsCompact ({w : Fin d → ℝ | ∀ j : Fin m, b j ≤ (A.mulVec w) j}))
    (v : Fin d → ℝ) :
    ∃ p : Fin m → ℝ, (∀ j : Fin m, 0 ≤ p j) ∧ Aᵀ.mulVec p = -v ∧
      -(b ⬝ᵥ p) = supportFun {w : Fin d → ℝ | ∀ j : Fin m, b j ≤ (A.mulVec w) j} v := by
  set S : Set (Fin d → ℝ) := {w : Fin d → ℝ | ∀ j : Fin m, b j ≤ (A.mulVec w) j}
  let g : Fin (m + 1) → (Fin d → ℝ) × ℝ :=
    Fin.snoc (fun j : Fin m => (fun i : Fin d => A j i, -b j)) (0, 1)
  set K : Set ((Fin d → ℝ) × ℝ) := finCone g
  have hmem_K : (-v, supportFun S v) ∈ K := by
    by_contra hnot
    obtain ⟨f, u, hfu_lt, hfK_gt⟩ :=
      geometric_hahn_banach_point_closed (convex_finCone g) (isClosed_finCone g) hnot
    have h0K : (0 : (Fin d → ℝ) × ℝ) ∈ K := ⟨0, fun _ => le_rfl, by simp⟩
    have hu_neg : u < 0 := by
      have h0 := hfK_gt 0 h0K
      rw [map_zero] at h0
      exact h0
    have hfy0_neg : f (-v, supportFun S v) < 0 := lt_trans hfu_lt hu_neg
    have hfK_nn : ∀ y ∈ K, 0 ≤ f y := by
      intro y hy
      by_contra hneg
      push Not at hneg
      obtain ⟨py, hpy, rfl⟩ := hy
      let t : ℝ := (|u| + 1) / (-f (∑ j, py j • g j))
      have hneg_pos : 0 < -f (∑ j, py j • g j) := by linarith
      have ht_nn : 0 ≤ t := by positivity
      have htyK : t • (∑ j, py j • g j) ∈ K := by
        refine ⟨fun j => t * py j, fun j => mul_nonneg ht_nn (hpy j), ?_⟩
        simp only [mul_smul, ← Finset.smul_sum]
      have hgt := hfK_gt _ htyK
      rw [map_smul, smul_eq_mul] at hgt
      have hval : t * f (∑ j, py j • g j) = -(|u| + 1) := by
        dsimp only [t]
        have hne : f (∑ j, py j • g j) ≠ 0 := by linarith
        field_simp [hne]
      have hle_abs : -u ≤ |u| := neg_le_abs u
      linarith
    let w : Fin d → ℝ := fun i => f (Pi.single i (1 : ℝ), 0)
    let τ : ℝ := f (0, 1)
    have hf_repr : ∀ (z : Fin d → ℝ) (s : ℝ), f (z, s) = z ⬝ᵥ w + s * τ := by
      intro z s
      have hdecomp : (z, s) = (∑ i : Fin d, z i • ((Pi.single i (1 : ℝ) : Fin d → ℝ), (0 : ℝ))) + s • ((0 : Fin d → ℝ), (1 : ℝ)) := by
        apply Prod.ext
        · funext i
          simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
            Pi.zero_apply, smul_eq_mul, mul_zero, add_zero, Finset.sum_apply, Pi.single_apply,
            mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        · simp [Prod.snd_sum]
      conv_lhs => rw [hdecomp]
      rw [map_add, map_sum, map_smul, smul_eq_mul]
      simp only [map_smul, smul_eq_mul, dotProduct, w, τ]
    have hgj_K : ∀ j : Fin (m + 1), g j ∈ K := by
      intro j
      refine ⟨Pi.single j 1, fun i => by by_cases h : i = j <;> simp [h], ?_⟩
      simp
    have hτ_nn : 0 ≤ τ := by
      have h := hfK_nn (g (Fin.last m)) (hgj_K (Fin.last m))
      simpa [g, τ] using h
    have hAw_ge : ∀ j : Fin m, τ * b j ≤ (A.mulVec w) j := by
      intro j
      have h := hfK_nn (g (Fin.castSucc j)) (hgj_K (Fin.castSucc j))
      simp only [g, Fin.snoc_castSucc] at h
      rw [hf_repr] at h
      have hdot : (fun i : Fin d => A j i) ⬝ᵥ w = (A.mulVec w) j := rfl
      rw [hdot] at h
      linarith
    have hstrict : τ * supportFun S v < v ⬝ᵥ w := by
      rw [hf_repr, neg_dotProduct] at hfy0_neg
      linarith
    rcases eq_or_lt_of_le hτ_nn with hτ0 | hτ_pos
    · rw [← hτ0, zero_mul] at hstrict
      have hAw_nn : ∀ j : Fin m, 0 ≤ (A.mulVec w) j := fun j => by
        have h := hAw_ge j
        rw [← hτ0, zero_mul] at h
        exact h
      obtain ⟨w0, hw0S⟩ := hS
      let t : ℝ := max 0 ((supportFun S v - v ⬝ᵥ w0 + 1) / (v ⬝ᵥ w))
      have ht_nn : 0 ≤ t := le_max_left _ _
      have hwt_S : w0 + t • w ∈ S := by
        intro j
        have hmul : (A.mulVec (w0 + t • w)) j = (A.mulVec w0) j + t * (A.mulVec w) j := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hmul]
        have h1 : b j ≤ (A.mulVec w0) j := hw0S j
        have h2 : 0 ≤ t * (A.mulVec w) j := mul_nonneg ht_nn (hAw_nn j)
        linarith
      have hle := le_supportFun hK v hwt_S
      have hv_eq : v ⬝ᵥ (w0 + t • w) = v ⬝ᵥ w0 + t * (v ⬝ᵥ w) := by
        simp [dotProduct_add, dotProduct_smul]
      rw [hv_eq] at hle
      have ht_ge : (supportFun S v - v ⬝ᵥ w0 + 1) / (v ⬝ᵥ w) ≤ t := le_max_right _ _
      have hmul_ge : supportFun S v - v ⬝ᵥ w0 + 1 ≤ t * (v ⬝ᵥ w) := (div_le_iff₀ hstrict).mp ht_ge
      linarith
    · let w' : Fin d → ℝ := τ⁻¹ • w
      have hw'_S : w' ∈ S := by
        intro j
        have hmul : (A.mulVec w') j = τ⁻¹ * (A.mulVec w) j := by
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        rw [hmul]
        have h1 := hAw_ge j
        have h2 : b j ≤ τ⁻¹ * (A.mulVec w) j := by
          rw [le_inv_mul_iff₀ hτ_pos]
          linarith
        exact h2
      have hle := le_supportFun hK v hw'_S
      have hv_eq : v ⬝ᵥ w' = τ⁻¹ * (v ⬝ᵥ w) := by simp [w', dotProduct_smul]
      rw [hv_eq] at hle
      have hmul : v ⬝ᵥ w ≤ τ * supportFun S v := by
        have := (inv_mul_le_iff₀ hτ_pos).mp hle
        linarith
      linarith
  obtain ⟨q, hq_nn, hq_sum⟩ := hmem_K
  let p : Fin m → ℝ := fun j => q (Fin.castSucc j)
  have hp_nn : ∀ j : Fin m, 0 ≤ p j := fun j => hq_nn (Fin.castSucc j)
  have hsum_split : ∑ j : Fin (m + 1), q j • g j =
      (∑ j : Fin m, p j • (fun i : Fin d => A j i, -b j)) + q (Fin.last m) • ((0 : Fin d → ℝ), (1 : ℝ)) := by
    rw [Fin.sum_univ_castSucc]
    simp [g, p]
  rw [hsum_split] at hq_sum
  have hfst := congr_arg Prod.fst hq_sum
  have hsnd := congr_arg Prod.snd hq_sum
  have hAp : Aᵀ.mulVec p = -v := by
    funext i
    have hi := congr_fun hfst i
    simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, mul_zero, add_zero, Finset.sum_apply] at hi
    rw [← hi]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hbp_le : -(b ⬝ᵥ p) ≤ supportFun S v := by
    simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_one] at hsnd
    have hq_last : 0 ≤ q (Fin.last m) := hq_nn (Fin.last m)
    have hneg_sum : ∑ j : Fin m, p j * -b j = -(b ⬝ᵥ p) := by
      simp only [dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    linarith
  have hbp_ge : supportFun S v ≤ -(b ⬝ᵥ p) := by
    apply supportFun_le hS
    intro w hw
    have hvw : v ⬝ᵥ w = -(p ⬝ᵥ A.mulVec w) := by
      have h1 : (-v) ⬝ᵥ w = (Aᵀ.mulVec p) ⬝ᵥ w := by rw [hAp]
      have h2 : (Aᵀ.mulVec p) ⬝ᵥ w = p ⬝ᵥ A.mulVec w := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [neg_dotProduct] at h1
      linarith
    have hpw : b ⬝ᵥ p ≤ p ⬝ᵥ A.mulVec w := by
      simp only [dotProduct]
      refine Finset.sum_le_sum fun j _ => ?_
      have := mul_le_mul_of_nonneg_left (hw j) (hp_nn j)
      linarith
    linarith
  exact ⟨p, hp_nn, hAp, le_antisymm hbp_le hbp_ge⟩

theorem prove_claim_8 : claim_8 := by
  intro d p m n A b x c w_star lam Ω S hS hK ho hn hlam B ermObj dualObj dualFeas
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hinv_nn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hweak : ∀ (i : Fin n) (pi : Fin m → ℝ),
      (∀ j : Fin m, 0 ≤ pi j) → Aᵀ.mulVec pi = (2 : ℝ) • (B.mulVec (x i)) - c i →
      supportFun S (c i - (2 : ℝ) • (B.mulVec (x i))) ≤ -(b ⬝ᵥ pi) := by
    intro i pi hpi hApi
    apply supportFun_le hS
    intro w hw
    have hneg : -(c i - (2 : ℝ) • (B.mulVec (x i))) = (2 : ℝ) • (B.mulVec (x i)) - c i := by abel
    have hvw : (c i - (2 : ℝ) • (B.mulVec (x i))) ⬝ᵥ w = -(pi ⬝ᵥ A.mulVec w) := by
      have h1 : (-(c i - (2 : ℝ) • (B.mulVec (x i)))) ⬝ᵥ w = (Aᵀ.mulVec pi) ⬝ᵥ w := by
        rw [hneg, hApi]
      have h2 : (Aᵀ.mulVec pi) ⬝ᵥ w = pi ⬝ᵥ A.mulVec w := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [neg_dotProduct] at h1
      linarith
    have hpw : b ⬝ᵥ pi ≤ pi ⬝ᵥ A.mulVec w := by
      simp only [dotProduct]
      refine Finset.sum_le_sum fun j _ => ?_
      have := mul_le_mul_of_nonneg_left (hw j) (hpi j)
      linarith
    linarith
  have htrace : ∀ i : Fin n,
      matInner (Matrix.vecMulVec (w_star (c i)) (x i)) B = (B.mulVec (x i)) ⬝ᵥ w_star (c i) := by
    intro i
    rw [matInner_vecMulVec, dotProduct_comm]
  constructor
  · intro ps hps
    dsimp only [ermObj, dualObj, spoPlusLoss]
    have hsum_le : ∑ i : Fin n,
          (supportFun S (c i - (2 : ℝ) • (B.mulVec (x i))) + 2 * ((B.mulVec (x i)) ⬝ᵥ w_star (c i)) - optVal S (c i)) ≤
        ∑ i : Fin n,
          (-(b ⬝ᵥ ps i) + 2 * matInner (Matrix.vecMulVec (w_star (c i)) (x i)) B - optVal S (c i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [htrace i]
      have hw := hweak i (ps i) (hps i).1 (hps i).2
      linarith
    nlinarith
  · have hex_i : ∀ i : Fin n, ∃ pi : Fin m → ℝ,
        (∀ j : Fin m, 0 ≤ pi j) ∧
        Aᵀ.mulVec pi = (2 : ℝ) • (B.mulVec (x i)) - c i ∧
        -(b ⬝ᵥ pi) = supportFun S (c i - (2 : ℝ) • (B.mulVec (x i))) := by
      intro i
      obtain ⟨pi, hpi_nn, hApi, hbp⟩ :=
        farkas_lp_strong_duality A b hS hK (c i - (2 : ℝ) • (B.mulVec (x i)))
      have hneg : -(c i - (2 : ℝ) • (B.mulVec (x i))) = (2 : ℝ) • (B.mulVec (x i)) - c i := by abel
      rw [hneg] at hApi
      exact ⟨pi, hpi_nn, hApi, hbp⟩
    choose ps hps_nn hps_eq hps_val using hex_i
    refine ⟨ps, fun i => ⟨hps_nn i, hps_eq i⟩, ?_⟩
    dsimp only [ermObj, dualObj, spoPlusLoss]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hps_val i, htrace i]

end Audit.A3540
