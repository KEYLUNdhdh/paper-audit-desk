import Mathlib

set_option autoImplicit false

namespace Audit.A3221

open MeasureTheory ProbabilityTheory

structure AuditLaw (R : Type) [Fintype R] where
  mass : R → ℝ
  positive : ∀ r, 0 < mass r
  total : ∑ r, mass r = 1

noncomputable def auditLoss {R : Type} [Fintype R] (P Q : AuditLaw R) (r : R) : ℝ :=
  Real.log (P.mass r / Q.mass r)

noncomputable def auditMoment {R : Type} [Fintype R] (P Q : AuditLaw R) (t : ℝ) : ℝ :=
  ∑ r, P.mass r * Real.exp (t * auditLoss P Q r)

noncomputable def auditAlpha {R : Type} [Fintype R] (P Q : AuditLaw R) (t : ℝ) : ℝ :=
  Real.log (auditMoment P Q t)

theorem audit_moment_pos {R : Type} [Fintype R] (P Q : AuditLaw R) (t : ℝ) :
    0 < auditMoment P Q t := by
  have hn : ∃ r, r ∈ (Finset.univ : Finset R) := by
    by_contra h
    have : (Finset.univ : Finset R) = ∅ := Finset.eq_empty_iff_forall_notMem.2
      (fun r hr ↦ h ⟨r, hr⟩)
    have hh := P.total
    rw [this, Finset.sum_empty] at hh
    norm_num at hh
  exact Finset.sum_pos (fun r _ ↦ mul_pos (P.positive r) (Real.exp_pos _)) hn

noncomputable def auditBind {R S : Type} [Fintype R] [Fintype S]
    (P : AuditLaw R) (K : R → AuditLaw S) : AuditLaw (R × S) where
  mass x := P.mass x.1 * (K x.1).mass x.2
  positive x := mul_pos (P.positive _) ((K _).positive _)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, AuditLaw.total, mul_one]
    exact P.total

theorem audit_bind_moment {R S : Type} [Fintype R] [Fintype S]
    (P Q : AuditLaw R) (K H : R → AuditLaw S) (t : ℝ) :
    auditMoment (auditBind P K) (auditBind Q H) t =
      ∑ r, P.mass r * Real.exp (t * auditLoss P Q r) * auditMoment (K r) (H r) t := by
  unfold auditMoment
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hl : auditLoss (auditBind P K) (auditBind Q H) (r,s) =
      auditLoss P Q r + auditLoss (K r) (H r) s := by
    dsimp [auditLoss, auditBind]
    rw [mul_div_mul_comm, Real.log_mul (ne_of_gt (div_pos (P.positive _) (Q.positive _)))
      (ne_of_gt (div_pos ((K _).positive _) ((H _).positive _)))]
  rw [hl, mul_add, Real.exp_add]
  dsimp [auditBind]
  ring

inductive AuditProtocol : (R : Type) → [Fintype R] → Type 1 where
  | done : AuditProtocol Unit
  | step {R S : Type} [Fintype R] [Fintype S]
      (P Q : AuditLaw R) (next : R → AuditProtocol S) : AuditProtocol (R × S)

def auditUnitLaw : AuditLaw Unit where
  mass _ := 1
  positive _ := zero_lt_one
  total := by simp

noncomputable def auditProtocolP : {R : Type} → [Fintype R] → AuditProtocol R → AuditLaw R
  | _, _, .done => auditUnitLaw
  | _, _, @AuditProtocol.step R S iR iS P _ next => auditBind P (fun r ↦ auditProtocolP (next r))

noncomputable def auditProtocolQ : {R : Type} → [Fintype R] → AuditProtocol R → AuditLaw R
  | _, _, .done => auditUnitLaw
  | _, _, @AuditProtocol.step R S iR iS _ Q next => auditBind Q (fun r ↦ auditProtocolQ (next r))

def auditProtocolBound : {R : Type} → [Fintype R] → AuditProtocol R → List ℝ → ℝ → Prop
  | _, _, .done, [], _ => True
  | _, _, @AuditProtocol.step R S iR iS P Q next, a :: costs, t =>
      auditAlpha P Q t ≤ a ∧ ∀ r, auditProtocolBound (next r) costs t
  | _, _, _, _, _ => False

theorem audit_protocol_composition {R : Type} [Fintype R] (M : AuditProtocol R) (costs : List ℝ)
    (t : ℝ) (h : auditProtocolBound M costs t) :
    auditAlpha (auditProtocolP M) (auditProtocolQ M) t ≤ costs.sum := by
  induction M generalizing costs with
  | done =>
    cases costs with
    | nil => simp [auditProtocolP, auditProtocolQ, auditAlpha, auditMoment, auditLoss, auditUnitLaw]
    | cons a c => exact False.elim h
  | @step R S _ _ P Q next ih =>
    cases costs with
    | nil => exact False.elim h
    | cons a c =>
      obtain ⟨hfirst, hnext⟩ := h
      have hbound : auditMoment (auditProtocolP (.step P Q next))
          (auditProtocolQ (.step P Q next)) t ≤ Real.exp (a + c.sum) := by
        dsimp [auditProtocolP, auditProtocolQ]
        rw [audit_bind_moment]
        calc
          _ ≤ ∑ r, P.mass r * Real.exp (t * auditLoss P Q r) * Real.exp c.sum := by
            apply Finset.sum_le_sum
            intro r _
            apply mul_le_mul_of_nonneg_left _
              (mul_nonneg (P.positive r).le (Real.exp_pos _).le)
            exact (Real.log_le_iff_le_exp (audit_moment_pos _ _ _)).1 (ih r c (hnext r))
          _ = auditMoment P Q t * Real.exp c.sum := by rw [← Finset.sum_mul]; rfl
          _ ≤ Real.exp a * Real.exp c.sum := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact (Real.log_le_iff_le_exp (audit_moment_pos _ _ _)).1 hfirst
          _ = _ := (Real.exp_add _ _).symm
      exact (Real.log_le_iff_le_exp (audit_moment_pos _ _ _)).2 hbound

def auditDP {R : Type} [Fintype R] (P Q : AuditLaw R) (e d : ℝ) : Prop :=
  ∀ s : Finset R, ∑ r ∈ s, P.mass r ≤ Real.exp e * ∑ r ∈ s, Q.mass r + d

theorem audit_tail {R : Type} [Fintype R] (P Q : AuditLaw R) (e t : ℝ)
    (ht : 0 < t) : auditDP P Q e (Real.exp (auditAlpha P Q t - t * e)) := by
  classical
  intro s
  have hi (r : R) : P.mass r - Real.exp e * Q.mass r ≤
      Real.exp (-t * e) * (P.mass r * Real.exp (t * auditLoss P Q r)) := by
    by_cases h : auditLoss P Q r ≤ e
    · have h1 := (Real.log_le_iff_le_exp (div_pos (P.positive r) (Q.positive r))).1 h
      have h2 := (div_le_iff₀ (Q.positive r)).1 h1
      exact le_trans (sub_nonpos.2 h2)
        (mul_nonneg (Real.exp_pos _).le (mul_nonneg (P.positive r).le (Real.exp_pos _).le))
    · have h1 : 1 ≤ Real.exp (-t * e) * Real.exp (t * auditLoss P Q r) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp_iff.2
        nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (P.positive r).le
      have h3 : 0 ≤ Real.exp e * Q.mass r := mul_nonneg (Real.exp_pos _).le (Q.positive r).le
      nlinarith
  have hs := Finset.sum_le_sum (fun r (_ : r ∈ s) ↦ hi r)
  have hsub : ∑ r ∈ s, P.mass r * Real.exp (t * auditLoss P Q r) ≤ auditMoment P Q t := by
    exact Finset.sum_le_univ_sum_of_nonneg
      (fun r ↦ mul_nonneg (P.positive r).le (Real.exp_pos _).le)
  have hmul := mul_le_mul_of_nonneg_left hsub (Real.exp_pos (-t * e)).le
  have hex : Real.exp (auditAlpha P Q t - t * e) =
      Real.exp (-t * e) * auditMoment P Q t := by
    rw [auditAlpha, Real.exp_sub, Real.exp_log (audit_moment_pos _ _ _)]
    rw [div_eq_mul_inv, ← Real.exp_neg]
    ring
  rw [hex]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  linarith

def claim_2 : Prop :=
  (∀ (R : Type) [Fintype R] (M : AuditProtocol R) (costs : List ℝ) (t : ℝ),
    auditProtocolBound M costs t →
      auditAlpha (auditProtocolP M) (auditProtocolQ M) t ≤ costs.sum) ∧
  (∀ (D Aux R : Type) [Fintype R] (M : Aux → D → AuditLaw R)
    (adj : D → D → Prop) (A : ℝ → ℝ),
    (∀ t, 0 < t → ∀ a d d', adj d d' → auditAlpha (M a d) (M a d') t ≤ A t) →
    ∀ e : ℝ, 0 < e → ∀ a d d', adj d d' →
    auditDP (M a d) (M a d') e
      (sInf {delta : ℝ | ∃ t : ℝ, 0 < t ∧ delta = Real.exp (A t - t * e)}))

theorem prove_claim_2 : claim_2 := by
  refine ⟨fun _ _ M costs t h ↦ audit_protocol_composition M costs t h, ?_⟩
  intro D Aux R _ M adj A hA e _ a d d' hd s
  let P := M a d
  let Q := M a d'
  have hn : Set.Nonempty {delta : ℝ | ∃ t : ℝ, 0 < t ∧ delta = Real.exp (A t - t * e)} :=
    ⟨_, 1, zero_lt_one, rfl⟩
  have h := le_csInf hn (a := (∑ r ∈ s, P.mass r) - Real.exp e * ∑ r ∈ s, Q.mass r) (by
    rintro d ⟨t, ht, rfl⟩
    have htail := audit_tail P Q e t ht s
    have hmono := Real.exp_le_exp.2 (sub_le_sub_right (hA t ht a d d' hd) (t * e))
    dsimp [P, Q] at htail ⊢
    linarith)
  linarith

noncomputable def auditPMF {R : Type} [Fintype R] (P : AuditLaw R) : PMF R :=
  PMF.ofFintype (fun r ↦ ENNReal.ofReal (P.mass r)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ (P.positive r).le), P.total]
    simp)

theorem audit_integral {R : Type} [Fintype R] [MeasurableSpace R]
    [MeasurableSingletonClass R] (P : AuditLaw R) (f : R → ℝ) :
    ∫ r, f r ∂(auditPMF P).toMeasure = ∑ r, P.mass r * f r := by
  rw [PMF.integral_eq_sum]
  simp [auditPMF, ENNReal.toReal_ofReal, (P.positive _).le]

theorem audit_loss_bounds {R : Type} [Fintype R] (P Q : AuditLaw R) (e : ℝ)
    (hPQ : auditDP P Q e 0) (hQP : auditDP Q P e 0) (r : R) :
    -e ≤ auditLoss P Q r ∧ auditLoss P Q r ≤ e := by
  classical
  have hp := hPQ {r}
  have hq := hQP {r}
  simp only [Finset.sum_singleton, add_zero] at hp hq
  have a : P.mass r / Q.mass r ≤ Real.exp e := (div_le_iff₀ (Q.positive r)).2 hp
  have b : Q.mass r / P.mass r ≤ Real.exp e := (div_le_iff₀ (P.positive r)).2 hq
  have la := Real.log_le_log (div_pos (P.positive r) (Q.positive r)) a
  have lb := Real.log_le_log (div_pos (Q.positive r) (P.positive r)) b
  rw [Real.log_exp] at la lb
  simp only [Real.log_div (ne_of_gt (P.positive r)) (ne_of_gt (Q.positive r))] at la
  simp only [Real.log_div (ne_of_gt (Q.positive r)) (ne_of_gt (P.positive r))] at lb
  dsimp [auditLoss]
  rw [Real.log_div (ne_of_gt (P.positive r)) (ne_of_gt (Q.positive r))]
  constructor <;> linarith

theorem audit_KL_nonneg {R : Type} [Fintype R] (P Q : AuditLaw R) :
    0 ≤ ∑ r, P.mass r * auditLoss P Q r := by
  have h (r : R) : P.mass r - Q.mass r ≤ P.mass r * auditLoss P Q r := by
    have hl := Real.log_le_sub_one_of_pos (div_pos (Q.positive r) (P.positive r))
    have hm := mul_le_mul_of_nonneg_left hl (P.positive r).le
    rw [Real.log_div (ne_of_gt (Q.positive r)) (ne_of_gt (P.positive r))] at hm
    dsimp [auditLoss]
    rw [Real.log_div (ne_of_gt (P.positive r)) (ne_of_gt (Q.positive r))]
    have hid : P.mass r * (Q.mass r / P.mass r - 1) = Q.mass r - P.mass r := by
      field_simp [ne_of_gt (P.positive r)]
    rw [hid] at hm
    linarith
  have hs := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) ↦ h r)
  simpa [Finset.sum_sub_distrib, Finset.sum_neg_distrib, P.total, Q.total] using hs

theorem audit_KL_bound {R : Type} [Fintype R] (P Q : AuditLaw R) (e : ℝ)
    (he : 0 ≤ e) (hPQ : auditDP P Q e 0) (hQP : auditDP Q P e 0) :
    ∑ r, P.mass r * auditLoss P Q r ≤ e * (Real.exp e - 1) := by
  classical
  have hh (r : R) : (P.mass r - Q.mass r) * auditLoss P Q r ≤
      e * (Real.exp e - 1) * Q.mass r := by
    obtain ⟨hl, hu⟩ := audit_loss_bounds P Q e hPQ hQP r
    have hp := hPQ {r}
    have hq := hQP {r}
    simp only [Finset.sum_singleton, add_zero] at hp hq
    by_cases h : Q.mass r ≤ P.mass r
    · have h1 := mul_le_mul_of_nonneg_left hu (sub_nonneg.2 h)
      nlinarith
    · have hn : auditLoss P Q r ≤ 0 := by
        dsimp [auditLoss]
        exact Real.log_nonpos (le_of_lt (div_pos (P.positive r) (Q.positive r))) ((div_le_one (Q.positive r)).2 (le_of_not_ge h))
      have h1 := mul_le_mul_of_nonpos_left hl (sub_nonpos.2 (le_of_not_ge h))
      have hex : 1 - Real.exp (-e) ≤ Real.exp e - 1 := by
        have h2 := Real.add_one_le_exp e
        have h3 := Real.add_one_le_exp (-e)
        linarith
      have hlow : Real.exp (-e) * Q.mass r ≤ P.mass r := by
        have h2 := mul_le_mul_of_nonneg_left hq (Real.exp_pos (-e)).le
        rw [← mul_assoc, ← Real.exp_add] at h2
        simpa using h2
      nlinarith [mul_nonneg he (sub_nonneg.2 hlow),
        mul_nonneg (mul_nonneg he (Q.positive r).le) (sub_nonneg.2 hex)]
  have hs := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) ↦ hh r)
  have hrev := audit_KL_nonneg Q P
  have hloss (r : R) : auditLoss Q P r = -auditLoss P Q r := by
    simp [auditLoss, Real.log_div (ne_of_gt (P.positive r)) (ne_of_gt (Q.positive r)),
      Real.log_div (ne_of_gt (Q.positive r)) (ne_of_gt (P.positive r))]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Q.total, mul_one] at hs
  simp_rw [hloss, mul_neg, Finset.sum_neg_distrib] at hrev
  linarith

def claim_4 : Prop :=
  ∀ (R : Type) [Fintype R] (P Q : AuditLaw R) (e : ℝ), 0 ≤ e →
    auditDP P Q e 0 → auditDP Q P e 0 → ∀ t : ℝ, 0 < t →
      auditAlpha P Q t ≤ t * e * (Real.exp e - 1) + t ^ 2 * e ^ 2 * Real.exp (2 * e) / 2

theorem prove_claim_4 : claim_4 := by
  intro R _ P Q e he hPQ hQP t ht
  let : MeasurableSpace R := ⊤
  let : MeasurableSingletonClass R := ⟨fun _ ↦ trivial⟩
  let μ := (auditPMF P).toMeasure
  let Z := auditLoss P Q
  have hb : ∀ᵐ r ∂μ, Z r ∈ Set.Icc (-e) e :=
    Filter.Eventually.of_forall (fun r ↦ audit_loss_bounds P Q e hPQ hQP r)
  have hm : Measurable Z := measurable_of_finite Z
  have hg := hasSubgaussianMGF_of_mem_Icc hm.aemeasurable hb
  have hmom := hg.mgf_le t
  have hi : Integrable (fun r ↦ Real.exp (t * (Z r - ∫ r, Z r ∂μ))) μ :=
    hg.integrable_exp_mul t
  have hfactor : auditMoment P Q t =
      Real.exp (t * ∫ r, Z r ∂μ) * mgf (fun r ↦ Z r - ∫ r, Z r ∂μ) μ t := by
    rw [mgf, ← integral_const_mul, audit_integral]
    unfold auditMoment
    apply Finset.sum_congr rfl
    intro r _
    rw [← Real.exp_add]
    congr 2
    ring
  have hbound : auditMoment P Q t ≤
      Real.exp (t * ∫ r, Z r ∂μ + e ^ 2 * t ^ 2 / 2) := by
    rw [hfactor, Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    convert hmom using 1
    congr 1
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ e - -e)]
    ring
  have hp : 0 < auditMoment P Q t := by
    rw [hfactor]
    apply mul_pos (Real.exp_pos _)
    exact (mgf_pos_iff).2 hi
  have hlog := Real.log_le_log hp hbound
  rw [Real.log_exp, audit_integral] at hlog
  have hkl := audit_KL_bound P Q e he hPQ hQP
  have hex : 1 ≤ Real.exp (2 * e) := Real.one_le_exp_iff.2 (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hkl ht.le
  have hsq := mul_nonneg (sq_nonneg t) (sq_nonneg e)
  dsimp [auditAlpha]
  dsimp [Z] at hlog
  nlinarith [mul_nonneg hsq (sub_nonneg.2 hex)]

noncomputable def auditNorm {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  Real.sqrt (∑ j, (v j) ^ 2)

noncomputable def auditClip {p : ℕ} (C : ℝ) (v : Fin p → ℝ) : Fin p → ℝ :=
  fun j ↦ v j / max 1 (auditNorm v / C)

def auditAdjacent {D : Type} {N : ℕ} (d d' : Fin N → Option D) : Prop :=
  ∃ i x, (∀ j, j ≠ i → d j = d' j) ∧
    ((d i = some x ∧ d' i = none) ∨ (d i = none ∧ d' i = some x))

def auditMeasureDP {D R : Type} [MeasurableSpace R]
    (adj : D → D → Prop) (M : D → Measure R) (e delta : ℝ) : Prop :=
  ∀ d d', adj d d' → ∀ s, MeasurableSet s →
    M d s ≤ ENNReal.ofReal (Real.exp e) * M d' s + ENNReal.ofReal delta

noncomputable def auditTape (N p T : ℕ) (q : unitInterval) (sigma C : ℝ) :
    Measure (Fin T → ((Fin N → Bool) × (Fin p → ℝ))) :=
  Measure.pi (fun _ ↦
    (Measure.pi (fun _ ↦ bernoulliMeasure true false q)).prod
      (Measure.pi (fun _ ↦ gaussianReal 0 (sigma ^ 2 * C ^ 2).toNNReal)))

noncomputable def auditRun {D : Type} {N p : ℕ}
    (g : (Fin p → ℝ) → D → (Fin p → ℝ)) (C : ℝ) (L : ℕ)
    (eta : ℕ → ℝ) (theta : Fin p → ℝ) (d : Fin N → Option D) :
    (T : ℕ) → (Fin T → ((Fin N → Bool) × (Fin p → ℝ))) → (Fin p → ℝ)
  | 0, _ => theta
  | T + 1, tape =>
    let prev := auditRun g C L eta theta d T (fun t ↦ tape t.castSucc)
    let seed := tape (Fin.last T)
    fun j ↦ prev j - eta T / L *
      ((∑ i, if seed.1 i then (d i).elim 0 (fun x ↦ auditClip C (g prev x) j) else 0) + seed.2 j)

noncomputable def auditSGD {D : Type} (N p T L : ℕ) (q : unitInterval) (sigma C : ℝ)
    (eta : ℕ → ℝ) (theta : Fin p → ℝ) (g : (Fin p → ℝ) → D → (Fin p → ℝ))
    (d : Fin N → Option D) : Measure (Fin p → ℝ) :=
  (auditTape N p T q sigma C).map (auditRun g C L eta theta d T)

def claim_1 : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ (D : Type) (N L T p : ℕ), 1 ≤ L → L ≤ N → 1 ≤ T → 1 ≤ p →
    ∀ (q : unitInterval), (q : ℝ) = (L : ℝ) / N →
    ∀ (C : ℝ) (eta : ℕ → ℝ) (theta : Fin p → ℝ)
      (g : (Fin p → ℝ) → D → (Fin p → ℝ)),
    0 < C → (∀ t, 0 < eta t) → (∀ x, Measurable (fun z ↦ g z x)) →
    ∀ e delta sigma : ℝ, 0 < e → e < c₁ * (q : ℝ) ^ 2 * T →
    0 < delta → delta < 1 →
    c₂ * (q : ℝ) * Real.sqrt (T * Real.log (1 / delta)) / e ≤ sigma →
    auditMeasureDP auditAdjacent (auditSGD N p T L q sigma C eta theta g) e delta

noncomputable def auditSample {D : Type} {N p : ℕ} (f : D → (Fin p → ℝ))
    (d : Fin N → Option D) (seed : (Fin N → Bool) × (Fin p → ℝ)) : Fin p → ℝ :=
  fun j ↦ (∑ i, if seed.1 i then (d i).elim 0 (fun x ↦ f x j) else 0) + seed.2 j

noncomputable def auditSampleLaw {D : Type} (N p : ℕ) (q : unitInterval) (sigma : ℝ)
    (f : D → (Fin p → ℝ)) (d : Fin N → Option D) : Measure (Fin p → ℝ) :=
  ((Measure.pi (fun _ : Fin N ↦ bernoulliMeasure true false q)).prod
    (Measure.pi (fun _ : Fin p ↦ gaussianReal 0 (sigma ^ 2).toNNReal))).map (auditSample f d)

def auditMomentBound {R : Type} [MeasurableSpace R] (P Q : Measure R) (t A : ℝ) : Prop :=
  P ≪ Q ∧
    (∫⁻ r, ENNReal.ofReal (Real.exp (t * Real.log ((P.rnDeriv Q r).toReal))) ∂P) ≤
      ENNReal.ofReal (Real.exp A)

def claim_3 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (D : Type) (N p : ℕ), 1 ≤ p →
    ∀ (f : D → (Fin p → ℝ)), (∀ x, auditNorm (f x) ≤ 1) →
    ∀ (sigma : ℝ) (q : unitInterval), 1 ≤ sigma → 0 < (q : ℝ) →
      (q : ℝ) < 1 / (16 * sigma) →
    ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ sigma ^ 2 * Real.log (1 / ((q : ℝ) * sigma)) →
    ∀ d d' : Fin N → Option D, auditAdjacent d d' →
      auditMomentBound (auditSampleLaw N p q sigma f d) (auditSampleLaw N p q sigma f d') l
        ((q : ℝ) ^ 2 * l * (l + 1) / ((1 - (q : ℝ)) * sigma ^ 2) +
          K * (q : ℝ) ^ 3 * (l : ℝ) ^ 3 / sigma ^ 3)

noncomputable def auditSearchLaw {D R : Type} [MeasurableSpace R]
    (M : D → Measure R) [∀ d, IsProbabilityMeasure (M d)] (score : D → R → ℝ) (m : ℕ)
    (run : (R → ℝ) → (Fin m → R) × ℝ → R) (d : D) : Measure R :=
  ((Measure.pi (fun _ : Fin m ↦ M d)).prod (gaussianReal 0 1)).map
    (run (score d))

def claim_5 : Prop :=
  ∀ (D R : Type) [MeasurableSpace R]
    (adj : D → D → Prop), (∀ d d', adj d d' → adj d' d) →
    ∀ (M : D → Measure R) [∀ d, IsProbabilityMeasure (M d)]
      (score : D → R → ℝ) (e Q p : ℝ), 0 ≤ e → (∀ d, Measurable (score d)) →
    auditMeasureDP adj M e 0 →
    (∀ d d', adj d d' → ∀ r, |score d r - score d' r| ≤ 1) →
    0 < p → p < 1 →
    (∀ d, ENNReal.ofReal p ≤ M d {r | Q ≤ score d r}) →
    ∀ delta e' : ℝ, 0 < delta → delta < 1 → 0 < e' → e' < 1 / 2 →
    ∃ (m : ℕ) (run : (R → ℝ) → (Fin m → R) × ℝ → R),
      m = Nat.ceil ((1 / (e' * delta * p)) ^ 2 * Real.log (1 / (e' * delta * p))) ∧
      (∀ d, Measurable (run (score d))) ∧
      (∀ d, ENNReal.ofReal (1 - delta) ≤
        auditSearchLaw M score m run d
          {r | Q - 4 / e' * Real.log (1 / (e' * delta * p)) ≤ score d r}) ∧
      auditMeasureDP adj (auditSearchLaw M score m run) (e + 8 * e') 0

theorem audit_gaussian_tail (v : NNReal) (hv : 0 < v) (a : ℝ) (ha : 0 ≤ a) :
    (gaussianReal 0 v).real {z : ℝ | a ≤ z} ≤ Real.exp (-a ^ 2 / (2 * v)) := by
  have ht : 0 ≤ a / (v : ℝ) := div_nonneg ha hv.le
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := id) a ht
    (integrable_exp_mul_gaussianReal (a / (v : ℝ)))
  simp only [mgf_id_gaussianReal, zero_mul, zero_add] at h
  rw [← Real.exp_add] at h
  convert h using 1
  congr 1
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  field_simp [ne_of_gt hvR]
  ring

theorem audit_separating_time (K a : ℝ) (hK : 0 < K) (ha : 0 < a) :
    ∃ T : ℕ, 1 ≤ T ∧ 9 / (T : ℝ) < 1 / 8 ∧
      Real.exp (-(T : ℝ) ^ 2 / (288 * K)) < 1 / 8 ∧
      Real.exp (a * T - (T : ℝ) ^ 2 / (32 * K)) < 1 / 8 := by
  obtain ⟨T, hT⟩ := exists_nat_gt (max 72 (max (2304 * K) (32 * K * (a + 1))))
  have h72 : (72 : ℝ) < T := lt_of_le_of_lt (le_max_left _ _) hT
  have h2304 : 2304 * K < T :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hT
  have h32 : 32 * K * (a + 1) < T :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hT
  have ht : (0 : ℝ) < T := by linarith
  have hex : Real.exp (-8 : ℝ) < 1 / 8 := by
    have h := Real.add_one_le_exp (8 : ℝ)
    rw [Real.exp_neg]
    rw [← one_div (Real.exp 8)]
    apply (div_lt_div_iff₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 8)).2
    linarith
  have hq : 8 < (T : ℝ) ^ 2 / (288 * K) := by
    apply (lt_div_iff₀ (by positivity : 0 < 288 * K)).2
    nlinarith
  have hlin : a * T - (T : ℝ) ^ 2 / (32 * K) < -8 := by
    have hm := mul_lt_mul_of_pos_right h32 ht
    have hd : (a + 1) * T < (T : ℝ) ^ 2 / (32 * K) := by
      apply (lt_div_iff₀ (by positivity : 0 < 32 * K)).2
      nlinarith
    linarith
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (1 : ℝ) ≤ T by linarith)
  · apply (div_lt_div_iff₀ ht (by norm_num : (0 : ℝ) < 8)).2
    linarith
  · have hd : -(T : ℝ) ^ 2 / (288 * K) < -8 := by
      simpa only [neg_div] using (neg_lt_neg hq)
    exact (Real.exp_lt_exp.2 hd).trans hex
  · exact (Real.exp_lt_exp.2 hlin).trans hex


noncomputable def auditCounterData (b : Bool) : Fin 2 → Option ℝ :=
  ![if b then some 1 else none, some 0]

theorem audit_counter_adjacent : auditAdjacent (auditCounterData true) (auditCounterData false) := by
  refine ⟨0, 1, ?_, Or.inl ⟨rfl, rfl⟩⟩
  intro j hj
  fin_cases j <;> simp_all [auditCounterData]

theorem audit_counter_run (b : Bool) (T : ℕ)
    (tape : Fin T → ((Fin 2 → Bool) × (Fin 1 → ℝ))) :
    auditRun (fun _ x _ ↦ -x) 1 1 (fun _ ↦ 1) (fun _ ↦ 0)
      (auditCounterData b) T tape 0 =
      (∑ t : Fin T, if b && (tape t).1 0 then (1 : ℝ) else 0) -
        ∑ t : Fin T, (tape t).2 0 := by
  induction T with
  | zero => simp [auditRun]
  | succ T ih =>
    simp only [auditRun]
    rw [ih]
    simp only [Fin.sum_univ_castSucc]
    have hc (x : ℝ) (hx : x = 0 ∨ x = 1) :
        auditClip 1 (fun _ : Fin 1 ↦ -x) 0 = -x := by
      rcases hx with rfl | rfl <;> norm_num [auditClip, auditNorm, Fin.sum_univ_one]
    simp only [Fin.sum_univ_two, auditCounterData, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, one_div, div_one, mul_one,
      Option.elim_some, hc 0 (Or.inl rfl), hc 1 (Or.inr rfl)]
    cases b <;> cases h0 : (tape (Fin.last T)).1 0 <;>
      cases h1 : (tape (Fin.last T)).1 1 <;>
      norm_num [h0, h1, auditClip, auditNorm, Fin.sum_univ_one] <;> ring

theorem audit_sum_gaussian {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ) (v : NNReal)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) (gaussianReal 0 v) P) :
    HasLaw (fun ω ↦ ∑ i, X i ω) (gaussianReal 0 (Fintype.card ι * v)) P := by
  have hg := hi.hasGaussianLaw_fun_sum (fun i ↦ (hl i).hasGaussianLaw)
  have hmom : ∫ ω, (∑ i, X i ω) ∂P = 0 := by
    rw [integral_finsetSum _ (fun i _ ↦ (hl i).hasGaussianLaw.integrable)]
    simp only [(hl _).integral_eq, integral_id_gaussianReal, Finset.sum_const_zero]
  have hv : variance (fun ω ↦ ∑ i, X i ω) P = Fintype.card ι * (v : ℝ) := by
    have hh := IndepFun.variance_sum (s := Finset.univ)
      (fun i _ ↦ (hl i).hasGaussianLaw.memLp_two)
      (fun i _ j _ hij ↦ hi.indepFun hij)
    have hh' : variance (∑ i, X i) P = Fintype.card ι * (v : ℝ) := by
      simpa only [(hl _).variance_eq, variance_id_gaussianReal,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hh
    convert hh' using 1
    congr 1
    ext ω
    simp
  refine ⟨(by fun_prop), ?_⟩
  rw [hg.map_eq_gaussianReal, hmom, hv]
  congr 1
  apply NNReal.eq
  simp [mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) v.coe_nonneg]

theorem audit_noise_law (T : ℕ) (q : unitInterval) (sigma : ℝ) :
    HasLaw (fun tape : Fin T → ((Fin 2 → Bool) × (Fin 1 → ℝ)) ↦
      ∑ t, (tape t).2 0)
      (gaussianReal 0 (T * (sigma ^ 2).toNNReal)) (auditTape 2 1 T q sigma 1) := by
  let μ := (Measure.pi (fun _ : Fin 2 ↦ bernoulliMeasure true false q)).prod
    (Measure.pi (fun _ : Fin 1 ↦ gaussianReal 0 (sigma ^ 2).toNNReal))
  have hm : Measurable (fun x : (Fin 2 → Bool) × (Fin 1 → ℝ) ↦ x.2 0) := by
    fun_prop
  have hl : HasLaw (fun x : (Fin 2 → Bool) × (Fin 1 → ℝ) ↦ x.2 0)
      (gaussianReal 0 (sigma ^ 2).toNNReal) μ :=
    ((measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 (sigma ^ 2).toNNReal) 0).comp
      measurePreserving_snd).hasLaw
  have hi := iIndepFun_pi (μ := fun _ : Fin T ↦ μ) (fun _ ↦ hm.aemeasurable)
  have h := audit_sum_gaussian (Measure.pi (fun _ : Fin T ↦ μ))
    (fun t tape ↦ (tape t).2 0) (sigma ^ 2).toNNReal
    (fun _ ↦ by fun_prop) hi
    (fun t ↦ hl.comp (measurePreserving_eval (fun _ : Fin T ↦ μ) t).hasLaw)
  simpa [auditTape, μ] using h

noncomputable def auditHalf : unitInterval := ⟨1 / 2, by norm_num⟩

theorem audit_coin_tail (T : ℕ) (hT : 1 ≤ T) (sigma : ℝ) :
    auditTape 2 1 T auditHalf sigma 1
      {tape | (∑ t, if (tape t).1 0 then (1 : ℝ) else 0) < (T : ℝ) / 3} ≤
        ENNReal.ofReal (9 / (T : ℝ)) := by
  let μ := (Measure.pi (fun _ : Fin 2 ↦ bernoulliMeasure true false auditHalf)).prod
    (Measure.pi (fun _ : Fin 1 ↦ gaussianReal 0 (sigma ^ 2).toNNReal))
  let P := Measure.pi (fun _ : Fin T ↦ μ)
  let X : Fin T → (Fin T → ((Fin 2 → Bool) × (Fin 1 → ℝ))) → ℝ :=
    fun t tape ↦ if (tape t).1 0 then 1 else 0
  have hm : Measurable (fun x : (Fin 2 → Bool) × (Fin 1 → ℝ) ↦
      if x.1 0 then (1 : ℝ) else 0) :=
    (measurable_of_countable (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      ((measurable_pi_apply 0).comp measurable_fst)
  have hmX t : Measurable (X t) := hm.comp (measurable_pi_apply t)
  have hi : iIndepFun X P := iIndepFun_pi (fun _ ↦ hm.aemeasurable)
  have hb t : ∀ᵐ tape ∂P, X t tape ∈ Set.Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall (fun tape ↦ by dsimp [X]; split <;> norm_num)
  have hmem t : MemLp (X t) 2 P := memLp_of_bounded (hb t) (hmX t).aestronglyMeasurable 2
  have hl t : HasLaw (fun tape : Fin T → ((Fin 2 → Bool) × (Fin 1 → ℝ)) ↦
      (tape t).1 0) (bernoulliMeasure true false auditHalf) P :=
    (((measurePreserving_eval (fun _ : Fin 2 ↦ bernoulliMeasure true false auditHalf) 0).comp
      measurePreserving_fst).comp (measurePreserving_eval (fun _ : Fin T ↦ μ) t)).hasLaw
  have hmean t : ∫ tape, X t tape ∂P = 1 / 2 := by
    have hh := (hl t).integral_comp
      (f := fun b : Bool ↦ if b then (1 : ℝ) else 0) (by fun_prop)
    simpa [X, Function.comp_def, integral_bernoulliMeasure, auditHalf] using hh
  have hmeanSum : ∫ tape, (∑ t, X t tape) ∂P = (T : ℝ) / 2 := by
    rw [integral_finsetSum _ (fun t _ ↦ (hmem t).integrable (by norm_num))]
    simp [hmean, div_eq_mul_inv]
  have hv : variance (fun tape ↦ ∑ t, X t tape) P ≤ (T : ℝ) / 4 := by
    have hh := IndepFun.variance_sum (s := Finset.univ) (fun t _ ↦ hmem t)
      (fun i _ j _ hij ↦ hi.indepFun hij)
    have he : (fun tape ↦ ∑ t, X t tape) = ∑ t, X t := by ext tape; simp
    rw [he, hh]
    calc
      _ ≤ ∑ t : Fin T, (1 / 4 : ℝ) := Finset.sum_le_sum (fun t _ ↦ by
        have h := variance_le_sq_of_bounded (hb t) (hmX t).aemeasurable
        norm_num at h ⊢
        exact h)
      _ = _ := by simp [div_eq_mul_inv]
  have ht : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  have hh := meas_ge_le_variance_div_sq
    (memLp_finsetSum Finset.univ (fun t _ ↦ hmem t)) (by positivity : 0 < (T : ℝ) / 6)
  rw [hmeanSum] at hh
  have hs : {tape | (∑ t, X t tape) < (T : ℝ) / 3} ⊆
      {tape | (T : ℝ) / 6 ≤ |(∑ t, X t tape) - (T : ℝ) / 2|} := by
    intro tape h
    simp only [Set.mem_setOf_eq] at *
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hd : variance (fun tape ↦ ∑ t, X t tape) P / ((T : ℝ) / 6) ^ 2 ≤ 9 / T := by
    calc
      _ ≤ ((T : ℝ) / 4) / ((T : ℝ) / 6) ^ 2 :=
        div_le_div_of_nonneg_right hv (sq_nonneg _)
      _ = _ := by field_simp; ring
  simpa [auditTape, μ, P, X] using
    (measure_mono hs).trans (hh.trans (ENNReal.ofReal_le_ofReal hd))

theorem audit_counter_measurable (b : Bool) (T : ℕ) :
    Measurable (auditRun (p := 1) (fun _ x _ ↦ -x) 1 1 (fun _ ↦ 1) (fun _ ↦ 0)
      (auditCounterData b) T) := by
  have he : auditRun (p := 1) (fun _ x _ ↦ -x) 1 1 (fun _ ↦ 1) (fun _ ↦ 0)
      (auditCounterData b) T = (fun tape _ ↦
        (∑ t : Fin T, if b && (tape t).1 0 then (1 : ℝ) else 0) -
          ∑ t : Fin T, (tape t).2 0) := by
    funext tape j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact audit_counter_run b T tape
  rw [he]
  have hm t : Measurable (fun tape : Fin T → ((Fin 2 → Bool) × (Fin 1 → ℝ)) ↦
      if b && (tape t).1 0 then (1 : ℝ) else 0) :=
    (measurable_of_countable (f := fun bit : Bool ↦ if b && bit then (1 : ℝ) else 0)).comp
      ((measurable_pi_apply 0).comp (measurable_fst.comp (measurable_pi_apply t)))
  fun_prop

theorem audit_counter_event (b : Bool) (T : ℕ) (sigma r : ℝ) :
    auditSGD 2 1 T 1 auditHalf sigma 1 (fun _ ↦ 1) (fun _ ↦ 0)
      (fun _ x _ ↦ -x) (auditCounterData b) {v | r ≤ v 0} =
    auditTape 2 1 T auditHalf sigma 1 {tape |
      r ≤ (∑ t, if b && (tape t).1 0 then (1 : ℝ) else 0) -
        ∑ t, (tape t).2 0} := by
  rw [auditSGD, Measure.map_apply (audit_counter_measurable b T)
    (measurableSet_le measurable_const (measurable_pi_apply 0))]
  congr 1
  ext tape
  simp only [Set.mem_preimage, Set.mem_setOf_eq, audit_counter_run]

theorem audit_counter_parameters (c₁ c₂ : ℝ) (h₁ : 0 < c₁) (h₂ : 0 < c₂)
    (T : ℕ) (hT : 1 ≤ T) :
    let e := c₁ / 8 * T
    let sigma := c₂ * (1 / 2) * Real.sqrt (T * Real.log 2) / e
    0 < e ∧ e < c₁ * (auditHalf : ℝ) ^ 2 * T ∧
      (T : ℝ) * sigma ^ 2 = 16 * c₂ ^ 2 * Real.log 2 / c₁ ^ 2 := by
  have ht : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  dsimp
  refine ⟨by positivity, ?_, ?_⟩
  · dsimp [auditHalf]
    nlinarith [mul_pos h₁ ht]
  · rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (T : ℝ) * Real.log 2)]
    field_simp
    <;> ring

set_option maxHeartbeats 800000 in
theorem refute_claim_1 : ¬ claim_1 := by
  rintro ⟨c₁, c₂, h₁, h₂, hc⟩
  let K := 16 * c₂ ^ 2 * Real.log 2 / c₁ ^ 2
  let a := c₁ / 8
  have hK : 0 < K := by dsimp [K]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨T, hT, hcoin, hnoise, hexp⟩ := audit_separating_time K a hK ha
  let e := a * T
  let sigma := c₂ * (1 / 2) * Real.sqrt (T * Real.log 2) / e
  obtain ⟨he, heup, hvar⟩ := audit_counter_parameters c₁ c₂ h₁ h₂ T hT
  change 0 < e at he
  change e < c₁ * (auditHalf : ℝ) ^ 2 * T at heup
  change (T : ℝ) * sigma ^ 2 = K at hvar
  have ht : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  let P := auditTape 2 1 T auditHalf sigma 1
  letI : IsProbabilityMeasure P := by dsimp [P, auditTape]; infer_instance
  let W := fun tape : Fin T → ((Fin 2 → Bool) × (Fin 1 → ℝ)) ↦ ∑ t, (tape t).2 0
  let B := fun tape : Fin T → ((Fin 2 → Bool) × (Fin 1 → ℝ)) ↦
    ∑ t, if (tape t).1 0 then (1 : ℝ) else 0
  have hmW : Measurable W := by dsimp [W]; fun_prop
  have hmB : Measurable B := by
    apply Finset.measurable_sum
    intro t _
    exact (measurable_of_countable (f := fun bit : Bool ↦ if bit then (1 : ℝ) else 0)).comp
      ((measurable_pi_apply 0).comp (measurable_fst.comp (measurable_pi_apply t)))
  have hv : (T * (sigma ^ 2).toNNReal : NNReal) = ⟨K, hK.le⟩ := by
    apply NNReal.eq
    change (T : ℝ) * ((sigma ^ 2).toNNReal : ℝ) = K
    simpa [max_eq_left (sq_nonneg sigma)] using hvar
  have hl : HasLaw W (gaussianReal 0 ⟨K, hK.le⟩) P := by
    have h := audit_noise_law T auditHalf sigma
    rw [hv] at h
    exact h
  have hn : HasLaw (fun tape ↦ -W tape) (gaussianReal 0 ⟨K, hK.le⟩) P := by
    have hh : HasLaw (fun x : ℝ ↦ -x) (gaussianReal 0 ⟨K, hK.le⟩)
        (gaussianReal 0 ⟨K, hK.le⟩) :=
      ⟨measurable_neg.aemeasurable, by simpa using (gaussianReal_map_neg (μ := 0) (v := ⟨K, hK.le⟩))⟩
    exact hh.comp hl
  have hcR : P.real {tape | B tape < (T : ℝ) / 3} < 1 / 8 := by
    have h := ENNReal.toReal_mono (by finiteness) (audit_coin_tail T hT sigma)
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    exact h.trans_lt hcoin
  have hnR : P.real {tape | (T : ℝ) / 12 < W tape} < 1 / 8 := by
    have h := audit_gaussian_tail ⟨K, hK.le⟩ hK ((T : ℝ) / 12) (by positivity)
    change (gaussianReal 0 ⟨K, hK.le⟩).real {z | (T : ℝ) / 12 ≤ z} ≤
      Real.exp (-((T : ℝ) / 12) ^ 2 / (2 * K)) at h
    have heq : -((T : ℝ) / 12) ^ 2 / (2 * K) = -(T : ℝ) ^ 2 / (288 * K) := by ring
    rw [heq] at h
    have hs : {tape | (T : ℝ) / 12 < W tape} ⊆ {tape | (T : ℝ) / 12 ≤ W tape} := by
      intro tape hx
      change (T : ℝ) / 12 ≤ W tape
      exact le_of_lt hx
    exact ((measureReal_mono (μ := P) hs).trans
      ((hl.measureReal_eq measurableSet_Ici).le.trans h)).trans_lt hnoise
  have hbad : P.real {tape | B tape - W tape < (T : ℝ) / 4} < 1 / 4 := by
    have hs : {tape | B tape - W tape < (T : ℝ) / 4} ⊆
        {tape | B tape < (T : ℝ) / 3} ∪ {tape | (T : ℝ) / 12 < W tape} := by
      intro tape h
      by_cases hb : B tape < (T : ℝ) / 3
      · exact Or.inl hb
      · exact Or.inr (by dsimp at h ⊢; linarith)
    have hh := (measureReal_mono (μ := P) hs).trans (measureReal_union_le _ _)
    linarith
  have hgood : 3 / 4 < P.real {tape | (T : ℝ) / 4 ≤ B tape - W tape} := by
    have hh := measureReal_compl (μ := P) (s := {tape | B tape - W tape < (T : ℝ) / 4})
      (measurableSet_lt (hmB.sub hmW) measurable_const)
    simp only [Set.compl_setOf, not_lt, probReal_univ] at hh
    linarith
  have hupper : Real.exp e * P.real {tape | (T : ℝ) / 4 ≤ -W tape} < 1 / 8 := by
    have h := audit_gaussian_tail ⟨K, hK.le⟩ hK ((T : ℝ) / 4) (by positivity)
    change (gaussianReal 0 ⟨K, hK.le⟩).real {z | (T : ℝ) / 4 ≤ z} ≤
      Real.exp (-((T : ℝ) / 4) ^ 2 / (2 * K)) at h
    have heq : -((T : ℝ) / 4) ^ 2 / (2 * K) = -(T : ℝ) ^ 2 / (32 * K) := by ring
    rw [heq] at h
    have hh := mul_le_mul_of_nonneg_left
      ((hn.measureReal_eq measurableSet_Ici).le.trans h) (Real.exp_pos e).le
    rw [← Real.exp_add] at hh
    exact hh.trans_lt (by simpa [e, sub_eq_add_neg, neg_div] using hexp)
  have hp := hc ℝ 2 1 T 1 (by norm_num) (by norm_num) hT (by norm_num)
    auditHalf (by norm_num [auditHalf]) 1 (fun _ ↦ 1) (fun _ ↦ 0)
    (fun _ x _ ↦ -x) (by norm_num) (by intro; norm_num)
    (by intro; exact measurable_const) e (1 / 2) sigma he heup
    (by norm_num) (by norm_num) (by simpa [sigma, auditHalf] using (le_refl sigma))
  have hdp := hp (auditCounterData true) (auditCounterData false) audit_counter_adjacent
    {v | (T : ℝ) / 4 ≤ v 0} (measurableSet_le measurable_const (measurable_pi_apply 0))
  rw [audit_counter_event, audit_counter_event] at hdp
  simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Finset.sum_const_zero, zero_sub] at hdp
  have hdpR := ENNReal.toReal_mono (by finiteness) hdp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos e).le, ENNReal.toReal_ofReal (by norm_num)] at hdpR
  change P.real {tape | (T : ℝ) / 4 ≤ B tape - W tape} ≤
    Real.exp e * P.real {tape | (T : ℝ) / 4 ≤ -W tape} + 1 / 2 at hdpR
  linarith

theorem audit_mixture_power_le {ι : Type} [Fintype ι]
    (w a b : ι → ℝ) (l : ℕ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i)
    (hB : 0 < ∑ i, w i * b i) :
    (∑ i, w i * a i) ^ (l + 1) / (∑ i, w i * b i) ^ l ≤
      ∑ i, w i * (a i ^ (l + 1) / b i ^ l) := by
  let B := ∑ i, w i * b i
  have hB0 : B ≠ 0 := ne_of_gt hB
  have hs : ∑ i, w i * b i / B = 1 := by
    rw [← Finset.sum_div]
    exact div_self hB0
  have hc := (convexOn_pow (𝕜 := ℝ) (l + 1)).map_sum_le
    (t := Finset.univ) (w := fun i ↦ w i * b i / B)
    (p := fun i ↦ a i / b i)
    (fun i _ ↦ div_nonneg (mul_nonneg (hw i) (hb i).le) hB.le) hs
    (fun i _ ↦ div_nonneg (ha i) (hb i).le)
  simp only [smul_eq_mul] at hc
  have hsum : ∑ i, w i * b i / B * (a i / b i) = (∑ i, w i * a i) / B := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [ne_of_gt (hb i)]
  rw [hsum] at hc
  have hc' := mul_le_mul_of_nonneg_left hc hB.le
  have hleft : B * ((∑ i, w i * a i) / B) ^ (l + 1) =
      (∑ i, w i * a i) ^ (l + 1) / B ^ l := by
    rw [div_pow, pow_succ]
    field_simp [hB0]
    ring
  have hright : B * (∑ i, w i * b i / B * (a i / b i) ^ (l + 1)) =
      ∑ i, w i * (a i ^ (l + 1) / b i ^ l) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [div_pow, pow_succ (b i)]
    field_simp [hB0, ne_of_gt (hb i)]
  rw [hleft, hright] at hc'
  exact hc'

theorem audit_positive_density_ratio {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (a b : Ω → ℝ) (ha : Measurable a) (hb : Measurable b)
    (hbp : ∀ x, 0 < b x) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (a x)) =
      (μ.withDensity (fun x ↦ ENNReal.ofReal (b x))).withDensity
        (fun x ↦ ENNReal.ofReal (a x / b x)) := by
  rw [← withDensity_mul μ (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  change ENNReal.ofReal (a x) = ENNReal.ofReal (b x) * ENNReal.ofReal (a x / b x)
  rw [← ENNReal.ofReal_mul (hbp x).le]
  congr 1
  field_simp [ne_of_gt (hbp x)]

theorem audit_positive_density_ac {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (a b : Ω → ℝ) (ha : Measurable a) (hb : Measurable b)
    (hbp : ∀ x, 0 < b x) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (a x)) ≪
      μ.withDensity (fun x ↦ ENNReal.ofReal (b x)) := by
  rw [audit_positive_density_ratio μ a b ha hb hbp]
  exact withDensity_absolutelyContinuous _ _

theorem audit_unit_gaussian_projection {ι : Type} [Fintype ι]
    (v : NNReal) (c : ι → ℝ) (hc : ∑ i, (c i) ^ 2 = 1) :
    HasLaw (fun x : ι → ℝ ↦ ∑ i, c i * x i) (gaussianReal 0 v)
      (Measure.pi (fun _ : ι ↦ gaussianReal 0 v)) := by
  let P := Measure.pi (fun _ : ι ↦ gaussianReal 0 v)
  let X : ι → (ι → ℝ) → ℝ := fun i x ↦ c i * x i
  have hl i : HasLaw (X i) (gaussianReal 0 (NNReal.mk ((c i) ^ 2) (sq_nonneg _) * v)) P := by
    simpa only [mul_zero] using
      gaussianReal_const_mul (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 v) i).hasLaw (c i)
  have hi : iIndepFun X P := iIndepFun_pi (fun _ ↦ by fun_prop)
  have hg := hi.hasGaussianLaw_fun_sum (fun i ↦ (hl i).hasGaussianLaw)
  have hm : ∫ x, (∑ i, X i x) ∂P = 0 := by
    rw [integral_finsetSum _ (fun i _ ↦ (hl i).hasGaussianLaw.integrable)]
    simp only [(hl _).integral_eq, integral_id_gaussianReal, Finset.sum_const_zero]
  have hv : variance (fun x ↦ ∑ i, X i x) P = (v : ℝ) := by
    have hh := IndepFun.variance_sum (s := Finset.univ)
      (fun i _ ↦ (hl i).hasGaussianLaw.memLp_two)
      (fun i _ j _ hij ↦ hi.indepFun hij)
    have he : (fun x ↦ ∑ i, X i x) = ∑ i, X i := by ext x; simp
    rw [he, hh]
    simp only [(hl _).variance_eq, variance_id_gaussianReal, NNReal.coe_mul]
    change (∑ i, (c i) ^ 2 * (v : ℝ)) = (v : ℝ)
    rw [← Finset.sum_mul, hc, one_mul]
  refine ⟨(by exact (Finset.measurable_sum _ (fun i _ ↦ measurable_const.mul (measurable_pi_apply i))).aemeasurable), ?_⟩
  change P.map (fun x ↦ ∑ i, X i x) = _
  rw [hg.map_eq_gaussianReal, hm, hv, Real.toNNReal_coe]

theorem audit_density_moment_formula {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (a b : Ω → ℝ) (ha : Measurable a) (hb : Measurable b)
    (hap : ∀ x, 0 < a x) (hbp : ∀ x, 0 < b x)
    [SigmaFinite (μ.withDensity (fun x ↦ ENNReal.ofReal (b x)))] (l : ℕ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp ((l : ℝ) * Real.log
      (((μ.withDensity (fun x ↦ ENNReal.ofReal (a x))).rnDeriv
        (μ.withDensity (fun x ↦ ENNReal.ofReal (b x)))) x).toReal))
        ∂μ.withDensity (fun x ↦ ENNReal.ofReal (a x))) =
      ∫⁻ x, ENNReal.ofReal (a x ^ (l + 1) / b x ^ l) ∂μ := by
  let P := μ.withDensity (fun x ↦ ENNReal.ofReal (a x))
  let Q := μ.withDensity (fun x ↦ ENNReal.ofReal (b x))
  have hratio := audit_positive_density_ratio μ a b ha hb hbp
  have hac : P ≪ Q := audit_positive_density_ac μ a b ha hb hbp
  have hr : P.rnDeriv Q =ᵐ[Q] (fun x ↦ ENNReal.ofReal (a x / b x)) := by
    change (μ.withDensity (fun x ↦ ENNReal.ofReal (a x))).rnDeriv Q =ᵐ[Q] _
    rw [hratio]
    exact Measure.rnDeriv_withDensity Q (by fun_prop)
  have he : (∫⁻ x, ENNReal.ofReal (Real.exp ((l : ℝ) * Real.log ((P.rnDeriv Q x).toReal))) ∂P) =
      ∫⁻ x, ENNReal.ofReal ((a x / b x) ^ l) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hac.ae_eq hr] with x hx
    rw [hx, ENNReal.toReal_ofReal (div_pos (hap x) (hbp x)).le,
      Real.exp_nat_mul, Real.exp_log (div_pos (hap x) (hbp x))]
  change (∫⁻ x, ENNReal.ofReal (Real.exp ((l : ℝ) * Real.log ((P.rnDeriv Q x).toReal))) ∂P) = _
  rw [he]
  change (∫⁻ x, ENNReal.ofReal ((a x / b x) ^ l)
    ∂μ.withDensity (fun x ↦ ENNReal.ofReal (a x))) = _
  rw [lintegral_withDensity_eq_lintegral_mul μ (by fun_prop) (by fun_prop)]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal (a x) * ENNReal.ofReal ((a x / b x) ^ l) = _
  rw [← ENNReal.ofReal_mul (hap x).le]
  congr 1
  rw [div_pow, pow_succ]
  ring

theorem audit_integrable_exp_affine_gaussian (v : NNReal) (a b : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (a * z + b)) (gaussianReal 0 v) := by
  simp_rw [Real.exp_add]
  exact (integrable_exp_mul_gaussianReal a).mul_const (Real.exp b)

theorem audit_integral_exp_affine_gaussian (v : NNReal) (a b : ℝ) :
    (∫ z : ℝ, Real.exp (a * z + b) ∂gaussianReal 0 v) =
      Real.exp (b + (v : ℝ) * a ^ 2 / 2) := by
  simp_rw [Real.exp_add]
  rw [integral_mul_const]
  have hm : (∫ z : ℝ, Real.exp (a * z) ∂gaussianReal 0 v) =
      Real.exp ((v : ℝ) * a ^ 2 / 2) := by
    simpa only [mgf, id_eq, zero_mul, zero_add] using
      congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) a
  rw [hm, mul_comm]

theorem audit_integral_exp_affine_gaussian_pow (v : NNReal) (a b : ℝ) (n : ℕ) :
    (∫ z : ℝ, (Real.exp (a * z + b)) ^ n ∂gaussianReal 0 v) =
      Real.exp ((n : ℝ) * b + (v : ℝ) * ((n : ℝ) * a) ^ 2 / 2) := by
  have he (z : ℝ) : (Real.exp (a * z + b)) ^ n =
      Real.exp (((n : ℝ) * a) * z + (n : ℝ) * b) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  exact audit_integral_exp_affine_gaussian v _ _

theorem audit_exp_sub_one_le_two_mul {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    Real.exp u - 1 ≤ 2 * u := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show 0 ≤ 1 - u by linarith) h0 (show 1 - u + u = 1 by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
  nlinarith [Real.exp_one_lt_d9]

theorem audit_gaussian_ratio_moment (v : NNReal) (hv : 0 < (v : ℝ))
    (r : ℝ) (n : ℕ) :
    (∫ z : ℝ, (Real.exp (r / (v : ℝ) * z - r ^ 2 / (2 * (v : ℝ)))) ^ n
      ∂gaussianReal 0 v) =
      Real.exp (((n : ℝ) ^ 2 - n) * r ^ 2 / (2 * (v : ℝ))) := by
  have h := audit_integral_exp_affine_gaussian_pow v (r / (v : ℝ))
    (-r ^ 2 / (2 * (v : ℝ))) n
  simp only [sub_eq_add_neg, neg_div] at h ⊢
  rw [h]
  congr 1
  field_simp [ne_of_gt hv]
  ring

theorem audit_gaussian_ratio_integrable_pow (v : NNReal) (r : ℝ) (n : ℕ) :
    Integrable (fun z : ℝ ↦
      (Real.exp (r / (v : ℝ) * z - r ^ 2 / (2 * (v : ℝ)))) ^ n) (gaussianReal 0 v) := by
  have he (z : ℝ) : (Real.exp (r / (v : ℝ) * z - r ^ 2 / (2 * (v : ℝ)))) ^ n =
      Real.exp (((n : ℝ) * (r / (v : ℝ))) * z + (n : ℝ) * (-r ^ 2 / (2 * (v : ℝ)))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  exact audit_integrable_exp_affine_gaussian v _ _

theorem audit_gaussian_ratio_centered_second (v : NNReal) (hv : 0 < (v : ℝ)) (r : ℝ) :
    (∫ z : ℝ, (Real.exp (r / (v : ℝ) * z - r ^ 2 / (2 * (v : ℝ))) - 1) ^ 2
      ∂gaussianReal 0 v) = Real.exp (r ^ 2 / (v : ℝ)) - 1 := by
  let R := fun z : ℝ ↦ Real.exp (r / (v : ℝ) * z - r ^ 2 / (2 * (v : ℝ)))
  have hR : Integrable R (gaussianReal 0 v) := by
    simpa only [pow_one] using audit_gaussian_ratio_integrable_pow v r 1
  have hR2 : Integrable (fun z ↦ R z ^ 2) (gaussianReal 0 v) :=
    audit_gaussian_ratio_integrable_pow v r 2
  have hm : (∫ z, R z ∂gaussianReal 0 v) = 1 := by
    simpa using audit_gaussian_ratio_moment v hv r 1
  have hm2 : (∫ z, R z ^ 2 ∂gaussianReal 0 v) = Real.exp (r ^ 2 / (v : ℝ)) := by
    convert audit_gaussian_ratio_moment v hv r 2 using 1
    congr 1
    push_cast
    ring
  have he (z : ℝ) : (R z - 1) ^ 2 = R z ^ 2 - 2 * R z + 1 := by ring
  change (∫ z, (R z - 1) ^ 2 ∂gaussianReal 0 v) = _
  simp_rw [he]
  rw [integral_add (f := fun z ↦ R z ^ 2 - 2 * R z) (g := fun _ ↦ (1 : ℝ))
    (hR2.sub (hR.const_mul 2)) (integrable_const 1),
    integral_sub (f := fun z ↦ R z ^ 2) (g := fun z ↦ 2 * R z) hR2 (hR.const_mul 2),
    integral_const_mul, hm, hm2]
  simp
  ring

theorem audit_norm_sq {p : ℕ} (v : Fin p → ℝ) :
    auditNorm v ^ 2 = ∑ j, (v j) ^ 2 := by
  exact Real.sq_sqrt (Finset.sum_nonneg (fun j _ ↦ sq_nonneg (v j)))

theorem audit_norm_zero {p : ℕ} (v : Fin p → ℝ) (hv : auditNorm v = 0) : v = 0 := by
  have hs : ∑ j, (v j) ^ 2 = 0 := by rw [← audit_norm_sq v, hv]; norm_num
  funext j
  have h := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) ↦ sq_nonneg (v k))
    (Finset.mem_univ j)
  rw [hs] at h
  have hz : v j = 0 := by nlinarith [sq_nonneg (v j)]
  exact hz

theorem audit_norm_unit_coefficients {p : ℕ} (v : Fin p → ℝ) (hv : 0 < auditNorm v) :
    ∑ j, (v j / auditNorm v) ^ 2 = 1 := by
  simp_rw [div_pow]
  rw [← Finset.sum_div, ← audit_norm_sq v, div_self (pow_ne_zero _ (ne_of_gt hv))]

theorem audit_norm_gaussian_projection {p : ℕ} (v : Fin p → ℝ)
    (hv : 0 < auditNorm v) (s : NNReal) :
    HasLaw (fun x : Fin p → ℝ ↦ ∑ j, (v j / auditNorm v) * x j)
      (gaussianReal 0 s) (Measure.pi (fun _ : Fin p ↦ gaussianReal 0 s)) :=
  audit_unit_gaussian_projection s _ (audit_norm_unit_coefficients v hv)

theorem audit_exp_variance_bound (r sigma : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs : 1 ≤ sigma) :
    Real.exp (r ^ 2 / sigma ^ 2) - 1 ≤ 2 / sigma ^ 2 := by
  have hspos : 0 < sigma := by linarith
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hs2 : 1 ≤ sigma ^ 2 := by nlinarith
  have hu0 : 0 ≤ r ^ 2 / sigma ^ 2 := div_nonneg (sq_nonneg r) (sq_nonneg sigma)
  have hu1 : r ^ 2 / sigma ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hspos)).2 (by linarith)
  calc
    _ ≤ 2 * (r ^ 2 / sigma ^ 2) := audit_exp_sub_one_le_two_mul hu0 hu1
    _ ≤ 2 * (1 / sigma ^ 2) := mul_le_mul_of_nonneg_left
      ((div_le_div_iff_of_pos_right (sq_pos_of_pos hspos)).2 hr2) (by norm_num)
    _ = _ := by ring

theorem audit_sampling_probability_bound (q sigma : ℝ)
    (hq : 0 < q) (hs : 1 ≤ sigma) (hqs : q < 1 / (16 * sigma)) :
    q < 1 / 16 ∧ 15 / 16 < 1 - q := by
  have hspos : 0 < sigma := by linarith
  have h := (lt_div_iff₀ (show 0 < 16 * sigma by positivity)).1 hqs
  have hh : q < 1 / 16 := by nlinarith
  exact ⟨hh, by linarith⟩

noncomputable def auditGaussianDensity {p : ℕ} (v : NNReal)
    (c x : Fin p → ℝ) : ℝ := ∏ j, gaussianPDFReal (c j) v (x j)

theorem audit_gaussian_density_pos {p : ℕ} (v : NNReal) (hv : v ≠ 0)
    (c x : Fin p → ℝ) : 0 < auditGaussianDensity v c x := by
  exact Finset.prod_pos (fun j _ ↦ gaussianPDFReal_pos _ _ _ hv)

theorem audit_gaussian_density_measurable {p : ℕ} (v : NNReal) (c : Fin p → ℝ) :
    Measurable (auditGaussianDensity v c) := by
  unfold auditGaussianDensity
  exact Finset.measurable_prod _ (fun j _ ↦
    (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply j))

theorem audit_gaussian_product_density {p : ℕ} (v : NNReal) (hv : v ≠ 0)
    (c : Fin p → ℝ) :
    Measure.pi (fun j ↦ gaussianReal (c j) v) =
      (Measure.pi (fun _ : Fin p ↦ (volume : Measure ℝ))).withDensity
        (fun x ↦ ENNReal.ofReal (auditGaussianDensity v c x)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have hi (j : Fin p) : Integrable (gaussianPDFReal (c j) v) (volume.restrict (s j)) :=
    (integrable_gaussianPDFReal _ _).restrict
  unfold auditGaussianDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
    (Filter.Eventually.of_forall (fun x ↦ (audit_gaussian_density_pos v hv c x).le))]
  rw [integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ integral_nonneg
    (fun x ↦ gaussianPDFReal_nonneg _ _ x))]
  apply Finset.prod_congr rfl
  intro j _
  rw [gaussianReal_of_var_ne_zero _ hv, withDensity_apply _ (hs j)]
  exact ofReal_integral_eq_lintegral_ofReal (hi j)
    (Filter.Eventually.of_forall (fun x ↦ gaussianPDFReal_nonneg _ _ x))

theorem audit_gaussian_shift_density {p : ℕ} (v : NNReal) (hv : v ≠ 0)
    (c : Fin p → ℝ) :
    (Measure.pi (fun _ : Fin p ↦ gaussianReal 0 v)).map (fun y j ↦ c j + y j) =
      (Measure.pi (fun _ : Fin p ↦ (volume : Measure ℝ))).withDensity
        (fun x ↦ ENNReal.ofReal (auditGaussianDensity v c x)) := by
  have hm (j : Fin p) : (gaussianReal 0 v).map (fun y ↦ c j + y) =
      gaussianReal (c j) v := by
    simpa using gaussianReal_map_const_add (μ := 0) (v := v) (c j)
  haveI (j : Fin p) : SigmaFinite ((gaussianReal 0 v).map (fun y ↦ c j + y)) := by
    rw [hm j]
    infer_instance
  rw [Measure.pi_map_pi (fun _ ↦ (by fun_prop)), show
    (fun j ↦ (gaussianReal 0 v).map (fun y ↦ c j + y)) =
      (fun j ↦ gaussianReal (c j) v) from funext hm]
  exact audit_gaussian_product_density v hv c

noncomputable def auditSamplingWeight {N : ℕ} (q : unitInterval)
    (b : Fin N → Bool) : ℝ := ∏ i, if b i then (q : ℝ) else 1 - (q : ℝ)

noncomputable def auditSamplingShift {D : Type} {N p : ℕ}
    (f : D → (Fin p → ℝ)) (d : Fin N → Option D) (b : Fin N → Bool) : Fin p → ℝ :=
  fun j ↦ ∑ i, if b i then (d i).elim 0 (fun x ↦ f x j) else 0

theorem audit_sampling_weight_pos {N : ℕ} (q : unitInterval)
    (hq : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (b : Fin N → Bool) :
    0 < auditSamplingWeight q b := by
  apply Finset.prod_pos
  intro i _
  split_ifs
  · exact hq
  · linarith

theorem audit_sampling_weight_total {N : ℕ} (q : unitInterval) :
    ∑ b : Fin N → Bool, auditSamplingWeight q b = 1 := by
  unfold auditSamplingWeight
  rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) ↦ if b then (q : ℝ) else 1 - (q : ℝ))]
  simp [Fintype.sum_bool]

theorem audit_sampling_weight_singleton {N : ℕ} (q : unitInterval) (b : Fin N → Bool) :
    (Measure.pi (fun _ : Fin N ↦ bernoulliMeasure true false q)) {b} =
      ENNReal.ofReal (auditSamplingWeight q b) := by
  rw [Measure.pi_singleton]
  unfold auditSamplingWeight
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by
    split_ifs
    · exact q.property.1
    · exact sub_nonneg.mpr q.property.2)]
  apply Finset.prod_congr rfl
  intro i _
  cases h : b i <;> simp [bernoulliMeasure_apply, h,
    ENNReal.ofReal, unitInterval.toNNReal, unitInterval.coe_symm_eq] <;>
    congr 1 <;> apply NNReal.eq <;> simp [Real.toNNReal_of_nonneg q.property.1,
      Real.toNNReal_of_nonneg (sub_nonneg.mpr q.property.2)] <;> rfl

theorem audit_sample_measurable {D : Type} {N p : ℕ}
    (f : D → (Fin p → ℝ)) (d : Fin N → Option D) : Measurable (auditSample f d) := by
  apply measurable_pi_iff.mpr
  intro j
  apply Measurable.add _ ((measurable_pi_apply j).comp measurable_snd)
  exact (measurable_of_finite (fun b : Fin N → Bool ↦ auditSamplingShift f d b j)).comp
    measurable_fst

theorem audit_sample_law_sum {D : Type} {N p : ℕ} (q : unitInterval) (sigma : ℝ)
    (f : D → (Fin p → ℝ)) (d : Fin N → Option D) :
    auditSampleLaw N p q sigma f d =
      ∑ b : Fin N → Bool, ENNReal.ofReal (auditSamplingWeight q b) •
        (Measure.pi (fun _ : Fin p ↦ gaussianReal 0 (sigma ^ 2).toNNReal)).map
          (fun y j ↦ auditSamplingShift f d b j + y j) := by
  unfold auditSampleLaw
  conv_lhs => rw [← Measure.sum_smul_dirac
    (Measure.pi (fun _ : Fin N ↦ bernoulliMeasure true false q))]
  rw [Measure.prod_sum_left, Measure.map_sum (audit_sample_measurable f d).aemeasurable,
    Measure.sum_fintype]
  apply Finset.sum_congr rfl
  intro b _
  rw [Measure.prod_smul_left, Measure.map_smul,
    Measure.dirac_prod, Measure.map_map (audit_sample_measurable f d) (by fun_prop),
    audit_sampling_weight_singleton]
  · rfl
  · exact (audit_sample_measurable f d).aemeasurable

theorem audit_sampling_weight_nonneg {N : ℕ} (q : unitInterval) (b : Fin N → Bool) :
    0 ≤ auditSamplingWeight q b := by
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact q.property.1
  · exact sub_nonneg.mpr q.property.2

theorem audit_sample_law_density {D : Type} {N p : ℕ} (q : unitInterval) (sigma : ℝ)
    (hs : (sigma ^ 2).toNNReal ≠ 0) (f : D → (Fin p → ℝ))
    (d : Fin N → Option D) :
    auditSampleLaw N p q sigma f d =
      (Measure.pi (fun _ : Fin p ↦ (volume : Measure ℝ))).withDensity
        (fun x ↦ ENNReal.ofReal (∑ b : Fin N → Bool,
          auditSamplingWeight q b *
            auditGaussianDensity (sigma ^ 2).toNNReal (auditSamplingShift f d b) x)) := by
  rw [audit_sample_law_sum]
  simp_rw [audit_gaussian_shift_density _ hs]
  rw [← Measure.sum_fintype]
  ext s hs'
  rw [withDensity_apply _ hs']
  have hn (b : Fin N → Bool) (x : Fin p → ℝ) : 0 ≤ auditSamplingWeight q b *
      auditGaussianDensity (sigma ^ 2).toNNReal (auditSamplingShift f d b) x :=
    mul_nonneg (audit_sampling_weight_nonneg q b)
      (audit_gaussian_density_pos _ hs _ _).le
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ hn b _),
    ENNReal.ofReal_mul (audit_sampling_weight_nonneg q _)]
  rw [lintegral_finsetSum' Finset.univ
    (f := fun b x ↦ ENNReal.ofReal (auditSamplingWeight q b) *
      ENNReal.ofReal (auditGaussianDensity (sigma ^ 2).toNNReal (auditSamplingShift f d b) x))
    (fun b _ ↦ (measurable_const.mul
    ((audit_gaussian_density_measurable _ _).ennreal_ofReal)).aemeasurable)]
  simp only [Measure.sum_apply _ hs', tsum_fintype, Measure.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [withDensity_apply _ hs', lintegral_const_mul _
    ((audit_gaussian_density_measurable _ _).ennreal_ofReal)]

noncomputable def auditSampleDensity {D : Type} {N p : ℕ}
    (q : unitInterval) (sigma : ℝ) (f : D → (Fin p → ℝ))
    (d : Fin N → Option D) (x : Fin p → ℝ) : ℝ :=
  ∑ b : Fin N → Bool, auditSamplingWeight q b *
    auditGaussianDensity (sigma ^ 2).toNNReal (auditSamplingShift f d b) x

theorem audit_sample_density_measurable {D : Type} {N p : ℕ}
    (q : unitInterval) (sigma : ℝ) (f : D → (Fin p → ℝ)) (d : Fin N → Option D) :
    Measurable (auditSampleDensity q sigma f d) := by
  exact Finset.measurable_sum _ (fun b _ ↦ measurable_const.mul
    (audit_gaussian_density_measurable _ _))

theorem audit_sample_density_pos {D : Type} {N p : ℕ}
    (q : unitInterval) (sigma : ℝ) (hq : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hs : (sigma ^ 2).toNNReal ≠ 0) (f : D → (Fin p → ℝ))
    (d : Fin N → Option D) (x : Fin p → ℝ) : 0 < auditSampleDensity q sigma f d x := by
  exact Finset.sum_pos (fun b _ ↦ mul_pos (audit_sampling_weight_pos q hq hq1 b)
    (audit_gaussian_density_pos _ hs _ x)) ⟨fun _ ↦ false, Finset.mem_univ _⟩

theorem audit_sample_law_ac {D : Type} {N p : ℕ}
    (q : unitInterval) (sigma : ℝ) (hq : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hs : (sigma ^ 2).toNNReal ≠ 0) (f : D → (Fin p → ℝ))
    (d d' : Fin N → Option D) :
    auditSampleLaw N p q sigma f d ≪ auditSampleLaw N p q sigma f d' := by
  rw [audit_sample_law_density q sigma hs f d, audit_sample_law_density q sigma hs f d']
  exact audit_positive_density_ac _ _ _ (audit_sample_density_measurable q sigma f d)
    (audit_sample_density_measurable q sigma f d')
    (audit_sample_density_pos q sigma hq hq1 hs f d')

theorem audit_remainder_negative_envelope_integral (sigma c : ℝ)
    (hs : 0 < sigma) (hc : 0 < c) (t : ℕ) :
    (∫ z : ℝ, (t.factorial : ℝ) * (c / sigma ^ 2) ^ t *
      Real.exp ((1 - z) / c) ∂gaussianReal 0 (sigma ^ 2).toNNReal) =
      (t.factorial : ℝ) * (c / sigma ^ 2) ^ t *
        Real.exp (1 / c + sigma ^ 2 / (2 * c ^ 2)) := by
  have he (z : ℝ) : (1 - z) / c = (-1 / c) * z + 1 / c := by ring
  simp_rw [he]
  rw [integral_const_mul, audit_integral_exp_affine_gaussian,
    Real.toNNReal_of_nonneg (sq_nonneg sigma)]
  simp only [NNReal.coe_mk]
  congr 2
  field_simp
  <;> ring

theorem audit_remainder_positive_envelope_integral (sigma c : ℝ)
    (hs : 0 < sigma) (hc : 0 < c) (t : ℕ) :
    (∫ z : ℝ, (t.factorial : ℝ) * (c / sigma ^ 2) ^ t *
      Real.exp (((t : ℝ) / sigma ^ 2 + 1 / c) * z - t / (2 * sigma ^ 2))
        ∂gaussianReal 0 (sigma ^ 2).toNNReal) =
      (t.factorial : ℝ) * (c / sigma ^ 2) ^ t *
        Real.exp (((t : ℝ) ^ 2 - t) / (2 * sigma ^ 2) +
          t / c + sigma ^ 2 / (2 * c ^ 2)) := by
  rw [integral_const_mul]
  simp_rw [sub_eq_add_neg]
  rw [audit_integral_exp_affine_gaussian, Real.toNNReal_of_nonneg (sq_nonneg sigma)]
  simp only [NNReal.coe_mk]
  congr 2
  field_simp [ne_of_gt hs, ne_of_gt hc]
  <;> ring

theorem audit_remainder_large_order_envelope_integral (sigma : ℝ)
    (hs : 0 < sigma) (t : ℕ) :
    (∫ z : ℝ, Real.exp ((t : ℝ) * (2 * z - 1) / (2 * sigma ^ 2))
      ∂gaussianReal 0 (sigma ^ 2).toNNReal) =
      Real.exp (((t : ℝ) ^ 2 - t) / (2 * sigma ^ 2)) := by
  have he (z : ℝ) : (t : ℝ) * (2 * z - 1) / (2 * sigma ^ 2) =
      ((t : ℝ) / sigma ^ 2) * z + (-(t : ℝ) / (2 * sigma ^ 2)) := by ring
  simp_rw [he]
  rw [audit_integral_exp_affine_gaussian, Real.toNNReal_of_nonneg (sq_nonneg sigma)]
  simp only [NNReal.coe_mk]
  congr 1
  field_simp [ne_of_gt hs]
  <;> ring

theorem audit_sample_density_moment_formula {D : Type} {N p : ℕ}
    (q : unitInterval) (sigma : ℝ) (hq : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hs : (sigma ^ 2).toNNReal ≠ 0) (f : D → (Fin p → ℝ))
    (d d' : Fin N → Option D) (l : ℕ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp ((l : ℝ) * Real.log
      (((auditSampleLaw N p q sigma f d).rnDeriv
        (auditSampleLaw N p q sigma f d')) x).toReal))
      ∂auditSampleLaw N p q sigma f d) =
    ∫⁻ x, ENNReal.ofReal (auditSampleDensity q sigma f d x ^ (l + 1) /
      auditSampleDensity q sigma f d' x ^ l)
      ∂Measure.pi (fun _ : Fin p ↦ (volume : Measure ℝ)) := by
  haveI : IsProbabilityMeasure (auditSampleLaw N p q sigma f d') := by
    unfold auditSampleLaw
    infer_instance
  haveI : SigmaFinite ((Measure.pi (fun _ : Fin p ↦ (volume : Measure ℝ))).withDensity
      (fun x ↦ ENNReal.ofReal (auditSampleDensity q sigma f d' x))) := by
    change SigmaFinite ((Measure.pi (fun _ : Fin p ↦ (volume : Measure ℝ))).withDensity
      (fun x ↦ ENNReal.ofReal (∑ b, auditSamplingWeight q b *
        auditGaussianDensity (sigma ^ 2).toNNReal (auditSamplingShift f d' b) x)))
    rw [← audit_sample_law_density q sigma hs f d']
    infer_instance
  rw [audit_sample_law_density q sigma hs f d, audit_sample_law_density q sigma hs f d']
  exact audit_density_moment_formula _ _ _ (audit_sample_density_measurable q sigma f d)
    (audit_sample_density_measurable q sigma f d')
    (audit_sample_density_pos q sigma hq hq1 hs f d)
    (audit_sample_density_pos q sigma hq hq1 hs f d') l

theorem audit_gaussian_scalar_density_ratio (v : NNReal) (hv : v ≠ 0) (a x : ℝ) :
    gaussianPDFReal a v x / gaussianPDFReal 0 v x =
      Real.exp ((x * a - a ^ 2 / 2) / (v : ℝ)) := by
  have hp : 0 < Real.sqrt (2 * Real.pi * (v : ℝ)) := by positivity
  unfold gaussianPDFReal
  rw [mul_div_mul_left _ _ (inv_ne_zero (ne_of_gt hp)), ← Real.exp_sub]
  congr 1
  simp only [sub_zero]
  ring

theorem audit_gaussian_density_ratio {p : ℕ} (v : NNReal) (hv : v ≠ 0)
    (a x : Fin p → ℝ) :
    auditGaussianDensity v a x / auditGaussianDensity v 0 x =
      Real.exp (((∑ j, x j * a j) - auditNorm a ^ 2 / 2) / (v : ℝ)) := by
  unfold auditGaussianDensity
  rw [← Finset.prod_div_distrib]
  simp_rw [Pi.zero_apply, audit_gaussian_scalar_density_ratio v hv]
  rw [← Real.exp_sum, audit_norm_sq]
  congr 1
  simp only [sub_div, Finset.sum_sub_distrib, ← Finset.sum_div]

theorem audit_power_factorial_envelope (x c : ℝ) (hx : 0 ≤ x) (hc : 0 < c) (t : ℕ) :
    x ^ t ≤ (t.factorial : ℝ) * c ^ t * Real.exp (x / c) := by
  have h := Real.pow_div_factorial_le_exp (x / c) (div_nonneg hx hc.le) t
  have hf : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
  have h' := (div_le_iff₀ hf).mp h
  rw [div_pow] at h'
  have h'' := (div_le_iff₀ (pow_pos hc t)).mp h'
  nlinarith [h'']

theorem audit_exp_half_div_monotone :
    MonotoneOn (fun y : ℝ ↦ Real.exp (y / 2) / y) (Set.Ici 2) := by
  have hd (y : ℝ) (hy : 2 ≤ y) : HasDerivAt (fun y : ℝ ↦ Real.exp (y / 2) / y)
      ((y - 2) * Real.exp (y / 2) / (2 * y ^ 2)) y := by
    have hy0 : y ≠ 0 := by linarith
    have hh : HasDerivAt (fun z : ℝ ↦ Real.exp (z / 2) / z)
        ((Real.exp (y / 2) * (1 / 2) * y - Real.exp (y / 2) * 1) / y ^ 2) y :=
      ((hasDerivAt_id y).div_const 2).exp.div (hasDerivAt_id y) hy0
    convert hh using 1 <;> ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 2)
  · exact (Real.continuous_exp.comp (continuous_id.div_const 2)).continuousOn.div
      continuous_id.continuousOn (fun y hy ↦ by change 2 ≤ y at hy; linarith)
  · intro y hy
    exact (hd y (interior_subset hy)).hasDerivWithinAt
  · intro y hy
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (interior_subset hy))
      (Real.exp_pos _).le) (mul_nonneg (by norm_num) (sq_nonneg y))

theorem audit_gaussian_ratio_negative_bound (r sigma z : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 < sigma) (hz : z ≤ 0) :
    |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ≤
      min ((1 - z) / sigma ^ 2) 1 := by
  let u := r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)
  have hs2 : 0 < sigma ^ 2 := sq_pos_of_pos hs
  have hu : u ≤ 0 := sub_nonpos.mpr (le_trans
    (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hr0 hs2.le) hz)
    (div_nonneg (sq_nonneg r) (by positivity)))
  have he : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu
  rw [abs_of_nonpos (sub_nonpos.mpr he)]
  apply le_min
  · have h := Real.add_one_le_exp u
    have hu' : -u ≤ (1 - z) / sigma ^ 2 := by
      dsimp [u]
      apply (le_div_iff₀ hs2).mpr
      field_simp [ne_of_gt hs]
      nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (neg_nonneg.mpr hz)]
    linarith
  · linarith [Real.exp_pos u]

theorem audit_exp_sub_one_positive_bound (u : ℝ) (hu : 0 ≤ u) :
    Real.exp u - 1 ≤ min u 1 * Real.exp u := by
  have h := Real.add_one_le_exp (-u)
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos u).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hh
  rw [min_mul_of_nonneg _ _ (Real.exp_pos u).le]
  exact le_min (by nlinarith [hh]) (by linarith [Real.exp_pos u])

theorem audit_gaussian_ratio_positive_bound (r sigma z : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 < sigma) (hz : 1 ≤ z) :
    |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ≤
      min (z / sigma ^ 2) 1 * Real.exp ((2 * z - 1) / (2 * sigma ^ 2)) := by
  let u := r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)
  have hs2 : 0 < sigma ^ 2 := sq_pos_of_pos hs
  have heq : u = (2 * r * z - r ^ 2) / (2 * sigma ^ 2) := by dsimp [u]; ring
  have hu : 0 ≤ u := by
    rw [heq]
    apply div_nonneg _ (by positivity)
    nlinarith [mul_nonneg hr0 (show 0 ≤ 2 * z - r by linarith)]
  have huz : u ≤ z / sigma ^ 2 := by
    rw [heq]
    apply (div_le_iff₀ (show 0 < 2 * sigma ^ 2 by positivity)).mpr
    field_simp [ne_of_gt hs]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (show 0 ≤ z by linarith)]
  have hue : u ≤ (2 * z - 1) / (2 * sigma ^ 2) := by
    rw [heq]
    apply (div_le_div_iff_of_pos_right (show 0 < 2 * sigma ^ 2 by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (show 0 ≤ 2 * z - 1 - r by linarith)]
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hu))]
  calc
    Real.exp u - 1 ≤ min u 1 * Real.exp u := audit_exp_sub_one_positive_bound u hu
    _ ≤ min (z / sigma ^ 2) 1 * Real.exp ((2 * z - 1) / (2 * sigma ^ 2)) :=
      mul_le_mul (min_le_min huz le_rfl) (Real.exp_le_exp.mpr hue)
        (Real.exp_pos _).le (le_min (div_nonneg (by linarith) hs2.le) (by norm_num))

theorem audit_gaussian_ratio_middle_bound (r sigma z : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs : 1 ≤ sigma)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ≤
      1 / sigma ^ 2 := by
  have hs0 : 0 < sigma := by linarith
  have hs2 : 0 < sigma ^ 2 := sq_pos_of_pos hs0
  have hs21 : 1 ≤ sigma ^ 2 := by nlinarith
  let u := r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)
  have hu : u = (2 * r * z - r ^ 2) / (2 * sigma ^ 2) := by dsimp [u]; ring
  have hup : u ≤ 1 / (2 * sigma ^ 2) := by
    rw [hu]
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * sigma ^ 2)).2
    nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hz1), sq_nonneg (r - 1)]
  have hlo : -(1 / (2 * sigma ^ 2)) ≤ u := by
    rw [hu, ← neg_div]
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * sigma ^ 2)).2
    nlinarith [mul_nonneg hr0 hz0]
  apply abs_le.mpr
  constructor
  · have he := Real.add_one_le_exp u
    have hp : 0 ≤ 1 / (2 * sigma ^ 2) := by positivity
    have heq : 1 / sigma ^ 2 = 2 * (1 / (2 * sigma ^ 2)) := by ring
    change -(1 / sigma ^ 2) ≤ Real.exp u - 1
    rw [heq]
    linarith
  · by_cases h : 0 ≤ u
    · have hu1 : u ≤ 1 := hup.trans ((div_le_one (by positivity)).2 (by linarith))
      have he := audit_exp_sub_one_le_two_mul h hu1
      change Real.exp u - 1 ≤ 1 / sigma ^ 2
      have heq : 1 / sigma ^ 2 = 2 * (1 / (2 * sigma ^ 2)) := by ring
      rw [heq]
      linarith
    · have he := Real.exp_le_one_iff.mpr (le_of_not_ge h)
      change Real.exp u - 1 ≤ 1 / sigma ^ 2
      exact (sub_nonpos.mpr he).trans (by positivity)

theorem audit_gaussian_ratio_small_order_envelope (r sigma c z : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs : 1 ≤ sigma) (hc : 0 < c) (t : ℕ) :
    |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ^ t ≤
      (t.factorial : ℝ) * (c / sigma ^ 2) ^ t * Real.exp ((1 - z) / c) +
      (1 / sigma ^ 2) ^ t +
      (t.factorial : ℝ) * (c / sigma ^ 2) ^ t *
        Real.exp (((t : ℝ) / sigma ^ 2 + 1 / c) * z - t / (2 * sigma ^ 2)) := by
  have hs0 : 0 < sigma := by linarith
  have hs2 : 0 < sigma ^ 2 := sq_pos_of_pos hs0
  have hn : 0 ≤ (t.factorial : ℝ) * (c / sigma ^ 2) ^ t *
      Real.exp ((1 - z) / c) := by positivity
  have hm : 0 ≤ (1 / sigma ^ 2) ^ t := by positivity
  have hp : 0 ≤ (t.factorial : ℝ) * (c / sigma ^ 2) ^ t *
      Real.exp (((t : ℝ) / sigma ^ 2 + 1 / c) * z - t / (2 * sigma ^ 2)) := by positivity
  by_cases hz : z ≤ 0
  · have hb := (audit_gaussian_ratio_negative_bound r sigma z hr0 hr1 hs0 hz).trans
      (min_le_left _ _)
    have hbpow := pow_le_pow_left₀ (abs_nonneg _) hb t
    have hf := audit_power_factorial_envelope (1 - z) c (by linarith) hc t
    have hd := div_le_div_of_nonneg_right hf (pow_nonneg hs2.le t)
    rw [div_pow] at hbpow
    have he : (t.factorial : ℝ) * c ^ t * Real.exp ((1 - z) / c) / (sigma ^ 2) ^ t =
        (t.factorial : ℝ) * (c / sigma ^ 2) ^ t * Real.exp ((1 - z) / c) := by
      rw [div_pow]; ring
    rw [he] at hd
    linarith
  · by_cases hz1 : z ≤ 1
    · have hb := pow_le_pow_left₀ (abs_nonneg _)
        (audit_gaussian_ratio_middle_bound r sigma z hr0 hr1 hs (by linarith) hz1) t
      linarith
    · have hz0 : 0 ≤ z := by linarith
      have hb := (audit_gaussian_ratio_positive_bound r sigma z hr0 hr1 hs0
        (by linarith)).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le)
      have hbpow := pow_le_pow_left₀ (abs_nonneg _) hb t
      have hf := audit_power_factorial_envelope z c hz0 hc t
      have hd := div_le_div_of_nonneg_right hf (pow_nonneg hs2.le t)
      have he : (t.factorial : ℝ) * c ^ t * Real.exp (z / c) / (sigma ^ 2) ^ t =
          (t.factorial : ℝ) * (c / sigma ^ 2) ^ t * Real.exp (z / c) := by
        rw [div_pow]; ring
      rw [he] at hd
      rw [mul_pow, div_pow, ← Real.exp_nat_mul] at hbpow
      have hh := mul_le_mul_of_nonneg_right hd
        (Real.exp_pos ((t : ℝ) * ((2 * z - 1) / (2 * sigma ^ 2)))).le
      have he' : ((t.factorial : ℝ) * (c / sigma ^ 2) ^ t * Real.exp (z / c)) *
          Real.exp ((t : ℝ) * ((2 * z - 1) / (2 * sigma ^ 2))) =
          (t.factorial : ℝ) * (c / sigma ^ 2) ^ t *
            Real.exp (((t : ℝ) / sigma ^ 2 + 1 / c) * z - t / (2 * sigma ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [he'] at hh
      linarith

theorem audit_gaussian_ratio_large_order_envelope (r sigma z : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs : 1 ≤ sigma) (t : ℕ) :
    |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ^ t ≤
      1 + (1 / sigma ^ 2) ^ t + Real.exp ((t : ℝ) * (2 * z - 1) / (2 * sigma ^ 2)) := by
  have hs0 : 0 < sigma := by linarith
  have hm : 0 ≤ (1 / sigma ^ 2) ^ t := by positivity
  have hp := (Real.exp_pos ((t : ℝ) * (2 * z - 1) / (2 * sigma ^ 2))).le
  by_cases hz : z ≤ 0
  · have hb := pow_le_pow_left₀ (abs_nonneg _)
      ((audit_gaussian_ratio_negative_bound r sigma z hr0 hr1 hs0 hz).trans (min_le_right _ _)) t
    rw [one_pow] at hb
    linarith
  · by_cases hz1 : z ≤ 1
    · have hb := pow_le_pow_left₀ (abs_nonneg _)
        (audit_gaussian_ratio_middle_bound r sigma z hr0 hr1 hs (by linarith) hz1) t
      linarith
    · have hb := (audit_gaussian_ratio_positive_bound r sigma z hr0 hr1 hs0
        (by linarith)).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le)
      rw [one_mul] at hb
      have hh := pow_le_pow_left₀ (abs_nonneg _) hb t
      rw [← Real.exp_nat_mul] at hh
      have he : (t : ℝ) * ((2 * z - 1) / (2 * sigma ^ 2)) =
          (t : ℝ) * (2 * z - 1) / (2 * sigma ^ 2) := by ring
      rw [he] at hh
      linarith

theorem audit_gaussian_ratio_centered_integrable (r sigma : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs : 1 ≤ sigma) (t : ℕ) :
    Integrable (fun z : ℝ ↦
      |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ^ t)
      (gaussianReal 0 (sigma ^ 2).toNNReal) := by
  have he : Integrable (fun z : ℝ ↦
      Real.exp ((t : ℝ) * (2 * z - 1) / (2 * sigma ^ 2)))
      (gaussianReal 0 (sigma ^ 2).toNNReal) := by
    have hh (z : ℝ) : (t : ℝ) * (2 * z - 1) / (2 * sigma ^ 2) =
        ((t : ℝ) / sigma ^ 2) * z + (-(t : ℝ) / (2 * sigma ^ 2)) := by ring
    simp_rw [hh]
    exact audit_integrable_exp_affine_gaussian _ _ _
  have hi := ((integrable_const (1 : ℝ)).add
    (integrable_const ((1 / sigma ^ 2) ^ t))).add he
  apply hi.mono' (by fun_prop)
  apply Filter.Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) t)]
  exact audit_gaussian_ratio_large_order_envelope r sigma z hr0 hr1 hs t

theorem audit_gaussian_ratio_large_order_integral_bound (r sigma : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs : 1 ≤ sigma) (t : ℕ) :
    (∫ z : ℝ, |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ^ t
      ∂gaussianReal 0 (sigma ^ 2).toNNReal) ≤
      1 + (1 / sigma ^ 2) ^ t + Real.exp (((t : ℝ) ^ 2 - t) / (2 * sigma ^ 2)) := by
  have hs0 : 0 < sigma := by linarith
  have he : Integrable (fun z : ℝ ↦
      Real.exp ((t : ℝ) * (2 * z - 1) / (2 * sigma ^ 2)))
      (gaussianReal 0 (sigma ^ 2).toNNReal) := by
    have hh (z : ℝ) : (t : ℝ) * (2 * z - 1) / (2 * sigma ^ 2) =
        ((t : ℝ) / sigma ^ 2) * z + (-(t : ℝ) / (2 * sigma ^ 2)) := by ring
    simp_rw [hh]
    exact audit_integrable_exp_affine_gaussian _ _ _
  have hb := integral_mono
    (audit_gaussian_ratio_centered_integrable r sigma hr0 hr1 hs t)
    (((integrable_const (1 : ℝ)).add (integrable_const ((1 / sigma ^ 2) ^ t))).add he)
    (fun z ↦ audit_gaussian_ratio_large_order_envelope r sigma z hr0 hr1 hs t)
  change _ ≤ ∫ z : ℝ, 1 + (1 / sigma ^ 2) ^ t +
    Real.exp ((t : ℝ) * (2 * z - 1) / (2 * sigma ^ 2))
    ∂gaussianReal 0 (sigma ^ 2).toNNReal at hb
  rw [integral_add (f := fun _ : ℝ ↦ 1 + (1 / sigma ^ 2) ^ t)
      (g := fun z : ℝ ↦ Real.exp ((t : ℝ) * (2 * z - 1) / (2 * sigma ^ 2)))
      (integrable_const _) he,
    integral_const, audit_remainder_large_order_envelope_integral sigma hs0 t] at hb
  simpa using hb

theorem audit_gaussian_ratio_small_order_integral_bound (r sigma c : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs : 1 ≤ sigma) (hc : 0 < c) (t : ℕ) :
    (∫ z : ℝ, |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ^ t
      ∂gaussianReal 0 (sigma ^ 2).toNNReal) ≤
      (t.factorial : ℝ) * (c / sigma ^ 2) ^ t *
        Real.exp (1 / c + sigma ^ 2 / (2 * c ^ 2)) + (1 / sigma ^ 2) ^ t +
      (t.factorial : ℝ) * (c / sigma ^ 2) ^ t *
        Real.exp (((t : ℝ) ^ 2 - t) / (2 * sigma ^ 2) + t / c + sigma ^ 2 / (2 * c ^ 2)) := by
  have hs0 : 0 < sigma := by linarith
  have hn : Integrable (fun z : ℝ ↦ (t.factorial : ℝ) * (c / sigma ^ 2) ^ t *
      Real.exp ((1 - z) / c)) (gaussianReal 0 (sigma ^ 2).toNNReal) := by
    have hh (z : ℝ) : (1 - z) / c = (-1 / c) * z + 1 / c := by ring
    simp_rw [hh]
    exact (audit_integrable_exp_affine_gaussian _ _ _).const_mul _
  have hp : Integrable (fun z : ℝ ↦ (t.factorial : ℝ) * (c / sigma ^ 2) ^ t *
      Real.exp (((t : ℝ) / sigma ^ 2 + 1 / c) * z - t / (2 * sigma ^ 2)))
      (gaussianReal 0 (sigma ^ 2).toNNReal) := by
    simp_rw [sub_eq_add_neg]
    exact (audit_integrable_exp_affine_gaussian _ _ _).const_mul _
  have hm : Integrable (fun _ : ℝ ↦ (1 / sigma ^ 2) ^ t)
      (gaussianReal 0 (sigma ^ 2).toNNReal) := integrable_const _
  have hb := integral_mono
    (audit_gaussian_ratio_centered_integrable r sigma hr0 hr1 hs t)
    ((hn.add hm).add hp)
    (fun z ↦ audit_gaussian_ratio_small_order_envelope r sigma c z hr0 hr1 hs hc t)
  change _ ≤ ∫ z : ℝ,
    (t.factorial : ℝ) * (c / sigma ^ 2) ^ t * Real.exp ((1 - z) / c) +
    (1 / sigma ^ 2) ^ t + (t.factorial : ℝ) * (c / sigma ^ 2) ^ t *
      Real.exp (((t : ℝ) / sigma ^ 2 + 1 / c) * z - t / (2 * sigma ^ 2))
    ∂gaussianReal 0 (sigma ^ 2).toNNReal at hb
  rw [integral_add (f := fun z : ℝ ↦
      (t.factorial : ℝ) * (c / sigma ^ 2) ^ t * Real.exp ((1 - z) / c) + (1 / sigma ^ 2) ^ t)
      (g := fun z : ℝ ↦ (t.factorial : ℝ) * (c / sigma ^ 2) ^ t *
        Real.exp (((t : ℝ) / sigma ^ 2 + 1 / c) * z - t / (2 * sigma ^ 2))) (hn.add hm) hp,
    integral_add (f := fun z : ℝ ↦ (t.factorial : ℝ) * (c / sigma ^ 2) ^ t * Real.exp ((1 - z) / c))
      (g := fun _ : ℝ ↦ (1 / sigma ^ 2) ^ t) hn hm,
    integral_const, audit_remainder_negative_envelope_integral sigma c hs0 hc t,
    audit_remainder_positive_envelope_integral sigma c hs0 hc t] at hb
  simpa using hb

theorem audit_choose_factorial_le_pow (n t : ℕ) :
    (n.choose t : ℝ) * (t.factorial : ℝ) ≤ (n : ℝ) ^ t := by
  have h := Nat.descFactorial_le_pow n t
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  exact_mod_cast (by simpa only [mul_comm] using h)

theorem audit_choose_le_exp_pow (n t : ℕ) (ht : 1 ≤ t) :
    (n.choose t : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (t : ℝ)) ^ t := by
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hf : 0 < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have h1 := audit_power_factorial_envelope (t : ℝ) 1 ht0.le (by norm_num) t
  simp only [one_pow, mul_one, div_one] at h1
  have h2 := audit_choose_factorial_le_pow n t
  have he : Real.exp (t : ℝ) = (Real.exp 1) ^ t := by
    rw [← Real.exp_nat_mul]; simp
  rw [he] at h1
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos ht0 t)).2
  have hh := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (n.choose t) : (0 : ℝ) ≤ _)
  have hh' := mul_le_mul_of_nonneg_right h2 (pow_nonneg (Real.exp_pos 1).le t)
  rw [mul_pow]
  nlinarith [hh, hh']

theorem audit_log_sixteen_bounds : 1 < Real.log 16 ∧ Real.log 16 < 278 / 100 := by
  have he : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    have h : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
    rw [h, Real.log_pow]
    norm_num
  rw [he]
  constructor <;> linarith [Real.log_two_lt_d9, Real.log_two_gt_d9]

theorem audit_mul_log_inv_bound (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1 / 16) :
    x * Real.log (1 / x) ≤ (1 / 16 : ℝ) * Real.log 16 := by
  have hd (y : ℝ) (hy : 0 < y) : HasDerivAt (fun y : ℝ ↦ y * (-Real.log y))
      (-Real.log y - 1) y := by
    have h : HasDerivAt (fun z : ℝ ↦ z * (-Real.log z))
        (1 * (-Real.log y) + y * (-y⁻¹)) y :=
      (hasDerivAt_id y).mul ((Real.hasDerivAt_log (ne_of_gt hy)).neg)
    convert h using 1
    simp [sub_eq_add_neg, mul_neg, mul_inv_cancel₀ (ne_of_gt hy)]
  have hm : MonotoneOn (fun y : ℝ ↦ y * (-Real.log y)) (Set.Icc x (1 / 16)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x (1 / 16))
    · apply continuousOn_id.mul
      apply ContinuousOn.neg
      exact Real.continuousOn_log.mono (fun y hy ↦ ne_of_gt (hx.trans_le hy.1))
    · intro y hy
      exact (hd y (hx.trans_le (interior_subset hy).1)).hasDerivWithinAt
    · intro y hy
      have hy' := interior_subset hy
      have hlog := Real.log_le_log (hx.trans_le hy'.1) hy'.2
      have he : Real.log (1 / 16 : ℝ) = -Real.log 16 := by simp
      rw [he] at hlog
      linarith [audit_log_sixteen_bounds.1]
  have hh := hm ⟨le_rfl, hx1⟩ ⟨hx1, le_rfl⟩ hx1
  simpa only [one_div, Real.log_inv, inv_inv, neg_neg] using hh

theorem audit_order_base_bound (q sigma : ℝ) (l : ℕ)
    (hq : 0 < q) (hs : 1 ≤ sigma) (hqs : q < 1 / (16 * sigma)) (hl : 1 ≤ l) :
    (((l : ℝ) + 1) * q) / ((1 - q) * sigma) ≤ (32 / 15 : ℝ) * (q * l / sigma) := by
  have hs0 : 0 < sigma := by linarith
  have hq1 := (audit_sampling_probability_bound q sigma hq hs hqs).2
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  apply (div_le_iff₀ (mul_pos (by linarith) hs0)).2
  have he : (32 / 15 : ℝ) * (q * l / sigma) * ((1 - q) * sigma) =
      (32 / 15 : ℝ) * q * l * (1 - q) := by field_simp
      <;> ring
  rw [he]
  nlinarith [mul_nonneg (mul_nonneg hq.le (by linarith : (0 : ℝ) ≤ l))
    (show 0 ≤ (1 - q) - 15 / 16 by linarith)]

theorem audit_order_base_lt (q sigma : ℝ) (l : ℕ)
    (hq : 0 < q) (hs : 1 ≤ sigma) (hqs : q < 1 / (16 * sigma)) (hl : 1 ≤ l)
    (hlmax : (l : ℝ) ≤ sigma ^ 2 * Real.log (1 / (q * sigma))) :
    (((l : ℝ) + 1) * q) / ((1 - q) * sigma) < 38 / 100 := by
  have hs0 : 0 < sigma := by linarith
  have hx : 0 < q * sigma := mul_pos hq hs0
  have hx1 : q * sigma ≤ 1 / 16 := by
    have h := (lt_div_iff₀ (show 0 < 16 * sigma by positivity)).1 hqs
    nlinarith
  have hh := audit_mul_log_inv_bound (q * sigma) hx hx1
  have hm := mul_le_mul_of_nonneg_right hlmax (div_nonneg hq.le hs0.le)
  have he : (sigma ^ 2 * Real.log (1 / (q * sigma))) * (q / sigma) =
      q * sigma * Real.log (1 / (q * sigma)) := by field_simp
      <;> ring
  rw [he] at hm
  have hbound : q * (l : ℝ) / sigma ≤ (1 / 16 : ℝ) * Real.log 16 := by
    calc
      _ = (l : ℝ) * (q / sigma) := by ring
      _ ≤ _ := hm.trans hh
  have hb := audit_order_base_bound q sigma l hq hs hqs hl
  nlinarith [audit_log_sixteen_bounds.2]

theorem audit_geometric_sum_half_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k = 2 * (1 - (1 / 2 : ℝ) ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]

theorem audit_geometric_sum_three_quarters_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (3 / 4 : ℝ) ^ k ≤ 4 := by
  have h : ∑ k ∈ Finset.range n, (3 / 4 : ℝ) ^ k = 4 * (1 - (3 / 4 : ℝ) ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) n]

theorem audit_large_order_exponential_comparison (sigma : ℝ) (l t : ℕ)
    (hs : 0 < sigma) (ht : 2 * sigma ^ 2 ≤ (t : ℝ)) (htl : t ≤ l + 1) :
    (((l : ℝ) + 1) / t) * Real.exp (((t : ℝ) - 1) / (2 * sigma ^ 2)) ≤
      Real.exp ((l : ℝ) / (2 * sigma ^ 2)) := by
  have hs2 : 0 < sigma ^ 2 := sq_pos_of_pos hs
  have ht0 : 0 < (t : ℝ) := lt_of_lt_of_le (by positivity) ht
  have hl0 : 0 < (l : ℝ) + 1 := by positivity
  have hcast : (t : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast htl
  have h1 : 2 ≤ (t : ℝ) / sigma ^ 2 := (le_div_iff₀ hs2).2 ht
  have h2 : (t : ℝ) / sigma ^ 2 ≤ ((l : ℝ) + 1) / sigma ^ 2 :=
    (div_le_div_iff_of_pos_right hs2).2 hcast
  have hm := audit_exp_half_div_monotone h1 (h1.trans h2) h2
  have hp : 0 < ((l : ℝ) + 1) / sigma ^ 2 := div_pos hl0 hs2
  have ht' : 0 < (t : ℝ) / sigma ^ 2 := div_pos ht0 hs2
  have hh := (div_le_div_iff₀ ht' hp).1 hm
  have heq : Real.exp ((t : ℝ) / sigma ^ 2 / 2) * ((l : ℝ) + 1) ≤
      Real.exp (((l : ℝ) + 1) / sigma ^ 2 / 2) * t := by
    have h := mul_le_mul_of_nonneg_right hh hs2.le
    convert h using 1 <;> field_simp <;> ring
  have hd := (div_le_iff₀ ht0).2 heq
  have hm' := mul_le_mul_of_nonneg_right hd (Real.exp_pos (-1 / (2 * sigma ^ 2))).le
  have hleft : Real.exp ((t : ℝ) / sigma ^ 2 / 2) * ((l : ℝ) + 1) / t *
      Real.exp (-1 / (2 * sigma ^ 2)) =
      (((l : ℝ) + 1) / t) * Real.exp (((t : ℝ) - 1) / (2 * sigma ^ 2)) := by
    rw [mul_div_assoc, mul_comm (Real.exp _) _, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hright : Real.exp (((l : ℝ) + 1) / sigma ^ 2 / 2) *
      Real.exp (-1 / (2 * sigma ^ 2)) = Real.exp ((l : ℝ) / (2 * sigma ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rwa [hleft, hright] at hm'

theorem audit_order_exponential_endpoint (q sigma : ℝ) (l : ℕ)
    (hq : 0 < q) (hs : 0 < sigma)
    (hlmax : (l : ℝ) ≤ sigma ^ 2 * Real.log (1 / (q * sigma))) :
    Real.exp ((l : ℝ) / (2 * sigma ^ 2)) ≤ 1 / Real.sqrt (q * sigma) := by
  have hs2 : 0 < sigma ^ 2 := sq_pos_of_pos hs
  have hx : 0 < q * sigma := mul_pos hq hs
  have hl : (l : ℝ) / sigma ^ 2 ≤ Real.log (1 / (q * sigma)) :=
    (div_le_iff₀ hs2).2 (by simpa only [mul_comm] using hlmax)
  have hh := Real.exp_le_exp.mpr hl
  rw [Real.exp_log (one_div_pos.mpr hx)] at hh
  have he : Real.exp ((l : ℝ) / sigma ^ 2) =
      (Real.exp ((l : ℝ) / (2 * sigma ^ 2))) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he] at hh
  have h := Real.sqrt_le_sqrt hh
  simp only [Real.sqrt_sq_eq_abs, abs_of_pos (Real.exp_pos _)] at h
  simpa only [one_div, Real.sqrt_inv] using h

theorem audit_mixture_forward_binomial (q R : ℝ) (l : ℕ) :
    (1 - q + q * R) ^ (l + 1) =
      ∑ t ∈ Finset.range (l + 2), ((l + 1).choose t : ℝ) * q ^ t * (R - 1) ^ t := by
  have he : 1 - q + q * R = q * (R - 1) + 1 := by ring
  rw [he, add_pow]
  apply Finset.sum_congr (by simp [Nat.add_assoc])
  intro t ht
  rw [one_pow, mul_one, mul_pow]
  ring

theorem audit_mixture_reverse_binomial (M : ℝ) (hM : 0 < M) (l : ℕ) :
    M * (1 / M) ^ (l + 1) =
      ∑ t ∈ Finset.range (l + 2), ((l + 1).choose t : ℝ) * M * ((1 - M) / M) ^ t := by
  have he : 1 / M = (1 - M) / M + 1 := by field_simp; ring
  rw [he, add_pow, Finset.mul_sum]
  apply Finset.sum_congr (by simp [Nat.add_assoc])
  intro t ht
  rw [one_pow, mul_one]
  ring

theorem audit_remainder_coefficient_bound (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1)
    (t : ℕ) (ht : 1 ≤ t) :
    q ^ t / (1 - q) ^ (t - 1) ≤ (q / (1 - q)) ^ t := by
  have hd : 0 < 1 - q := by linarith
  have he : t = (t - 1) + 1 := by omega
  have hh : q ^ t / (1 - q) ^ (t - 1) =
      (1 - q) * (q / (1 - q)) ^ t := by
    rw [div_pow, he, pow_succ (1 - q)]
    field_simp
    simp
  rw [hh]
  exact mul_le_of_le_one_left (pow_nonneg (div_nonneg hq hd.le) t) (by linarith)

theorem audit_weighted_small_order_bound (q r sigma c : ℝ) (n t : ℕ)
    (hq : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hs : 1 ≤ sigma) (hc : 0 < c) (ht : 1 ≤ t) :
    (n.choose t : ℝ) * (q ^ t / (1 - q) ^ (t - 1)) *
      (∫ z : ℝ, |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ^ t
        ∂gaussianReal 0 (sigma ^ 2).toNNReal) ≤
      ((n : ℝ) * (q / (1 - q)) * (c / sigma ^ 2)) ^ t *
        Real.exp (1 / c + sigma ^ 2 / (2 * c ^ 2)) +
      ((n : ℝ) * (q / (1 - q)) * (1 / sigma ^ 2)) ^ t +
      ((n : ℝ) * (q / (1 - q)) * (c / sigma ^ 2)) ^ t *
        Real.exp (((t : ℝ) ^ 2 - t) / (2 * sigma ^ 2) + t / c + sigma ^ 2 / (2 * c ^ 2)) := by
  have hs0 : 0 < sigma := by linarith
  have hd : 0 < 1 - q := by linarith
  have hx : 0 ≤ q / (1 - q) := div_nonneg hq hd.le
  have hi : 0 ≤ ∫ z : ℝ,
      |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ^ t
        ∂gaussianReal 0 (sigma ^ 2).toNNReal := integral_nonneg (fun _ ↦ by positivity)
  have hchoose : (n.choose t : ℝ) ≤ (n : ℝ) ^ t := by
    exact_mod_cast Nat.choose_le_pow n t
  have hf := audit_choose_factorial_le_pow n t
  calc
    _ ≤ (n.choose t : ℝ) * (q / (1 - q)) ^ t *
        (∫ z : ℝ, |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ^ t
          ∂gaussianReal 0 (sigma ^ 2).toNNReal) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (audit_remainder_coefficient_bound q hq hq1 t ht) (by positivity)) hi
    _ ≤ (n.choose t : ℝ) * (q / (1 - q)) ^ t *
        ((t.factorial : ℝ) * (c / sigma ^ 2) ^ t *
          Real.exp (1 / c + sigma ^ 2 / (2 * c ^ 2)) + (1 / sigma ^ 2) ^ t +
          (t.factorial : ℝ) * (c / sigma ^ 2) ^ t *
          Real.exp (((t : ℝ) ^ 2 - t) / (2 * sigma ^ 2) + t / c + sigma ^ 2 / (2 * c ^ 2))) :=
      mul_le_mul_of_nonneg_left
        (audit_gaussian_ratio_small_order_integral_bound r sigma c hr0 hr1 hs hc t)
        (by positivity)
    _ ≤ _ := by
      simp only [mul_add, mul_pow]
      have h₁ := mul_le_mul_of_nonneg_right hf
        (show 0 ≤ (q / (1 - q)) ^ t * (c / sigma ^ 2) ^ t *
          Real.exp (1 / c + sigma ^ 2 / (2 * c ^ 2)) by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hchoose
        (show 0 ≤ (q / (1 - q)) ^ t * (1 / sigma ^ 2) ^ t by positivity)
      have h₃ := mul_le_mul_of_nonneg_right hf
        (show 0 ≤ (q / (1 - q)) ^ t * (c / sigma ^ 2) ^ t *
          Real.exp (((t : ℝ) ^ 2 - t) / (2 * sigma ^ 2) + t / c + sigma ^ 2 / (2 * c ^ 2))
          by positivity)
      nlinarith only [h₁, h₂, h₃]

theorem audit_small_order_fixed_exponents (sigma : ℝ) (t : ℕ)
    (hs : 1 ≤ sigma) (ht : t ≤ 1599) :
    1 / (2 * sigma) + sigma ^ 2 / (2 * (2 * sigma) ^ 2) ≤ 1 ∧
    ((t : ℝ) ^ 2 - t) / (2 * sigma ^ 2) + t / (2 * sigma) +
      sigma ^ 2 / (2 * (2 * sigma) ^ 2) ≤ 2560801 := by
  have hs0 : 0 < sigma := by linarith
  have hs2 : 1 ≤ sigma ^ 2 := by nlinarith
  have he : sigma ^ 2 / (2 * (2 * sigma) ^ 2) = 1 / 8 := by field_simp <;> ring
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have ht1 : (t : ℝ) ≤ 1599 := by exact_mod_cast ht
  have h₁ : 1 / (2 * sigma) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * sigma)).2
    linarith
  have h₂ : (t : ℝ) / (2 * sigma) ≤ 800 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * sigma)).2
    nlinarith
  have h₃ : ((t : ℝ) ^ 2 - t) / (2 * sigma ^ 2) ≤ 2560000 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * sigma ^ 2)).2
    nlinarith [sq_nonneg ((t : ℝ) - 1599)]
  rw [he]
  constructor <;> linarith

theorem audit_small_order_finite_term_bound (q r sigma : ℝ) (l t : ℕ)
    (hq : 0 < q) (hs : 1 ≤ sigma) (hqs : q < 1 / (16 * sigma))
    (hl : 1 ≤ l) (hlmax : (l : ℝ) ≤ sigma ^ 2 * Real.log (1 / (q * sigma)))
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ht : 3 ≤ t) (htmax : t ≤ 1599) :
    ((l + 1).choose t : ℝ) * (q ^ t / (1 - q) ^ (t - 1)) *
      (∫ z : ℝ, |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ^ t
        ∂gaussianReal 0 (sigma ^ 2).toNNReal) ≤
      (8 * Real.exp 1 + 1 + 8 * Real.exp 2560801) * (32 / 15 : ℝ) ^ 3 *
        (q ^ 3 * (l : ℝ) ^ 3 / sigma ^ 3) := by
  have hs0 : 0 < sigma := by linarith
  have hq1 : q < 1 := by
    linarith [(audit_sampling_probability_bound q sigma hq hs hqs).2]
  let u := (((l : ℝ) + 1) * q) / ((1 - q) * sigma)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u < 38 / 100 := audit_order_base_lt q sigma l hq hs hqs hl hlmax
  have hup := audit_order_base_bound q sigma l hq hs hqs hl
  change u ≤ _ at hup
  have hpow : (2 * u) ^ t ≤ (2 * u) ^ 3 :=
    pow_le_pow_of_le_one (by positivity) (by linarith) ht
  have hpow' : u ^ t ≤ u ^ 3 :=
    pow_le_pow_of_le_one hu0 (by linarith) ht
  have hb := audit_weighted_small_order_bound q r sigma (2 * sigma) (l + 1) t
    hq.le hq1 hr0 hr1 hs (by positivity) (by omega)
  have he₁ : ((l + 1 : ℕ) : ℝ) * (q / (1 - q)) * (2 * sigma / sigma ^ 2) = 2 * u := by
    dsimp [u]; push_cast; field_simp <;> ring
  have he₂ : ((l + 1 : ℕ) : ℝ) * (q / (1 - q)) * (1 / sigma ^ 2) = u / sigma := by
    dsimp [u]; push_cast; field_simp <;> ring
  rw [he₁, he₂] at hb
  have hmid : (u / sigma) ^ t ≤ u ^ 3 := by
    apply le_trans (pow_le_pow_left₀ (by positivity) _ t) hpow'
    exact (div_le_iff₀ hs0).2 (by nlinarith)
  obtain ⟨he₃, he₄⟩ := audit_small_order_fixed_exponents sigma t hs htmax
  have hb₁ := mul_le_mul hpow (Real.exp_le_exp.mpr he₃) (Real.exp_pos _).le (by positivity)
  have hb₂ := mul_le_mul hpow (Real.exp_le_exp.mpr he₄) (Real.exp_pos _).le (by positivity)
  have hu3 := pow_le_pow_left₀ hu0 hup 3
  have h₁ : (2 * u) ^ 3 = 8 * u ^ 3 := by ring
  have h₂ : ((32 / 15 : ℝ) * (q * l / sigma)) ^ 3 =
      (32 / 15 : ℝ) ^ 3 * (q ^ 3 * (l : ℝ) ^ 3 / sigma ^ 3) := by ring
  rw [h₂] at hu3
  have hK : 0 ≤ 8 * Real.exp 1 + 1 + 8 * Real.exp 2560801 := by positivity
  have hlast := mul_le_mul_of_nonneg_left hu3 hK
  rw [h₁] at hb₁ hb₂
  nlinarith only [hb, hb₁, hb₂, hmid, hlast]

theorem audit_power_extract_three (b a u rho : ℝ) (t : ℕ)
    (hb : 0 ≤ b) (hbu : b ≤ a * u) (hbr : b ≤ rho) (ht : 3 ≤ t) :
    b ^ t ≤ a ^ 3 * u ^ 3 * rho ^ (t - 3) := by
  calc
    b ^ t = b ^ 3 * b ^ (t - 3) := by rw [← pow_add]; congr 1; omega
    _ ≤ (a * u) ^ 3 * rho ^ (t - 3) :=
      mul_le_mul (pow_le_pow_left₀ hb hbu 3)
        (pow_le_pow_left₀ hb hbr _) (pow_nonneg hb _) (pow_nonneg (hb.trans hbu) _)
    _ = _ := by ring

theorem audit_small_order_finite_sum_bound (q r sigma : ℝ) (l : ℕ)
    (hq : 0 < q) (hs : 1 ≤ sigma) (hqs : q < 1 / (16 * sigma))
    (hl : 1 ≤ l) (hlmax : (l : ℝ) ≤ sigma ^ 2 * Real.log (1 / (q * sigma)))
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∑ t ∈ (Finset.Icc 3 (l + 1)).filter (fun t ↦ t ≤ 1599),
      ((l + 1).choose t : ℝ) * (q ^ t / (1 - q) ^ (t - 1)) *
        (∫ z : ℝ, |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ^ t
          ∂gaussianReal 0 (sigma ^ 2).toNNReal)) ≤
      1597 * (8 * Real.exp 1 + 1 + 8 * Real.exp 2560801) * (32 / 15 : ℝ) ^ 3 *
        (q ^ 3 * (l : ℝ) ^ 3 / sigma ^ 3) := by
  let C := (8 * Real.exp 1 + 1 + 8 * Real.exp 2560801) * (32 / 15 : ℝ) ^ 3 *
    (q ^ 3 * (l : ℝ) ^ 3 / sigma ^ 3)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcard : ((Finset.Icc 3 (l + 1)).filter (fun t ↦ t ≤ 1599)).card ≤ 1597 := by
    calc
      _ ≤ (Finset.Icc 3 1599).card := Finset.card_le_card (by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
        exact ⟨ht.1.1, ht.2⟩)
      _ = _ := by norm_num
  have hb := Finset.sum_le_card_nsmul
    ((Finset.Icc 3 (l + 1)).filter (fun t ↦ t ≤ 1599))
    (fun t ↦ ((l + 1).choose t : ℝ) * (q ^ t / (1 - q) ^ (t - 1)) *
      (∫ z : ℝ, |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ^ t
        ∂gaussianReal 0 (sigma ^ 2).toNNReal)) C (fun t ht ↦ by
      obtain ⟨ht, htmax⟩ := Finset.mem_filter.mp ht
      exact audit_small_order_finite_term_bound q r sigma l t hq hs hqs hl hlmax
        hr0 hr1 (Finset.mem_Icc.mp ht).1 htmax)
  have hcard' : (((Finset.Icc 3 (l + 1)).filter (fun t ↦ t ≤ 1599)).card : ℝ) ≤ 1597 := by
    exact_mod_cast hcard
  have hh := mul_le_mul_of_nonneg_right hcard' hC
  simp only [nsmul_eq_mul] at hb
  calc
    _ ≤ _ := hb.trans hh
    _ = _ := by dsimp [C]; ring

theorem audit_exp_one_cube_lt : Real.exp 1 ^ 3 < (21 : ℝ) := by
  have h := Real.exp_one_lt_d9
  have he := Real.exp_pos 1
  nlinarith [sq_nonneg (Real.exp 1 - 2.718281829),
    mul_nonneg (sq_nonneg (Real.exp 1)) (show 0 ≤ 2.718281829 - Real.exp 1 by linarith)]

theorem audit_small_order_scaled_exponents (sigma : ℝ) (t : ℕ)
    (hs : 1 ≤ sigma) (ht : 1600 ≤ t) (hts : (t : ℝ) ≤ 2 * sigma ^ 2) :
    let c := 2 * sigma / Real.sqrt t
    0 < c ∧ 40 ≤ Real.sqrt t ∧ 1 ≤ c ∧
      1 / c + sigma ^ 2 / (2 * c ^ 2) ≤ 3 * (t : ℝ) ∧
      ((t : ℝ) ^ 2 - t) / (2 * sigma ^ 2) + t / c +
        sigma ^ 2 / (2 * c ^ 2) ≤ 3 * (t : ℝ) := by
  have hs0 : 0 < sigma := by linarith
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have ht1 : (1600 : ℝ) ≤ t := by exact_mod_cast ht
  have hr0 := Real.sqrt_pos.mpr ht0
  have hr2 := Real.sq_sqrt ht0.le
  have hr40 : 40 ≤ Real.sqrt t := by nlinarith [Real.sqrt_nonneg (t : ℝ)]
  have hrmax : Real.sqrt t ≤ 2 * sigma := by nlinarith
  have hc : 1 ≤ 2 * sigma / Real.sqrt t := (le_div_iff₀ hr0).2 (by linarith)
  have hc0 : 0 < 2 * sigma / Real.sqrt t := by positivity
  have he : sigma ^ 2 / (2 * (2 * sigma / Real.sqrt t) ^ 2) = (t : ℝ) / 8 := by
    field_simp
    nlinarith [hr2]
  have h₁ : 1 / (2 * sigma / Real.sqrt t) ≤ 1 := (div_le_one hc0).2 hc
  have h₂ : (t : ℝ) / (2 * sigma / Real.sqrt t) ≤ t := by
    apply (div_le_iff₀ hc0).2
    nlinarith
  have h₃ : ((t : ℝ) ^ 2 - t) / (2 * sigma ^ 2) ≤ t := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * sigma ^ 2)).2
    nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr hts)]
  dsimp
  rw [he]
  exact ⟨hc0, hr40, hc, by linarith, by linarith⟩

theorem audit_small_order_middle_term_bound (q r sigma : ℝ) (l t : ℕ)
    (hq : 0 < q) (hs : 1 ≤ sigma) (hqs : q < 1 / (16 * sigma))
    (hl : 1 ≤ l) (hlmax : (l : ℝ) ≤ sigma ^ 2 * Real.log (1 / (q * sigma)))
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ht : 1600 ≤ t)
    (hts : (t : ℝ) ≤ 2 * sigma ^ 2) :
    ((l + 1).choose t : ℝ) * (q ^ t / (1 - q) ^ (t - 1)) *
      (∫ z : ℝ, |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ^ t
        ∂gaussianReal 0 (sigma ^ 2).toNNReal) ≤
      (2 * (21 / 20 : ℝ) ^ 3 + 1) * (32 / 15 : ℝ) ^ 3 *
        (q ^ 3 * (l : ℝ) ^ 3 / sigma ^ 3) * (1 / 2 : ℝ) ^ (t - 3) := by
  have hs0 : 0 < sigma := by linarith
  have hq1 : q < 1 := by linarith [(audit_sampling_probability_bound q sigma hq hs hqs).2]
  let u := (((l : ℝ) + 1) * q) / ((1 - q) * sigma)
  let c := 2 * sigma / Real.sqrt t
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u < 38 / 100 := audit_order_base_lt q sigma l hq hs hqs hl hlmax
  have hup := audit_order_base_bound q sigma l hq hs hqs hl
  change u ≤ _ at hup
  obtain ⟨hc0, hr40, hc1, he1, he2⟩ := audit_small_order_scaled_exponents sigma t hs ht hts
  change 0 < c at hc0
  change 1 / c + sigma ^ 2 / (2 * c ^ 2) ≤ _ at he1
  change ((t : ℝ) ^ 2 - t) / (2 * sigma ^ 2) + t / c + sigma ^ 2 / (2 * c ^ 2) ≤ _ at he2
  have hb := audit_weighted_small_order_bound q r sigma c (l + 1) t
    hq.le hq1 hr0 hr1 hs hc0 (by omega)
  have he₁ : ((l + 1 : ℕ) : ℝ) * (q / (1 - q)) * (c / sigma ^ 2) =
      u * (2 / Real.sqrt t) := by
    dsimp [u, c]; push_cast; field_simp <;> ring
  have he₂ : ((l + 1 : ℕ) : ℝ) * (q / (1 - q)) * (1 / sigma ^ 2) = u / sigma := by
    dsimp [u]; push_cast; field_simp <;> ring
  rw [he₁, he₂] at hb
  have hexp : Real.exp (3 * (t : ℝ)) = (Real.exp 1 ^ 3) ^ t := by
    rw [← pow_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h₁ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he1)
    (pow_nonneg (show 0 ≤ u * (2 / Real.sqrt t) by positivity) t)
  have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he2)
    (pow_nonneg (show 0 ≤ u * (2 / Real.sqrt t) by positivity) t)
  rw [hexp, ← mul_pow] at h₁ h₂
  have hbase : u * (2 / Real.sqrt t) * (Real.exp 1 ^ 3) ≤ (21 / 20 : ℝ) * u := by
    have hd : 2 / Real.sqrt t ≤ (1 / 20 : ℝ) := by
      apply (div_le_iff₀ (by linarith : 0 < Real.sqrt (t : ℝ))).2
      linarith
    have hh := mul_le_mul hd audit_exp_one_cube_lt.le
      (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 20)
    have hh' := mul_le_mul_of_nonneg_left hh hu0
    nlinarith only [hh']
  have hhalf : u * (2 / Real.sqrt t) * (Real.exp 1 ^ 3) ≤ (1 / 2 : ℝ) := by
    nlinarith only [hbase, hu1]
  have hp := audit_power_extract_three (u * (2 / Real.sqrt t) * (Real.exp 1 ^ 3))
    (21 / 20) u (1 / 2) t (by positivity) hbase hhalf (by omega)
  have hmid : (u / sigma) ^ t ≤ u ^ 3 * (1 / 2 : ℝ) ^ (t - 3) := by
    have hle : u / sigma ≤ u := (div_le_iff₀ hs0).2 (by nlinarith)
    simpa using audit_power_extract_three (u / sigma) 1 u (1 / 2) t
      (by positivity) (by simpa using hle) (by linarith) (by omega)
  have hu3 := pow_le_pow_left₀ hu0 hup 3
  have h₃ : ((32 / 15 : ℝ) * (q * l / sigma)) ^ 3 =
      (32 / 15 : ℝ) ^ 3 * (q ^ 3 * (l : ℝ) ^ 3 / sigma ^ 3) := by ring
  rw [h₃] at hu3
  have hlast := mul_le_mul_of_nonneg_right hu3
    (show 0 ≤ (2 * (21 / 20 : ℝ) ^ 3 + 1) * (1 / 2 : ℝ) ^ (t - 3) by positivity)
  nlinarith only [hb, h₁, h₂, hp, hmid, hlast]

theorem audit_large_order_base_endpoint (q sigma : ℝ) (l t : ℕ)
    (hq : 0 < q) (hs : 1 ≤ sigma) (hqs : q < 1 / (16 * sigma))
    (hlmax : (l : ℝ) ≤ sigma ^ 2 * Real.log (1 / (q * sigma)))
    (hts : 2 * sigma ^ 2 ≤ (t : ℝ)) (htl : t ≤ l + 1) :
    (Real.exp 1 * ((l : ℝ) + 1) * q / ((1 - q) * t)) *
        Real.exp (((t : ℝ) - 1) / (2 * sigma ^ 2)) ≤
      (16 * Real.exp 1 / 15) * Real.sqrt (q / sigma) := by
  have hs0 : 0 < sigma := by linarith
  have hqp := (audit_sampling_probability_bound q sigma hq hs hqs).2
  have hd : 0 < 1 - q := by linarith
  have hh := (audit_large_order_exponential_comparison sigma l t hs0 hts htl).trans
    (audit_order_exponential_endpoint q sigma l hq hs0 hlmax)
  have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ Real.exp 1 * q / (1 - q) by positivity)
  have he : Real.exp 1 * q / (1 - q) *
      ((((l : ℝ) + 1) / t) * Real.exp (((t : ℝ) - 1) / (2 * sigma ^ 2))) =
      (Real.exp 1 * ((l : ℝ) + 1) * q / ((1 - q) * t)) *
        Real.exp (((t : ℝ) - 1) / (2 * sigma ^ 2)) := by
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [he] at hm
  have hroot : q / Real.sqrt (q * sigma) = Real.sqrt (q / sigma) := by
    rw [Real.sqrt_div hq.le, Real.sqrt_mul hq.le]
    have hqr := Real.sq_sqrt hq.le
    have hqr0 : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
    have hsr0 : Real.sqrt sigma ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs0)
    field_simp
    nlinarith only [hqr]
  have he' : Real.exp 1 * q / (1 - q) * (1 / Real.sqrt (q * sigma)) =
      Real.exp 1 / (1 - q) * Real.sqrt (q / sigma) := by rw [← hroot]; ring
  rw [he'] at hm
  have heq : Real.exp 1 / (1 - q) ≤ 16 * Real.exp 1 / 15 := by
    apply (div_le_iff₀ hd).2
    nlinarith [Real.exp_pos 1]
  exact hm.trans (mul_le_mul_of_nonneg_right heq (Real.sqrt_nonneg _))

theorem audit_large_order_endpoint_small (q sigma : ℝ)
    (hq : 0 < q) (hs : 1 ≤ sigma) (hqs : q < 1 / (16 * sigma)) :
    (16 * Real.exp 1 / 15) * Real.sqrt (q / sigma) < 3 / 4 := by
  have hs0 : 0 < sigma := by linarith
  have hqs' : q * (16 * sigma) < 1 := (lt_div_iff₀ (by positivity)).1 hqs
  have hqdiv : q / sigma ≤ (1 / 16 : ℝ) := by
    apply (div_le_iff₀ hs0).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 16 * q by positivity)]
  have hr : Real.sqrt (q / sigma) ≤ (1 / 4 : ℝ) := by
    have hh := Real.sq_sqrt (div_nonneg hq.le hs0.le)
    nlinarith [Real.sqrt_nonneg (q / sigma)]
  have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ 16 * Real.exp 1 / 15 by positivity)
  have he := Real.exp_one_lt_d9
  nlinarith only [hh, he]

theorem audit_large_order_endpoint_sixth (q sigma : ℝ) (l : ℕ)
    (hq : 0 ≤ q) (hs : 0 < sigma) (hl : 1 ≤ l) :
    ((16 * Real.exp 1 / 15) * Real.sqrt (q / sigma)) ^ 6 ≤
      (16 * Real.exp 1 / 15) ^ 6 * (q ^ 3 * (l : ℝ) ^ 3 / sigma ^ 3) := by
  have hr : (Real.sqrt (q / sigma)) ^ 6 = q ^ 3 / sigma ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (by positivity), div_pow]
  rw [mul_pow, hr]
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl3 : (1 : ℝ) ≤ (l : ℝ) ^ 3 := one_le_pow₀ hl1
  have hh := mul_le_mul_of_nonneg_left hl3 (show 0 ≤ q ^ 3 / sigma ^ 3 by positivity)
  have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ (16 * Real.exp 1 / 15) ^ 6 by positivity)
  convert hm using 1 <;> ring

theorem audit_weighted_large_order_bound (q r sigma : ℝ) (n t : ℕ)
    (hq : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hs : 1 ≤ sigma) (ht : 1 ≤ t) :
    (n.choose t : ℝ) * (q ^ t / (1 - q) ^ (t - 1)) *
      (∫ z : ℝ, |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ^ t
        ∂gaussianReal 0 (sigma ^ 2).toNNReal) ≤
      2 * (Real.exp 1 * n * q / ((1 - q) * t)) ^ t +
      ((Real.exp 1 * n * q / ((1 - q) * t)) *
        Real.exp (((t : ℝ) - 1) / (2 * sigma ^ 2))) ^ t := by
  have hs0 : 0 < sigma := by linarith
  have hd : 0 < 1 - q := by linarith
  have hi : 0 ≤ ∫ z : ℝ,
      |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ^ t
        ∂gaussianReal 0 (sigma ^ 2).toNNReal := integral_nonneg (fun _ ↦ by positivity)
  have hc := mul_le_mul (audit_choose_le_exp_pow n t ht)
    (audit_remainder_coefficient_bound q hq hq1 t ht) (by positivity) (by positivity)
  have hc' : (n.choose t : ℝ) * (q ^ t / (1 - q) ^ (t - 1)) ≤
      (Real.exp 1 * n * q / ((1 - q) * t)) ^ t := by
    have he : Real.exp 1 * n / (t : ℝ) * (q / (1 - q)) =
        Real.exp 1 * n * q / ((1 - q) * t) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    rwa [← mul_pow, he] at hc
  have hb := mul_le_mul hc'
    (audit_gaussian_ratio_large_order_integral_bound r sigma hr0 hr1 hs t) hi (by positivity)
  have hs2 : 1 ≤ sigma ^ 2 := by nlinarith
  have hmid : (1 / sigma ^ 2) ^ t ≤ 1 := by
    exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 hs2)
  have he : Real.exp (((t : ℝ) ^ 2 - t) / (2 * sigma ^ 2)) =
      (Real.exp (((t : ℝ) - 1) / (2 * sigma ^ 2))) ^ t := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he] at hb
  have hm := mul_le_mul_of_nonneg_left hmid
    (show 0 ≤ (Real.exp 1 * n * q / ((1 - q) * t)) ^ t by positivity)
  rw [mul_pow]
  nlinarith only [hb, hm]

theorem audit_large_order_tail_term_bound (q r sigma : ℝ) (l t : ℕ)
    (hq : 0 < q) (hs : 1 ≤ sigma) (hqs : q < 1 / (16 * sigma))
    (hl : 1 ≤ l) (hlmax : (l : ℝ) ≤ sigma ^ 2 * Real.log (1 / (q * sigma)))
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ht : 1600 ≤ t)
    (hts : 2 * sigma ^ 2 ≤ (t : ℝ)) (htl : t ≤ l + 1) :
    ((l + 1).choose t : ℝ) * (q ^ t / (1 - q) ^ (t - 1)) *
      (∫ z : ℝ, |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ^ t
        ∂gaussianReal 0 (sigma ^ 2).toNNReal) ≤
      (2 * (Real.exp 1 / 2) ^ 3 * (32 / 15 : ℝ) ^ 3 +
        (16 * Real.exp 1 / 15) ^ 6 * (4 / 3 : ℝ) ^ 3) *
        (q ^ 3 * (l : ℝ) ^ 3 / sigma ^ 3) * (3 / 4 : ℝ) ^ (t - 3) := by
  have hs0 : 0 < sigma := by linarith
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hqp := (audit_sampling_probability_bound q sigma hq hs hqs).2
  have hd : 0 < 1 - q := by linarith
  have hq1 : q < 1 := by linarith
  let u := (((l : ℝ) + 1) * q) / ((1 - q) * sigma)
  let a := Real.exp 1 * ((l : ℝ) + 1) * q / ((1 - q) * t)
  let B := a * Real.exp (((t : ℝ) - 1) / (2 * sigma ^ 2))
  let Q := q ^ 3 * (l : ℝ) ^ 3 / sigma ^ 3
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u < 38 / 100 := audit_order_base_lt q sigma l hq hs hqs hl hlmax
  have hup := audit_order_base_bound q sigma l hq hs hqs hl
  change u ≤ _ at hup
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hsigmat : sigma / (t : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ ht0).2
    nlinarith [sq_nonneg (sigma - 1)]
  have ha : a ≤ (Real.exp 1 / 2) * u := by
    have hm := mul_le_mul_of_nonneg_left hsigmat (show 0 ≤ Real.exp 1 * u by positivity)
    have he : Real.exp 1 * u * (sigma / (t : ℝ)) = a := by
      dsimp [u, a]; field_simp <;> ring
    rw [he] at hm
    nlinarith only [hm]
  have ha34 : a ≤ (3 / 4 : ℝ) := by
    have he := Real.exp_one_lt_d9
    have hm := mul_le_mul (le_of_lt he) hu1.le hu0 (by norm_num)
    nlinarith only [ha, hm]
  have hp := audit_power_extract_three a (Real.exp 1 / 2) u (3 / 4) t ha0 ha ha34 (by omega)
  have hu3 := pow_le_pow_left₀ hu0 hup 3
  have heQ : ((32 / 15 : ℝ) * (q * l / sigma)) ^ 3 = (32 / 15 : ℝ) ^ 3 * Q := by
    dsimp [Q]; ring
  rw [heQ] at hu3
  have hp' := mul_le_mul_of_nonneg_right hu3
    (show 0 ≤ (Real.exp 1 / 2) ^ 3 * (3 / 4 : ℝ) ^ (t - 3) by positivity)
  have hB := audit_large_order_base_endpoint q sigma l t hq hs hqs hlmax hts htl
  change B ≤ _ at hB
  have hB34 : B ≤ (3 / 4 : ℝ) := hB.trans (audit_large_order_endpoint_small q sigma hq hs hqs).le
  have hB6 := (pow_le_pow_left₀ hB0 hB 6).trans
    (audit_large_order_endpoint_sixth q sigma l hq.le hs0 hl)
  change B ^ 6 ≤ (16 * Real.exp 1 / 15) ^ 6 * Q at hB6
  have hBt : B ^ t ≤ (16 * Real.exp 1 / 15) ^ 6 * Q * (3 / 4 : ℝ) ^ (t - 6) := by
    calc
      _ = B ^ 6 * B ^ (t - 6) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := mul_le_mul hB6 (pow_le_pow_left₀ hB0 hB34 _) (by positivity) (by positivity)
  have hepow : (3 / 4 : ℝ) ^ (t - 6) = (4 / 3 : ℝ) ^ 3 * (3 / 4 : ℝ) ^ (t - 3) := by
    have he : t - 3 = 3 + (t - 6) := by omega
    rw [he, pow_add]
    ring
  rw [hepow] at hBt
  have hb := audit_weighted_large_order_bound q r sigma (l + 1) t hq.le hq1 hr0 hr1 hs (by omega)
  simp only [Nat.cast_add, Nat.cast_one] at hb
  change _ ≤ 2 * a ^ t + B ^ t at hb
  change _ ≤ _ * Q * _
  nlinarith only [hb, hp, hp', hBt]

theorem audit_geometric_sum_Icc_three_quarters (n : ℕ) :
    ∑ t ∈ Finset.Icc 3 n, (3 / 4 : ℝ) ^ (t - 3) ≤ 4 := by
  have he : (∑ t ∈ Finset.Icc 3 n, (3 / 4 : ℝ) ^ (t - 3)) =
      ∑ k ∈ Finset.range (n - 2), (3 / 4 : ℝ) ^ k := by
    apply Finset.sum_bij (fun t _ ↦ t - 3)
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      simp only [Finset.mem_range]
      omega
    · intro t ht u hu he
      simp only [Finset.mem_Icc] at ht hu
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨k + 3, ?_, by omega⟩
      simp only [Finset.mem_Icc]
      omega
    · intro t ht
      rfl
  rw [he]
  exact audit_geometric_sum_three_quarters_le (n - 2)

theorem audit_remainder_sum_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (q r sigma : ℝ) (l : ℕ),
      0 < q → 1 ≤ sigma → q < 1 / (16 * sigma) → 1 ≤ l →
      (l : ℝ) ≤ sigma ^ 2 * Real.log (1 / (q * sigma)) → 0 ≤ r → r ≤ 1 →
      (∑ t ∈ Finset.Icc 3 (l + 1),
        ((l + 1).choose t : ℝ) * (q ^ t / (1 - q) ^ (t - 1)) *
          (∫ z : ℝ, |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ^ t
            ∂gaussianReal 0 (sigma ^ 2).toNNReal)) ≤
        K * (q ^ 3 * (l : ℝ) ^ 3 / sigma ^ 3) := by
  let C₀ := 1597 * (8 * Real.exp 1 + 1 + 8 * Real.exp 2560801) * (32 / 15 : ℝ) ^ 3
  let C₁ := (2 * (21 / 20 : ℝ) ^ 3 + 1) * (32 / 15 : ℝ) ^ 3
  let C₂ := 2 * (Real.exp 1 / 2) ^ 3 * (32 / 15 : ℝ) ^ 3 +
    (16 * Real.exp 1 / 15) ^ 6 * (4 / 3 : ℝ) ^ 3
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨C₀ + 4 * (C₁ + C₂), by positivity, ?_⟩
  intro q r sigma l hq hs hqs hl hlmax hr0 hr1
  let Q := q ^ 3 * (l : ℝ) ^ 3 / sigma ^ 3
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let s := Finset.Icc 3 (l + 1)
  let F := fun t ↦ ((l + 1).choose t : ℝ) * (q ^ t / (1 - q) ^ (t - 1)) *
    (∫ z : ℝ, |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ^ t
      ∂gaussianReal 0 (sigma ^ 2).toNNReal)
  have hfinite : ∑ t ∈ s.filter (fun t ↦ t ≤ 1599), F t ≤ C₀ * Q :=
    audit_small_order_finite_sum_bound q r sigma l hq hs hqs hl hlmax hr0 hr1
  have htail : ∑ t ∈ s.filter (fun t ↦ ¬t ≤ 1599), F t ≤ 4 * (C₁ + C₂) * Q := by
    have hterm : ∀ t ∈ s.filter (fun t ↦ ¬t ≤ 1599),
        F t ≤ (C₁ + C₂) * Q * (3 / 4 : ℝ) ^ (t - 3) := by
      intro t ht
      obtain ⟨htmem, htbig⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht3, htl⟩ := Finset.mem_Icc.mp htmem
      have ht1600 : 1600 ≤ t := by omega
      by_cases hts : (t : ℝ) ≤ 2 * sigma ^ 2
      · have hh := audit_small_order_middle_term_bound q r sigma l t hq hs hqs hl hlmax
          hr0 hr1 ht1600 hts
        change F t ≤ C₁ * Q * (1 / 2 : ℝ) ^ (t - 3) at hh
        have hp : (1 / 2 : ℝ) ^ (t - 3) ≤ (3 / 4 : ℝ) ^ (t - 3) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have hm := mul_le_mul_of_nonneg_left hp (mul_nonneg hC₁ hQ)
        have hn : 0 ≤ C₂ * Q * (3 / 4 : ℝ) ^ (t - 3) := by positivity
        nlinarith only [hh, hm, hn]
      · have hh := audit_large_order_tail_term_bound q r sigma l t hq hs hqs hl hlmax
          hr0 hr1 ht1600 (le_of_lt (lt_of_not_ge hts)) htl
        change F t ≤ C₂ * Q * (3 / 4 : ℝ) ^ (t - 3) at hh
        have hn : 0 ≤ C₁ * Q * (3 / 4 : ℝ) ^ (t - 3) := by positivity
        nlinarith only [hh, hn]
    have hh := Finset.sum_le_sum hterm
    have hgeom : ∑ t ∈ s.filter (fun t ↦ ¬t ≤ 1599), (3 / 4 : ℝ) ^ (t - 3) ≤ 4 := by
      apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ by positivity))
      exact audit_geometric_sum_Icc_three_quarters (l + 1)
    rw [← Finset.mul_sum] at hh
    have hm := mul_le_mul_of_nonneg_left hgeom (mul_nonneg (add_nonneg hC₁ hC₂) hQ)
    exact hh.trans (by nlinarith only [hm])
  have he := Finset.sum_filter_add_sum_filter_not s (fun t ↦ t ≤ 1599) F
  change ∑ t ∈ s, F t ≤ (C₀ + 4 * (C₁ + C₂)) * Q
  nlinarith only [hfinite, htail, he]

theorem audit_bool_coordinate_sum {N : ℕ} (i : Fin N) (F : (Fin N → Bool) → ℝ) :
    ∑ b : Fin N → Bool, F b =
      ∑ b : {b : Fin N → Bool // b i = false},
        (F b.1 + F (Function.update b.1 i true)) := by
  classical
  let e : (Fin N → Bool) ≃ Bool × {b : Fin N → Bool // b i = false} :=
    { toFun := fun b ↦ (b i, ⟨Function.update b i false, by simp⟩)
      invFun := fun b ↦ Function.update b.2.1 i b.1
      left_inv := by intro b; ext j; by_cases h : j = i <;> simp [h]
      right_inv := by
        rintro ⟨v, b, hb⟩
        apply Prod.ext
        · simp
        · apply Subtype.ext
          ext j
          by_cases h : j = i <;> simp [h, hb] }
  have hh := e.symm.sum_comp F
  rw [Fintype.sum_prod_type] at hh
  have he (b : {b : Fin N → Bool // b i = false}) : Function.update b.1 i false = b.1 := by
    ext j
    by_cases h : j = i <;> simp [h, b.2]
  simpa [e, Fintype.sum_bool, Finset.sum_add_distrib, he, add_comm] using hh.symm

theorem audit_paired_sampling_weights {N : ℕ} (q : unitInterval) (i : Fin N)
    (b : Fin N → Bool) (hb : b i = false) :
    let w := ∏ j ∈ Finset.univ.erase i, if b j then (q : ℝ) else 1 - (q : ℝ)
    auditSamplingWeight q b = (1 - (q : ℝ)) * w ∧
      auditSamplingWeight q (Function.update b i true) = (q : ℝ) * w := by
  classical
  dsimp
  have he : auditSamplingWeight q b =
      (if b i then (q : ℝ) else 1 - (q : ℝ)) *
        ∏ j ∈ Finset.univ.erase i, if b j then (q : ℝ) else 1 - (q : ℝ) := by
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  constructor
  · simpa [hb] using he
  · unfold auditSamplingWeight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self, ↓reduceIte]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem audit_paired_sampling_weight_total {N : ℕ} (q : unitInterval) (i : Fin N) :
    (∑ b : {b : Fin N → Bool // b i = false},
      ∏ j ∈ Finset.univ.erase i, if b.1 j then (q : ℝ) else 1 - (q : ℝ)) = 1 := by
  classical
  have hh := audit_bool_coordinate_sum i (auditSamplingWeight q)
  rw [audit_sampling_weight_total] at hh
  have he (b : {b : Fin N → Bool // b i = false}) :
      auditSamplingWeight q b.1 + auditSamplingWeight q (Function.update b.1 i true) =
        ∏ j ∈ Finset.univ.erase i, if b.1 j then (q : ℝ) else 1 - (q : ℝ) := by
    obtain ⟨h₁, h₂⟩ := audit_paired_sampling_weights q i b.1 b.2
    rw [h₁, h₂]
    ring
  simpa only [he] using hh.symm

theorem audit_paired_sampling_weight_pos {N : ℕ} (q : unitInterval)
    (hq : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (i : Fin N) (b : Fin N → Bool) :
    0 < ∏ j ∈ Finset.univ.erase i, if b j then (q : ℝ) else 1 - (q : ℝ) := by
  apply Finset.prod_pos
  intro j hj
  split_ifs <;> linarith

theorem audit_sampling_shift_update {D : Type} {N p : ℕ}
    (f : D → (Fin p → ℝ)) (d : Fin N → Option D) (i : Fin N)
    (b : Fin N → Bool) (hb : b i = false) :
    auditSamplingShift f d (Function.update b i true) =
      auditSamplingShift f d b + (d i).elim 0 f := by
  classical
  ext j
  change (∑ k, if Function.update b i true k then (d k).elim 0 (fun x ↦ f x j) else 0) =
    (∑ k, if b k then (d k).elim 0 (fun x ↦ f x j) else 0) + ((d i).elim 0 f) j
  have he : (∑ k, if Function.update b i true k then (d k).elim 0 (fun x ↦ f x j) else 0) =
      ∑ k, ((if b k then (d k).elim 0 (fun x ↦ f x j) else 0) +
        if k = i then (d i).elim 0 (fun x ↦ f x j) else 0) := by
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h : k = i
    · subst k; simp [hb]
    · simp [Function.update_of_ne h, h]
  rw [he, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  cases d i <;> rfl

theorem audit_sampling_shift_common {D : Type} {N p : ℕ}
    (f : D → (Fin p → ℝ)) (d d' : Fin N → Option D) (i : Fin N)
    (hcommon : ∀ j, j ≠ i → d j = d' j) (b : Fin N → Bool) (hb : b i = false) :
    auditSamplingShift f d b = auditSamplingShift f d' b := by
  ext j
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : k = i
  · subst k; simp [hb]
  · rw [hcommon k h]

theorem audit_sample_density_pairing {D : Type} {N p : ℕ}
    (q : unitInterval) (sigma : ℝ) (f : D → (Fin p → ℝ))
    (d : Fin N → Option D) (i : Fin N) (x : Fin p → ℝ) :
    auditSampleDensity q sigma f d x =
      ∑ b : {b : Fin N → Bool // b i = false},
        (∏ j ∈ Finset.univ.erase i, if b.1 j then (q : ℝ) else 1 - (q : ℝ)) *
          ((1 - (q : ℝ)) * auditGaussianDensity (sigma ^ 2).toNNReal
              (auditSamplingShift f d b.1) x +
            (q : ℝ) * auditGaussianDensity (sigma ^ 2).toNNReal
              (auditSamplingShift f d b.1 + (d i).elim 0 f) x) := by
  classical
  unfold auditSampleDensity
  rw [audit_bool_coordinate_sum i]
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨h₁, h₂⟩ := audit_paired_sampling_weights q i b.1 b.2
  rw [h₁, h₂, audit_sampling_shift_update f d i b.1 b.2]
  ring

theorem audit_adjacent_density_pairing {D : Type} {N p : ℕ}
    (q : unitInterval) (sigma : ℝ) (f : D → (Fin p → ℝ))
    (d d' : Fin N → Option D) (i : Fin N) (v : D)
    (hcommon : ∀ j, j ≠ i → d j = d' j) (hi : d i = some v) (hi' : d' i = none)
    (x : Fin p → ℝ) :
    auditSampleDensity q sigma f d x =
      (∑ b : {b : Fin N → Bool // b i = false},
        (∏ j ∈ Finset.univ.erase i, if b.1 j then (q : ℝ) else 1 - (q : ℝ)) *
          ((1 - (q : ℝ)) * auditGaussianDensity (sigma ^ 2).toNNReal
              (auditSamplingShift f d' b.1) x +
            (q : ℝ) * auditGaussianDensity (sigma ^ 2).toNNReal
              (auditSamplingShift f d' b.1 + f v) x)) ∧
    auditSampleDensity q sigma f d' x =
      ∑ b : {b : Fin N → Bool // b i = false},
        (∏ j ∈ Finset.univ.erase i, if b.1 j then (q : ℝ) else 1 - (q : ℝ)) *
          auditGaussianDensity (sigma ^ 2).toNNReal (auditSamplingShift f d' b.1) x := by
  classical
  constructor
  · rw [audit_sample_density_pairing q sigma f d i x]
    apply Finset.sum_congr rfl
    intro b hb
    rw [audit_sampling_shift_common f d d' i hcommon b.1 b.2, hi]
    rfl
  · rw [audit_sample_density_pairing q sigma f d' i x]
    apply Finset.sum_congr rfl
    intro b hb
    simp only [hi', Option.elim_none, add_zero]
    ring

theorem audit_mixture_power_lintegral_le {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (w : ι → ℝ) (a b : ι → Ω → ℝ) (l : ℕ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (hap : ∀ i x, 0 ≤ a i x) (hbp : ∀ i x, 0 < b i x)
    (hB : ∀ x, 0 < ∑ i, w i * b i x) :
    (∫⁻ x, ENNReal.ofReal ((∑ i, w i * a i x) ^ (l + 1) /
      (∑ i, w i * b i x) ^ l) ∂μ) ≤
      ∑ i, ENNReal.ofReal (w i) *
        ∫⁻ x, ENNReal.ofReal (a i x ^ (l + 1) / b i x ^ l) ∂μ := by
  have hn i x : 0 ≤ w i * (a i x ^ (l + 1) / b i x ^ l) := by
    exact mul_nonneg (hw i) (div_nonneg (pow_nonneg (hap i x) _) (pow_nonneg (hbp i x).le _))
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (∑ i, w i * (a i x ^ (l + 1) / b i x ^ l)) ∂μ :=
      lintegral_mono (fun x ↦ ENNReal.ofReal_le_ofReal
        (audit_mixture_power_le w (fun i ↦ a i x) (fun i ↦ b i x) l hw
          (fun i ↦ hap i x) (fun i ↦ hbp i x) (hB x)))
    _ = _ := by
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hn i _), ENNReal.ofReal_mul (hw _)]
      rw [lintegral_finsetSum Finset.univ (fun i _ ↦ by fun_prop)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [lintegral_const_mul _ (by fun_prop)]

theorem audit_gaussian_density_translate {p : ℕ} (v : NNReal)
    (s c x : Fin p → ℝ) :
    auditGaussianDensity v (s + c) x = auditGaussianDensity v c (x - s) := by
  unfold auditGaussianDensity
  apply Finset.prod_congr rfl
  intro j hj
  simpa only [Pi.add_apply, Pi.sub_apply, add_comm] using
    (gaussianPDFReal_sub (μ := c j) (v := v) (x j) (s j)).symm

theorem audit_gaussian_pair_translate {p : ℕ} (v : NNReal)
    (s c : Fin p → ℝ) (H : ℝ → ℝ → ENNReal) :
    (∫⁻ x, H (auditGaussianDensity v s x) (auditGaussianDensity v (s + c) x)
      ∂Measure.pi (fun _ : Fin p ↦ (volume : Measure ℝ))) =
    ∫⁻ x, H (auditGaussianDensity v 0 x) (auditGaussianDensity v c x)
      ∂Measure.pi (fun _ : Fin p ↦ (volume : Measure ℝ)) := by
  have he (x : Fin p → ℝ) : auditGaussianDensity v s x = auditGaussianDensity v 0 (x - s) := by
    simpa only [add_zero] using audit_gaussian_density_translate v s 0 x
  simp_rw [he, audit_gaussian_density_translate v s c]
  exact lintegral_sub_right_eq_self (μ := Measure.pi (fun _ : Fin p ↦ (volume : Measure ℝ)))
    (fun x ↦ H (auditGaussianDensity v 0 x) (auditGaussianDensity v c x)) s

theorem audit_gaussian_ratio_projection_lintegral {p : ℕ} (v : Fin p → ℝ)
    (hv : 0 < auditNorm v) (sigma : ℝ) (hs : 0 < sigma)
    (H : ℝ → ENNReal) (hH : Measurable H) :
    (∫⁻ x, H (auditGaussianDensity (sigma ^ 2).toNNReal v x /
      auditGaussianDensity (sigma ^ 2).toNNReal 0 x)
      ∂Measure.pi (fun _ : Fin p ↦ gaussianReal 0 (sigma ^ 2).toNNReal)) =
      ∫⁻ z, H (Real.exp (auditNorm v / sigma ^ 2 * z -
        auditNorm v ^ 2 / (2 * sigma ^ 2))) ∂gaussianReal 0 (sigma ^ 2).toNNReal := by
  have hs2 : (sigma ^ 2).toNNReal ≠ 0 := by positivity
  have he (x : Fin p → ℝ) :
      auditGaussianDensity (sigma ^ 2).toNNReal v x /
        auditGaussianDensity (sigma ^ 2).toNNReal 0 x =
        Real.exp (auditNorm v / sigma ^ 2 * (∑ j, (v j / auditNorm v) * x j) -
          auditNorm v ^ 2 / (2 * sigma ^ 2)) := by
    rw [audit_gaussian_density_ratio _ hs2, Real.toNNReal_of_nonneg (sq_nonneg sigma)]
    simp only [NNReal.coe_mk]
    have hdot : auditNorm v * (∑ j, (v j / auditNorm v) * x j) = ∑ j, x j * v j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      field_simp
    rw [← hdot]
    congr 1
    ring
  simp_rw [he]
  exact (audit_norm_gaussian_projection v hv (sigma ^ 2).toNNReal).lintegral_comp
    (f := fun z : ℝ ↦ H (Real.exp (auditNorm v / sigma ^ 2 * z -
      auditNorm v ^ 2 / (2 * sigma ^ 2))))
    (hH.comp (show Measurable (fun z : ℝ ↦ Real.exp (auditNorm v / sigma ^ 2 * z -
      auditNorm v ^ 2 / (2 * sigma ^ 2))) by fun_prop)).aemeasurable


 theorem audit_sum_split (F : ℕ → ℝ) (l : ℕ) (hl : 1 ≤ l) :
    ∑ t ∈ Finset.range (l + 2), F t = F 0 + F 1 + F 2 + ∑ t ∈ Finset.Icc 3 (l + 1), F t := by
  have h := Finset.sum_range_add_sum_Ico F (show 3 ≤ l + 2 by omega)
  have he : Finset.Ico 3 (l + 2) = Finset.Icc 3 (l + 1) := by ext t; simp; omega
  rw [he] at h
  simpa [Finset.sum_range_succ, add_assoc] using h.symm

 theorem audit_mixture_term_bounds (q R : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (hR : 0 < R) (t : ℕ) (ht : 1 ≤ t) :
    q ^ t * (R - 1) ^ t ≤ q ^ t / (1 - q) ^ (t - 1) * |R - 1| ^ t ∧
    (1 - q + q * R) * ((1 - (1 - q + q * R)) / (1 - q + q * R)) ^ t ≤
      q ^ t / (1 - q) ^ (t - 1) * |R - 1| ^ t := by
  let M := 1 - q + q * R
  have hd : 0 < 1 - q := by linarith
  have hM : 0 < M := by dsimp [M]; positivity
  have hdM : 1 - q ≤ M := by dsimp [M]; nlinarith
  have hp : (1 - q) ^ (t - 1) ≤ M ^ (t - 1) := pow_le_pow_left₀ hd.le hdM _
  have hp1 : (1 - q) ^ (t - 1) ≤ 1 := pow_le_one₀ hd.le (by linarith)
  have hab : |R - 1| ^ t = |(R - 1) ^ t| := (abs_pow _ _).symm
  have he : |1 - M| = q * |R - 1| := by
    have : 1 - M = -(q * (R - 1)) := by dsimp [M]; ring
    rw [this, abs_neg, abs_mul, abs_of_pos hq]
  constructor
  · calc
      _ ≤ q ^ t * |R - 1| ^ t := mul_le_mul_of_nonneg_left (by rw [hab]; exact le_abs_self _) (by positivity)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (pow_pos hd _)).2
        nlinarith [mul_le_mul_of_nonneg_left hp1 (show 0 ≤ q ^ t * |R - 1| ^ t by positivity)]
  · change M * ((1 - M) / M) ^ t ≤ _
    calc
      _ ≤ |M * ((1 - M) / M) ^ t| := le_abs_self _
      _ = q ^ t * |R - 1| ^ t / M ^ (t - 1) := by
        rw [abs_mul, abs_of_pos hM, abs_pow, abs_div, abs_of_pos hM, he, div_pow, mul_pow]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        simp only [Nat.succ_sub_one, pow_succ]
        field_simp
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos hd _) hp

theorem audit_mixture_pointwise_bounds (q R : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (hR : 0 < R) (l : ℕ) (hl : 1 ≤ l) :
    let S := ∑ t ∈ Finset.Icc 2 (l + 1), ((l + 1).choose t : ℝ) *
      (q ^ t / (1 - q) ^ (t - 1)) * |R - 1| ^ t
    (1 - q + q * R) ^ (l + 1) ≤ 1 + (l + 1 : ℕ) * q * (R - 1) + S ∧
    (1 - q + q * R) * (1 / (1 - q + q * R)) ^ (l + 1) ≤
      (1 - q + q * R) - (l + 1 : ℕ) * q * (R - 1) + S := by
  dsimp only
  have hs (F : ℕ → ℝ) : ∑ t ∈ Finset.range (l + 2), F t =
      F 0 + F 1 + ∑ t ∈ Finset.Icc 2 (l + 1), F t := by
    have h := Finset.sum_range_add_sum_Ico F (show 2 ≤ l + 2 by omega)
    have he : Finset.Ico 2 (l + 2) = Finset.Icc 2 (l + 1) := by ext t; simp; omega
    rw [he] at h
    simpa [Finset.sum_range_succ, add_assoc] using h.symm
  have hM : 0 < 1 - q + q * R := by positivity
  constructor
  · rw [audit_mixture_forward_binomial, hs]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero,
      mul_one, one_mul, pow_one]
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro t ht
    have hh := (audit_mixture_term_bounds q R hq hq1 hR t (by simp at ht; omega)).1
    have := mul_le_mul_of_nonneg_left hh (show 0 ≤ ((l + 1).choose t : ℝ) by positivity)
    simpa only [mul_assoc, sub_eq_add_neg] using this

  · rw [audit_mixture_reverse_binomial _ hM, hs]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero,
      mul_one, one_mul, pow_one]
    have he : ((l + 1 : ℕ) : ℝ) * (1 - q + q * R) *
        ((1 - (1 - q + q * R)) / (1 - q + q * R)) =
        -((l + 1 : ℕ) : ℝ) * q * (R - 1) := by field_simp; ring
    rw [he]
    simp only [sub_eq_add_neg, neg_mul]
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro t ht
    have hh := (audit_mixture_term_bounds q R hq hq1 hR t (by simp at ht; omega)).2
    have := mul_le_mul_of_nonneg_left hh (show 0 ≤ ((l + 1).choose t : ℝ) by positivity)
    simpa only [mul_assoc, sub_eq_add_neg] using this


set_option maxHeartbeats 1000000 in
theorem audit_mixture_scalar_bounds (K q r sigma : ℝ) (l : ℕ)
    (hq : 0 < q) (hs : 1 ≤ sigma) (hqs : q < 1 / (16 * sigma))
    (hl : 1 ≤ l) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hrem : (∑ t ∈ Finset.Icc 3 (l + 1), ((l + 1).choose t : ℝ) *
      (q ^ t / (1 - q) ^ (t - 1)) *
      (∫ z : ℝ, |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ^ t
        ∂gaussianReal 0 (sigma ^ 2).toNNReal)) ≤ K * (q ^ 3 * (l : ℝ) ^ 3 / sigma ^ 3)) :
    let R := fun z : ℝ ↦ Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2))
    let M := fun z ↦ 1 - q + q * R z
    let A := q ^ 2 * l * (l + 1) / ((1 - q) * sigma ^ 2) +
      K * q ^ 3 * (l : ℝ) ^ 3 / sigma ^ 3
    (∫⁻ z, ENNReal.ofReal (M z ^ (l + 1)) ∂gaussianReal 0 (sigma ^ 2).toNNReal) ≤
      ENNReal.ofReal (Real.exp A) ∧
    (∫⁻ z, ENNReal.ofReal (M z * (1 / M z) ^ (l + 1))
      ∂gaussianReal 0 (sigma ^ 2).toNNReal) ≤ ENNReal.ofReal (Real.exp A) := by
  dsimp only
  let μ := gaussianReal 0 (sigma ^ 2).toNNReal
  let R := fun z : ℝ ↦ Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2))
  let M := fun z ↦ 1 - q + q * R z
  let C := fun t ↦ ((l + 1).choose t : ℝ) * (q ^ t / (1 - q) ^ (t - 1))
  let S := fun z ↦ ∑ t ∈ Finset.Icc 2 (l + 1), C t * |R z - 1| ^ t
  let A := q ^ 2 * l * (l + 1) / ((1 - q) * sigma ^ 2) +
      K * q ^ 3 * (l : ℝ) ^ 3 / sigma ^ 3
  have hq1 : q < 1 := by linarith [(audit_sampling_probability_bound q sigma hq hs hqs).1]
  have hd : 0 < 1 - q := by linarith
  have hs0 : 0 < sigma := by linarith
  have hv : ((sigma ^ 2).toNNReal : ℝ) = sigma ^ 2 := by
    rw [Real.toNNReal_of_nonneg (sq_nonneg sigma)]; rfl
  have hRi : Integrable R μ := by
    have hh := audit_gaussian_ratio_integrable_pow (sigma ^ 2).toNNReal r 1
    simp only [hv, pow_one] at hh
    exact hh
  have hRm : (∫ z, R z ∂μ) = 1 := by
    have hh := audit_gaussian_ratio_moment (sigma ^ 2).toNNReal
      (show 0 < ((sigma ^ 2).toNNReal : ℝ) by rw [hv]; positivity) r 1
    simp only [hv, Nat.cast_one, pow_one, one_pow, sub_self, zero_mul, zero_div, Real.exp_zero] at hh
    exact hh
  have hTi (t : ℕ) : Integrable (fun z ↦ C t * |R z - 1| ^ t) μ :=
    (audit_gaussian_ratio_centered_integrable r sigma hr0 hr1 hs t).const_mul _
  have hSi : Integrable S μ := integrable_finsetSum _ (fun t _ ↦ hTi t)
  have hSm : (∫ z, S z ∂μ) ≤ A := by
    have he : Finset.Icc 2 (l + 1) = insert 2 (Finset.Icc 3 (l + 1)) := by
      ext t; simp; omega
    have hn : 2 ∉ Finset.Icc 3 (l + 1) := by simp
    simp only [S, integral_finsetSum _ (fun t _ ↦ hTi t), integral_const_mul]
    rw [he, Finset.sum_insert hn]
    have hm2 : (∫ z, |R z - 1| ^ 2 ∂μ) = Real.exp (r ^ 2 / sigma ^ 2) - 1 := by
      simp_rw [sq_abs]
      have hh := audit_gaussian_ratio_centered_second (sigma ^ 2).toNNReal
        (show 0 < ((sigma ^ 2).toNNReal : ℝ) by rw [hv]; exact sq_pos_of_pos hs0) r
      simp only [hv] at hh
      exact hh
    have hc2 : C 2 = (l : ℝ) * (l + 1) / 2 * (q ^ 2 / (1 - q)) := by
      dsimp [C]
      rw [Nat.cast_choose_two]
      push_cast
      ring
    rw [hm2, hc2]
    have hh := mul_le_mul_of_nonneg_left (audit_exp_variance_bound r sigma hr0 hr1 hs)
      (show 0 ≤ (l : ℝ) * (l + 1) / 2 * (q ^ 2 / (1 - q)) by positivity)
    have hc : (l : ℝ) * (l + 1) / 2 * (q ^ 2 / (1 - q)) * (2 / sigma ^ 2) =
      q ^ 2 * l * (l + 1) / ((1 - q) * sigma ^ 2) := by
        field_simp
    rw [hc] at hh
    dsimp [A]
    have hhrem : (∑ t ∈ Finset.Icc 3 (l + 1), C t * (∫ z, |R z - 1| ^ t ∂μ)) ≤
        K * q ^ 3 * (l : ℝ) ^ 3 / sigma ^ 3 := by
      convert hrem using 1 <;> first | rfl | ring
    exact add_le_add hh hhrem
  have hbound (B F : ℝ → ℝ) (hBi : Integrable B μ) (hBm : (∫ z, B z ∂μ) = 1)
      (hF : ∀ z, F z ≤ B z + S z) (hFn : ∀ z, 0 ≤ F z) :
      (∫⁻ z, ENNReal.ofReal (F z) ∂μ) ≤ ENNReal.ofReal (Real.exp A) := by
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (B z + S z) ∂μ :=
        lintegral_mono (fun z ↦ ENNReal.ofReal_le_ofReal (hF z))
      _ = ENNReal.ofReal (∫ z, (B z + S z) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (hBi.add hSi)
          (Filter.Eventually.of_forall (fun z ↦ (hFn z).trans (hF z)))).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        rw [integral_add hBi hSi, hBm]
        exact (add_le_add le_rfl hSm).trans (by simpa only [add_comm] using Real.add_one_le_exp A))
  have hMi : Integrable M μ := (integrable_const _).add (hRi.const_mul q)
  have hMm : (∫ z, M z ∂μ) = 1 := by
    dsimp [M]; rw [integral_add (integrable_const _) (hRi.const_mul _), integral_const_mul, hRm]
    simp
  have hLi : Integrable (fun z ↦ ((l + 1 : ℕ) : ℝ) * q * (R z - 1)) μ :=
    (hRi.sub (integrable_const _)).const_mul _
  have hLm : (∫ z, ((l + 1 : ℕ) : ℝ) * q * (R z - 1) ∂μ) = 0 := by
    rw [integral_const_mul, integral_sub hRi (integrable_const _), hRm]; simp
  constructor
  · apply hbound (fun z ↦ 1 + ((l + 1 : ℕ) : ℝ) * q * (R z - 1)) _
      ((integrable_const _).add hLi)
    · rw [integral_add (integrable_const _) hLi, hLm]; simp
    · intro z; exact (audit_mixture_pointwise_bounds q (R z) hq hq1 (Real.exp_pos _) l hl).1
    · intro z; exact pow_nonneg (by positivity) _
  · apply hbound (fun z ↦ M z - ((l + 1 : ℕ) : ℝ) * q * (R z - 1)) _ (hMi.sub hLi)
    · rw [integral_sub hMi hLi, hMm, hLm]; simp
    · intro z; exact (audit_mixture_pointwise_bounds q (R z) hq hq1 (Real.exp_pos _) l hl).2
    · intro z; positivity

theorem audit_ratio_projection_bound {p : ℕ} (v : Fin p → ℝ) (hv : auditNorm v ≤ 1)
    (sigma : ℝ) (hs : 0 < sigma) (H : ℝ → ENNReal) (hH : Measurable H) (B : ENNReal)
    (hscalar : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      (∫⁻ z, H (Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)))
        ∂gaussianReal 0 (sigma ^ 2).toNNReal) ≤ B) :
    (∫⁻ x, H (auditGaussianDensity (sigma ^ 2).toNNReal v x /
      auditGaussianDensity (sigma ^ 2).toNNReal 0 x)
      ∂Measure.pi (fun _ : Fin p ↦ gaussianReal 0 (sigma ^ 2).toNNReal)) ≤ B := by
  have hs2 : (sigma ^ 2).toNNReal ≠ 0 := by positivity
  have hn : 0 ≤ auditNorm v := Real.sqrt_nonneg _
  by_cases hz : auditNorm v = 0
  · have he := audit_norm_zero v hz
    subst v
    have hh := hscalar 0 (by norm_num) (by norm_num)
    simp only [zero_div, zero_mul, zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.exp_zero] at hh
    have hrat (x : Fin p → ℝ) : auditGaussianDensity (sigma ^ 2).toNNReal 0 x /
        auditGaussianDensity (sigma ^ 2).toNNReal 0 x = 1 :=
      div_self (ne_of_gt (audit_gaussian_density_pos _ hs2 _ _))
    simp_rw [hrat]
    simpa using hh
  · rw [audit_gaussian_ratio_projection_lintegral v (lt_of_le_of_ne hn (Ne.symm hz)) sigma hs H hH]
    exact hscalar (auditNorm v) hn hv

theorem audit_gaussian_density_factor {p : ℕ} (sigma : ℝ) (hs : 0 < sigma)
    (v : Fin p → ℝ) (F : ℝ → ℝ) (hF : Measurable F) :
    (∫⁻ x, ENNReal.ofReal (auditGaussianDensity (sigma ^ 2).toNNReal 0 x *
      F (auditGaussianDensity (sigma ^ 2).toNNReal v x /
        auditGaussianDensity (sigma ^ 2).toNNReal 0 x))
      ∂Measure.pi (fun _ : Fin p ↦ (volume : Measure ℝ))) =
    ∫⁻ x, ENNReal.ofReal (F (auditGaussianDensity (sigma ^ 2).toNNReal v x /
        auditGaussianDensity (sigma ^ 2).toNNReal 0 x))
      ∂Measure.pi (fun _ : Fin p ↦ gaussianReal 0 (sigma ^ 2).toNNReal) := by
  have hG : Measure.pi (fun _ : Fin p ↦ gaussianReal 0 (sigma ^ 2).toNNReal) =
      (Measure.pi (fun _ : Fin p ↦ (volume : Measure ℝ))).withDensity
        (fun x ↦ ENNReal.ofReal (auditGaussianDensity (sigma ^ 2).toNNReal 0 x)) :=
    audit_gaussian_product_density _ (by positivity) (0 : Fin p → ℝ)
  rw [hG]
  have hd0 := audit_gaussian_density_measurable (sigma ^ 2).toNNReal (0 : Fin p → ℝ)
  have hdv := audit_gaussian_density_measurable (sigma ^ 2).toNNReal v
  have hm : Measurable (fun x : Fin p → ℝ ↦ ENNReal.ofReal
      (F (auditGaussianDensity (sigma ^ 2).toNNReal v x /
        auditGaussianDensity (sigma ^ 2).toNNReal 0 x))) :=
    (hF.comp (hdv.div hd0)).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hd0.ennreal_ofReal hm]
  apply lintegral_congr
  intro x
  exact ENNReal.ofReal_mul (audit_gaussian_density_pos _ (by positivity) _ _).le

theorem audit_gaussian_pair_bound {p : ℕ} (K q sigma : ℝ) (l : ℕ)
    (hq : 0 < q) (hs : 1 ≤ sigma) (hqs : q < 1 / (16 * sigma))
    (hl : 1 ≤ l) (hlmax : (l : ℝ) ≤ sigma ^ 2 * Real.log (1 / (q * sigma)))
    (hK : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      (∑ t ∈ Finset.Icc 3 (l + 1), ((l + 1).choose t : ℝ) *
        (q ^ t / (1 - q) ^ (t - 1)) *
        (∫ z : ℝ, |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ^ t
          ∂gaussianReal 0 (sigma ^ 2).toNNReal)) ≤ K * (q ^ 3 * (l : ℝ) ^ 3 / sigma ^ 3))
    (v : Fin p → ℝ) (hv : auditNorm v ≤ 1) (e : Bool) :
    let g := auditGaussianDensity (p := p) (sigma ^ 2).toNNReal
    let a := fun x ↦ (1 - q) * g 0 x + q * g v x
    let A := q ^ 2 * l * (l + 1) / ((1 - q) * sigma ^ 2) +
      K * q ^ 3 * (l : ℝ) ^ 3 / sigma ^ 3
    (∫⁻ x, ENNReal.ofReal ((if e then a x else g 0 x) ^ (l + 1) /
      (if e then g 0 x else a x) ^ l)
      ∂Measure.pi (fun _ : Fin p ↦ (volume : Measure ℝ))) ≤ ENNReal.ofReal (Real.exp A) := by
  dsimp only
  have hs0 : 0 < sigma := by linarith
  have hs2 : (sigma ^ 2).toNNReal ≠ 0 := by positivity
  have hq1 : q < 1 := by linarith [(audit_sampling_probability_bound q sigma hq hs hqs).1]
  let g := auditGaussianDensity (p := p) (sigma ^ 2).toNNReal
  have hg (x : Fin p → ℝ) : 0 < g 0 x := audit_gaussian_density_pos _ hs2 _ _
  let M := fun R : ℝ ↦ 1 - q + q * R
  let F := fun R : ℝ ↦ if e then M R ^ (l + 1) else M R * (1 / M R) ^ (l + 1)
  have hF : Measurable F := by dsimp [F, M]; split <;> fun_prop
  have he (x : Fin p → ℝ) :
      (if e then (1 - q) * g 0 x + q * g v x else g 0 x) ^ (l + 1) /
        (if e then g 0 x else (1 - q) * g 0 x + q * g v x) ^ l =
      g 0 x * F (g v x / g 0 x) := by
    have hm : (1 - q) * g 0 x + q * g v x = g 0 x * M (g v x / g 0 x) := by
      dsimp [M]; field_simp [ne_of_gt (hg x)]
    have hmp : 0 < M (g v x / g 0 x) := by
      dsimp [M]
      exact add_pos (by linarith) (mul_pos hq (div_pos (audit_gaussian_density_pos _ hs2 _ _) (hg x)))
    dsimp only [F]
    rw [hm]
    cases e <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [mul_pow, pow_succ, pow_succ]
      field_simp [ne_of_gt (hg x), ne_of_gt hmp]
      simp [← mul_pow, ne_of_gt hmp]
    · rw [mul_pow, pow_succ]
      field_simp [ne_of_gt (hg x), ne_of_gt hmp]
  change (∫⁻ x, ENNReal.ofReal ((if e then (1 - q) * g 0 x + q * g v x else g 0 x) ^ (l + 1) /
    (if e then g 0 x else (1 - q) * g 0 x + q * g v x) ^ l) ∂_) ≤ _
  simp_rw [he]
  rw [audit_gaussian_density_factor sigma hs0 v F hF]
  apply audit_ratio_projection_bound v hv sigma hs0 (fun R ↦ ENNReal.ofReal (F R)) hF.ennreal_ofReal
  intro r hr0 hr1
  have hh := audit_mixture_scalar_bounds K q r sigma l hq hs hqs hl hr0 hr1 (hK r hr0 hr1)
  cases e
  · exact hh.2
  · exact hh.1

set_option maxHeartbeats 1000000 in
theorem audit_adjacent_density_bound {D : Type} {N p : ℕ}
    (K : ℝ) (q : unitInterval) (sigma : ℝ) (f : D → (Fin p → ℝ))
    (hf : ∀ x, auditNorm (f x) ≤ 1)
    (hq : 0 < (q : ℝ)) (hs : 1 ≤ sigma) (hqs : (q : ℝ) < 1 / (16 * sigma))
    (l : ℕ) (hl : 1 ≤ l) (hlmax : (l : ℝ) ≤ sigma ^ 2 * Real.log (1 / ((q : ℝ) * sigma)))
    (hK : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      (∑ t ∈ Finset.Icc 3 (l + 1), ((l + 1).choose t : ℝ) *
        ((q : ℝ) ^ t / (1 - (q : ℝ)) ^ (t - 1)) *
        (∫ z : ℝ, |Real.exp (r / sigma ^ 2 * z - r ^ 2 / (2 * sigma ^ 2)) - 1| ^ t
          ∂gaussianReal 0 (sigma ^ 2).toNNReal)) ≤ K * ((q : ℝ) ^ 3 * (l : ℝ) ^ 3 / sigma ^ 3))
    (d d' : Fin N → Option D) (i : Fin N) (v : D)
    (hc : ∀ j, j ≠ i → d j = d' j) (hi : d i = some v) (hi' : d' i = none)
    (e : Bool) :
    (∫⁻ x, ENNReal.ofReal
      ((if e then auditSampleDensity q sigma f d x else auditSampleDensity q sigma f d' x) ^ (l + 1) /
      (if e then auditSampleDensity q sigma f d' x else auditSampleDensity q sigma f d x) ^ l)
      ∂Measure.pi (fun _ : Fin p ↦ (volume : Measure ℝ))) ≤
      ENNReal.ofReal (Real.exp ((q : ℝ) ^ 2 * l * (l + 1) / ((1 - (q : ℝ)) * sigma ^ 2) +
        K * (q : ℝ) ^ 3 * (l : ℝ) ^ 3 / sigma ^ 3)) := by
  classical
  have hs0 : 0 < sigma := by linarith
  have hs2 : (sigma ^ 2).toNNReal ≠ 0 := by positivity
  have hq1 : (q : ℝ) < 1 := by linarith [(audit_sampling_probability_bound _ _ hq hs hqs).1]
  let w := fun b : {b : Fin N → Bool // b i = false} ↦
    ∏ j ∈ Finset.univ.erase i, if b.1 j then (q : ℝ) else 1 - (q : ℝ)
  let s := fun b : {b : Fin N → Bool // b i = false} ↦ auditSamplingShift f d' b.1
  let g := auditGaussianDensity (p := p) (sigma ^ 2).toNNReal
  let a := fun b x ↦ if e then (1 - (q : ℝ)) * g (s b) x + (q : ℝ) * g (s b + f v) x else g (s b) x
  let b := fun b x ↦ if e then g (s b) x else (1 - (q : ℝ)) * g (s b) x + (q : ℝ) * g (s b + f v) x
  have hpair := audit_adjacent_density_pairing q sigma f d d' i v hc hi hi'
  have hnum (x : Fin p → ℝ) :
      (if e then auditSampleDensity q sigma f d x else auditSampleDensity q sigma f d' x) =
      ∑ j, w j * a j x := by
    cases e
    · simpa only [Bool.false_eq_true, ↓reduceIte, a, w, s, g] using (hpair x).2
    · simpa only [↓reduceIte, a, w, s, g] using (hpair x).1
  have hden (x : Fin p → ℝ) :
      (if e then auditSampleDensity q sigma f d' x else auditSampleDensity q sigma f d x) =
      ∑ j, w j * b j x := by
    cases e
    · simpa only [Bool.false_eq_true, ↓reduceIte, b, w, s, g] using (hpair x).1
    · simpa only [↓reduceIte, b, w, s, g] using (hpair x).2
  have hw (j) : 0 ≤ w j := (audit_paired_sampling_weight_pos q hq hq1 i j.1).le
  have ha (j) : Measurable (a j) := by
    dsimp only [a]; split
    · exact (measurable_const.mul (audit_gaussian_density_measurable _ _)).add
        (measurable_const.mul (audit_gaussian_density_measurable _ _))
    · exact audit_gaussian_density_measurable _ _
  have hb (j) : Measurable (b j) := by
    dsimp only [b]; split
    · exact audit_gaussian_density_measurable _ _
    · exact (measurable_const.mul (audit_gaussian_density_measurable _ _)).add
        (measurable_const.mul (audit_gaussian_density_measurable _ _))
  have hgp (c x : Fin p → ℝ) : 0 < g c x := audit_gaussian_density_pos _ hs2 _ _
  have hap (j x) : 0 ≤ a j x := by
    have h1 := hgp (s j) x
    have h2 := hgp (s j + f v) x
    dsimp [a]; split <;> positivity
  have hbp (j x) : 0 < b j x := by
    have h1 := hgp (s j) x
    have h2 := hgp (s j + f v) x
    dsimp [b]; split <;> positivity
  have hB (x) : 0 < ∑ j, w j * b j x := by
    rw [← hden]
    cases e <;> exact audit_sample_density_pos q sigma hq hq1 hs2 f _ x
  simp_rw [hnum, hden]
  apply (audit_mixture_power_lintegral_le _ w a b l hw ha hb hap hbp hB).trans
  let B := ENNReal.ofReal (Real.exp ((q : ℝ) ^ 2 * l * (l + 1) / ((1 - (q : ℝ)) * sigma ^ 2) +
        K * (q : ℝ) ^ 3 * (l : ℝ) ^ 3 / sigma ^ 3))
  calc
    _ ≤ ∑ j, ENNReal.ofReal (w j) * B := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_right
      have ht := audit_gaussian_pair_translate (sigma ^ 2).toNNReal (s j) (f v)
        (fun u v ↦ ENNReal.ofReal ((if e then (1 - (q : ℝ)) * u + (q : ℝ) * v else u) ^ (l + 1) /
          (if e then u else (1 - (q : ℝ)) * u + (q : ℝ) * v) ^ l))
      change (∫⁻ x, ENNReal.ofReal ((if e then (1 - (q : ℝ)) * g (s j) x + (q : ℝ) * g (s j + f v) x else g (s j) x) ^ (l + 1) /
          (if e then g (s j) x else (1 - (q : ℝ)) * g (s j) x + (q : ℝ) * g (s j + f v) x) ^ l) ∂_) ≤ B
      rw [ht]
      exact audit_gaussian_pair_bound K q sigma l hq hs hqs hl hlmax hK (f v) (hf v) e
    _ = B := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw j)]
      have ht : ∑ j, w j = 1 := audit_paired_sampling_weight_total q i
      rw [ht]; simp

theorem prove_claim_3 : claim_3 := by
  obtain ⟨K, hKpos, hK⟩ := audit_remainder_sum_bound
  refine ⟨K, hKpos, ?_⟩
  intro D N p hp f hf sigma q hs hq hqs l hl hlmax d d' hadj
  have hs0 : 0 < sigma := by linarith
  have hs2 : (sigma ^ 2).toNNReal ≠ 0 := by positivity
  have hq1 : (q : ℝ) < 1 := by linarith [(audit_sampling_probability_bound _ _ hq hs hqs).1]
  refine ⟨audit_sample_law_ac q sigma hq hq1 hs2 f d d', ?_⟩
  rw [audit_sample_density_moment_formula q sigma hq hq1 hs2 f d d' l]
  obtain ⟨i, v, hc, hi⟩ := hadj
  have hk := fun r hr0 hr1 ↦ hK (q : ℝ) r sigma l hq hs hqs hl hlmax hr0 hr1
  rcases hi with hi | hi
  · exact audit_adjacent_density_bound K q sigma f hf hq hs hqs l hl hlmax hk d d' i v hc hi.1 hi.2 true
  · exact audit_adjacent_density_bound K q sigma f hf hq hs hqs l hl hlmax hk d' d i v
      (fun j hj ↦ (hc j hj).symm) hi.2 hi.1 false

end Audit.A3221
