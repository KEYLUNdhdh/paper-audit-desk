import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3514

open Classical

noncomputable def epresent {m : ℕ} (ω : {p : Fin m × Fin m // p.1 < p.2} → Bool) (i j : Fin m) : Bool :=
  if h : i < j then ω ⟨(i, j), h⟩ else if h : j < i then ω ⟨(j, i), h⟩ else false

noncomputable def triSet {m : ℕ} (ω : {p : Fin m × Fin m // p.1 < p.2} → Bool) : Finset (Finset (Fin m)) :=
  (Finset.powersetCard 3 Finset.univ).filter fun s => ∀ i ∈ s, ∀ j ∈ s, i < j → epresent ω i j = true

noncomputable def triCount {m : ℕ} (ω : {p : Fin m × Fin m // p.1 < p.2} → Bool) : ℕ :=
  (triSet ω).card

noncomputable def gWeight {m : ℕ} (p : ℝ) (ω : {p : Fin m × Fin m // p.1 < p.2} → Bool) : ℝ :=
  ∏ e, if ω e then p else 1 - p

noncomputable def triProbGT (m : ℕ) (p thr : ℝ) : ℝ :=
  ∑ ω : {p : Fin m × Fin m // p.1 < p.2} → Bool, if thr < (triCount ω : ℝ) then gWeight p ω else 0

noncomputable def triCount3 {n : ℕ} (ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) : ℕ :=
  (Finset.univ.filter fun t : Fin n × Fin n × Fin n =>
    ω.1 (t.1, t.2.1) = true ∧ ω.2.1 (t.1, t.2.2) = true ∧ ω.2.2 (t.2.1, t.2.2) = true).card

noncomputable def triWeight {n : ℕ} (p : ℝ) (ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) : ℝ :=
  (∏ a, ∏ b, if ω.1 (a, b) then p else 1 - p) * (∏ a, ∏ c, if ω.2.1 (a, c) then p else 1 - p) *
    (∏ b, ∏ c, if ω.2.2 (b, c) then p else 1 - p)

noncomputable def triProbGT3 (n : ℕ) (p thr : ℝ) : ℝ :=
  ∑ ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool),
    if thr < (triCount3 ω : ℝ) then triWeight p ω else 0

noncomputable def disjointTriangles {m : ℕ} (ω : {p : Fin m × Fin m // p.1 < p.2} → Bool) (thr : ℝ) : Prop :=
  ∃ S : Finset (Finset (Fin m)), S ⊆ triSet ω ∧
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → Disjoint s t) ∧ thr ≤ (S.card : ℝ)

noncomputable def disjointProb (m : ℕ) (p thr : ℝ) : ℝ :=
  ∑ ω : {p : Fin m × Fin m // p.1 < p.2} → Bool,
    if disjointTriangles ω thr then gWeight p ω else 0

noncomputable def binProb (m : ℕ) (α K : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), if K * (m : ℝ) * α ≤ (k : ℝ) then
    (m.choose k : ℝ) * α ^ k * (1 - α) ^ (m - k) else 0

noncomputable def wBernProb {m : ℕ} (q w : Fin m → ℝ) (μ lam : ℝ) : ℝ :=
  ∑ s ∈ Finset.powerset Finset.univ, if μ + lam < ∑ i ∈ s, w i then
    (∏ i ∈ s, q i) * (∏ i ∈ Finset.univ \ s, (1 - q i)) else 0

noncomputable def degTo {n : ℕ} (ω : Fin n × Fin n → Bool) (a : Fin n) : ℕ :=
  (Finset.univ.filter fun b => ω (a, b) = true).card

noncomputable def degFrom {n : ℕ} (ω : Fin n × Fin n → Bool) (b : Fin n) : ℕ :=
  (Finset.univ.filter fun a => ω (a, b) = true).card

noncomputable def qKfun (C ε K : ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  min ((Real.exp 1 / K) ^ (K * (n : ℝ) * p)) (Real.exp (-C * ε ^ 2 * K * (n : ℝ) * p))

noncomputable def rKfun (C ε K : ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  if ((n : ℝ) ^ 2)⁻¹ < qKfun C ε K n p then 3 * (n : ℝ) * ε / (K ^ 4)
  else ε ^ 2 * (n : ℝ) * p * Real.log (1 / p) / (K * Real.log K)

noncomputable def badCount {n : ℕ} (ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool))
    (X : Fin 3) (K p : ℝ) : ℕ :=
  (Finset.univ.filter fun x : Fin n =>
    if X.val = 0 then K * (n : ℝ) * p ≤ ((max (degTo ω.1 x) (degTo ω.2.1 x) : ℕ) : ℝ)
    else if X.val = 1 then K * (n : ℝ) * p ≤ ((max (degFrom ω.1 x) (degTo ω.2.2 x) : ℕ) : ℝ)
    else K * (n : ℝ) * p ≤ ((max (degFrom ω.2.1 x) (degFrom ω.2.2 x) : ℕ) : ℝ)).card

noncomputable def degFailProb (n : ℕ) (p ε C K : ℝ) (X : Fin 3) : ℝ :=
  ∑ ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool),
    if rKfun C ε K n p ≤ (badCount ω X K p : ℝ) then triWeight p ω else 0

theorem triCount_le_choose {m : ℕ} (ω : {p : Fin m × Fin m // p.1 < p.2} → Bool) :
    (triCount ω : ℝ) ≤ (m.choose 3 : ℝ) := by
  have h : triCount ω ≤ m.choose 3 := by
    calc triCount ω ≤ (Finset.powersetCard 3 (Finset.univ : Finset (Fin m))).card :=
          Finset.card_filter_le _ _
      _ = m.choose 3 := by rw [Finset.card_powersetCard]; simp
  exact_mod_cast h

theorem triCount3_le_cube {n : ℕ} (ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) :
    (triCount3 ω : ℝ) ≤ (n : ℝ) ^ 3 := by
  have h : triCount3 ω ≤ n ^ 3 := by
    calc triCount3 ω ≤ (Finset.univ : Finset (Fin n × Fin n × Fin n)).card :=
          Finset.card_filter_le _ _
      _ = n ^ 3 := by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
  exact_mod_cast h

theorem binsum_eq (m : ℕ) (α : ℝ) :
    ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * α ^ k * (1 - α) ^ (m - k) = 1 := by
  have h := add_pow α (1 - α) m
  simp at h
  calc ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * α ^ k * (1 - α) ^ (m - k)
      = ∑ k ∈ Finset.range (m + 1), α ^ k * (1 - α) ^ (m - k) * (m.choose k : ℝ) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ = 1 := h.symm

theorem exp_ge_mul {t : ℝ} (_ht : 0 ≤ t) : Real.exp 1 * t ≤ Real.exp t := by
  have h := Real.add_one_le_exp (t - 1)
  have h2 : Real.exp t = Real.exp 1 * Real.exp (t - 1) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
  linarith

/-- Theorem 1.1: upper tail for triangles in G(m,p) when p exceeds m-inverse times log m. -/
def claim_1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ p : ℝ, 0 < p → p ≤ 1 →
    (m : ℝ)⁻¹ * Real.log (m : ℝ) < p →
    triProbGT m p ((1 + η) * (m.choose 3 : ℝ) * p ^ 3) < p ^ (c * (m : ℝ) ^ 2 * p ^ 2)

/-- Proposition 1.2: lower bound for the upper tail when p exceeds 1/m, apart from the zero case. -/
def claim_2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ p : ℝ, 0 < p → p ≤ 1 → (m : ℝ)⁻¹ < p →
    ¬ ((m.choose 3 : ℝ) ≤ 2 * (m.choose 3 : ℝ) * p ^ 3) →
    Real.exp (-C * (m : ℝ) ^ 3 * p ^ 3) < triProbGT m p (2 * (m.choose 3 : ℝ) * p ^ 3)

/-- Theorem 1.3: upper tail for triangles in G(m,p) for every p. -/
def claim_3 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ p : ℝ, 0 < p → p ≤ 1 →
    triProbGT m p ((1 + η) * (m.choose 3 : ℝ) * p ^ 3) <
      Real.exp (-c * min ((m : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) ((m : ℝ) ^ 3 * p ^ 3))

/-- Theorem 1.4: upper tail for triangles in the tripartite random graph. -/
def claim_4 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ p : ℝ, 0 < p → p ≤ 1 →
    triProbGT3 n p ((1 + δ) * (n : ℝ) ^ 3 * p ^ 3) <
      Real.exp (-c * min ((n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) ((n : ℝ) ^ 3 * p ^ 3))

/-- Lemma 2.1 (nondegenerate reading): binomial upper tail with a fixed constant C and one fixed small epsilon, for m at least 1 and alpha strictly between 0 and 1. -/
def claim_5 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ K : ℝ, 1 + ε < K → ∀ m : ℕ, 1 ≤ m → ∀ α : ℝ,
    0 < α → α < 1 →
    binProb m α K < min ((Real.exp 1 / K) ^ (K * (m : ℝ) * α)) (Real.exp (-C * ε ^ 2 * K * (m : ℝ) * α))

/-- Lemma 2.2: weighted Bernoulli sum upper tail bound. -/
def claim_6 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∀ w q : Fin m → ℝ, ∀ z μ lam : ℝ,
    (∀ i, 0 ≤ w i ∧ w i ≤ z) → (∀ i, 0 ≤ q i ∧ q i ≤ 1) → μ = ∑ i, q i * w i → η * μ ≤ lam →
    wBernProb q w μ lam < Real.exp (-c * lam / z)

/-- Lemma 2.3: few vertices of large degree in the tripartite random graph, with high probability. -/
def claim_7 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ T : ℝ, 0 < T ∧ ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 ≤ 1 ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ ε0 → ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
    ∀ p : ℝ, 0 < p → p ≤ 1 → (ε ^ 3)⁻¹ * (n : ℝ)⁻¹ < p →
      p < (1 + 150 * ε) ^ ((-1 : ℝ) / 3) → ∀ K : ℝ, 1 + ε < K → ∀ X : Fin 3,
      degFailProb n p ε C K X ≤ p ^ (T * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2)

/-- Proposition 3.1: many pairwise disjoint triangles occur with probability at least an exponential in m cubed p cubed. -/
def claim_8 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ c0 : ℝ, 0 < c0 → ∃ M0 : ℕ, ∀ m : ℕ, M0 ≤ m → ∀ p : ℝ, (m : ℝ)⁻¹ < p →
    p < c0 * (m : ℝ) ^ ((-5 : ℝ) / 6) →
    Real.exp (-C * (m : ℝ) ^ 3 * p ^ 3) < disjointProb m p (2 * (m.choose 3 : ℝ) * p ^ 3)

/-- Proof step for Theorem 1.4 implying Theorem 1.3: the ratio (1+delta)/(1-delta) with delta from eta. -/
def claim_9 : Prop :=
  ∀ η : ℝ, 0 < η → (1 + η / (2 + η)) / (1 - η / (2 + η)) = 1 + η

theorem prove_claim_9 : claim_9 := by
  intro η hη
  have hne : (2 : ℝ) + η ≠ 0 := ne_of_gt (by linarith)
  field_simp
  ring

/-- Proof step: delta from eta lies strictly between 0 and 1. -/
def claim_10 : Prop :=
  ∀ η : ℝ, 0 < η → 0 < η / (2 + η) ∧ η / (2 + η) < 1

theorem prove_claim_10 : claim_10 := by
  intro η hη
  constructor
  · exact div_pos hη (by linarith)
  · rw [div_lt_one (by linarith : (0 : ℝ) < 2 + η)]; linarith

/-- Proof step in the deduction of Theorem 1.3 from Theorem 1.4: the bound on alpha from the conditional expectation. -/
def claim_11 : Prop :=
  ∀ ρ δ ξ α : ℝ, 0 < δ → δ < 1 → 0 < ρ → ρ ≤ 1 → 0 < ξ →
    ρ * ξ ≤ α * (1 - δ) * ρ * ξ + (1 - α) * ξ → α ≤ 1 - ρ * δ / (1 - ρ + ρ * δ)

theorem prove_claim_11 : claim_11 := by
  intro ρ δ ξ α hδ0 hδ1 hρ0 hρ1 hξ0 hξ
  have hden : 0 < 1 - ρ + ρ * δ := by
    have hpos : 0 < ρ * δ := mul_pos hρ0 hδ0
    linarith
  have h4 : ρ ≤ α * (1 - δ) * ρ + (1 - α) := by
    have h3 := (div_le_div_iff_of_pos_right hξ0).mpr hξ
    have e1 : ρ * ξ / ξ = ρ := mul_div_cancel_right₀ ρ (ne_of_gt hξ0)
    have e2 : (α * (1 - δ) * ρ * ξ + (1 - α) * ξ) / ξ = α * (1 - δ) * ρ + (1 - α) := by
      field_simp
    rw [e1, e2] at h3
    exact h3
  have hkey : α * (1 - ρ + ρ * δ) ≤ 1 - ρ := by
    ring_nf at h4 ⊢
    linarith
  have heq : (1 - ρ) / (1 - ρ + ρ * δ) = 1 - ρ * δ / (1 - ρ + ρ * δ) := by
    field_simp; ring
  rw [← heq]
  exact (le_div_iff₀ hden).mpr hkey

/-- Proof step: factoring m squared p squared from the minimum in Theorem 1.3. -/
def claim_12 : Prop :=
  ∀ m : ℕ, ∀ p : ℝ, 0 ≤ p →
    min ((m : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) ((m : ℝ) ^ 3 * p ^ 3) =
      (m : ℝ) ^ 2 * p ^ 2 * min (Real.log (1 / p)) ((m : ℝ) * p)

theorem prove_claim_12 : claim_12 := by
  intro m p hp
  have hnn : (0 : ℝ) ≤ (m : ℝ) ^ 2 * p ^ 2 := by positivity
  have e : (m : ℝ) ^ 3 * p ^ 3 = (m : ℝ) ^ 2 * p ^ 2 * ((m : ℝ) * p) := by ring
  rw [e]
  by_cases h : Real.log (1 / p) ≤ (m : ℝ) * p
  · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h hnn)]
  · rw [min_eq_right (le_of_not_ge h), min_eq_right (mul_le_mul_of_nonneg_left (le_of_not_ge h) hnn)]

/-- Proof step: a real power of p written with the exponential and log of 1/p. -/
def claim_13 : Prop :=
  ∀ p c X : ℝ, 0 < p → p < 1 → p ^ (c * X) = Real.exp (-(c * X) * Real.log (1 / p))

theorem prove_claim_13 : claim_13 := by
  intro p c X hp0 hp1
  rw [Real.rpow_def_of_pos hp0]
  congr 1
  have hlog : Real.log (1 / p) = -Real.log p := by rw [one_div, Real.log_inv]
  rw [hlog]; ring

/-- Proof step: the first bound in equation (16) of the proof of Theorem 1.4. -/
def claim_14 : Prop :=
  ∀ β p : ℝ, 0 < β → 0 < p → p ≤ 1 → p ^ β * Real.log (1 / p) ≤ ((Real.exp 1) * β)⁻¹

theorem prove_claim_14 : claim_14 := by
  intro β p hβ hp0 hp1
  have hlognn : 0 ≤ Real.log (1 / p) := by
    rw [one_div]; exact Real.log_nonneg ((one_le_inv₀ hp0).mpr hp1)
  set y := β * Real.log (1 / p) with hy
  have hy0 : 0 ≤ y := mul_nonneg hβ.le hlognn
  have hexp : Real.exp 1 * y ≤ Real.exp y := exp_ge_mul hy0
  have hpp : p ^ β * Real.exp y = 1 := by
    have e1 : Real.exp y = (1 / p) ^ β := by
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 / p)]
      congr 1; rw [hy]; ring
    rw [e1, mul_comm (p ^ β) ((1 / p) ^ β), ← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 / p) hp0.le,
      one_div_mul_cancel (ne_of_gt hp0), Real.one_rpow]
  have hle : Real.exp 1 * (p ^ β * y) ≤ 1 := by
    calc Real.exp 1 * (p ^ β * y) = p ^ β * (Real.exp 1 * y) := by ring
      _ ≤ p ^ β * Real.exp y := mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hp0.le β)
      _ = 1 := hpp
  rw [inv_eq_one_div, le_div_iff₀ (mul_pos (Real.exp_pos 1) hβ)]
  have heq : (p ^ β * Real.log (1 / p)) * (Real.exp 1 * β) = Real.exp 1 * (p ^ β * y) := by
    rw [hy]; ring
  rw [heq]; exact hle

/-- Proof step: the second bound in equation (16) of the proof of Theorem 1.4. -/
def claim_15 : Prop :=
  ∀ β p : ℝ, 0 < β → 0 < p → p ≤ 1 →
    p ^ β * (Real.log (1 / p)) ^ 2 ≤ 4 * (((Real.exp 1) * β) ^ 2)⁻¹

theorem prove_claim_15 : claim_15 := by
  intro β p hβ hp0 hp1
  have hlognn : 0 ≤ Real.log (1 / p) := by
    rw [one_div]; exact Real.log_nonneg ((one_le_inv₀ hp0).mpr hp1)
  set y := β * Real.log (1 / p) with hy
  have hy0 : 0 ≤ y := mul_nonneg hβ.le hlognn
  have hpp : p ^ β * Real.exp y = 1 := by
    have e1 : Real.exp y = (1 / p) ^ β := by
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 / p)]
      congr 1; rw [hy]; ring
    rw [e1, mul_comm (p ^ β) ((1 / p) ^ β), ← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 / p) hp0.le,
      one_div_mul_cancel (ne_of_gt hp0), Real.one_rpow]
  have hexp2 : (Real.exp 1 * y / 2) ^ 2 ≤ Real.exp y := by
    have hhalf := exp_ge_mul (show (0 : ℝ) ≤ y / 2 by linarith)
    have hnn : (0 : ℝ) ≤ Real.exp 1 * y / 2 := by
      apply div_nonneg _ (by norm_num)
      exact mul_nonneg (Real.exp_pos 1).le hy0
    have hsq : (Real.exp 1 * y / 2) ^ 2 ≤ (Real.exp (y / 2)) ^ 2 :=
      pow_le_pow_left₀ hnn (by linarith [hhalf]) 2
    have heq : Real.exp y = (Real.exp (y / 2)) ^ 2 := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    rw [heq]; exact hsq
  have h1 : p ^ β * (Real.exp 1 * y / 2) ^ 2 ≤ 1 := by
    calc p ^ β * (Real.exp 1 * y / 2) ^ 2 ≤ p ^ β * Real.exp y :=
          mul_le_mul_of_nonneg_left hexp2 (Real.rpow_nonneg hp0.le β)
      _ = 1 := hpp
  have hle : (Real.exp 1) ^ 2 * (p ^ β * y ^ 2) ≤ 4 := by
    have heq2 : (Real.exp 1) ^ 2 * (p ^ β * y ^ 2) = 4 * (p ^ β * (Real.exp 1 * y / 2) ^ 2) := by ring
    rw [heq2]; linarith
  have hpos : (0 : ℝ) < ((Real.exp 1) * β) ^ 2 := by positivity
  have hrw : (4 : ℝ) * (((Real.exp 1) * β) ^ 2)⁻¹ = 4 / (((Real.exp 1) * β) ^ 2) := by
    rw [div_eq_mul_inv]
  rw [hrw, le_div_iff₀ hpos]
  rw [hy] at hle
  ring_nf at hle ⊢
  linarith

/-- Proof step: the first bound in equation (11) after Lemma 2.3. -/
def claim_16 : Prop :=
  ∀ ε K n p t : ℝ, 0 < ε → ε ≤ 1 → 1 + ε < K → 0 < n * p * t →
    ε ^ 2 * n * p * t / (K * Real.log K) < 2 * ε * n * p * t / K

theorem prove_claim_16 : claim_16 := by
  intro ε K n p t hε0 hε1 hK hA
  have hK0 : (0 : ℝ) < K := by linarith
  have hlogpos : 0 < Real.log K := Real.log_pos (by linarith)
  have hlogε : ε < 2 * Real.log K := by
    have h1 : Real.log (1 + ε) ≤ Real.log K := Real.log_le_log (by linarith) hK.le
    have h2 : ε / (1 + ε) < Real.log (1 + ε) := by
      have hx : (0 : ℝ) < (1 + ε)⁻¹ := by positivity
      have hx1 : (1 + ε)⁻¹ ≠ 1 := by
        intro hcon
        have h1ε : (1 : ℝ) + ε = 1 := inv_eq_one.mp hcon
        linarith
      have h := Real.log_lt_sub_one_of_pos hx hx1
      rw [Real.log_inv] at h
      have hne : (1 : ℝ) + ε ≠ 0 := ne_of_gt (by linarith)
      have heq : ε / (1 + ε) = 1 - (1 + ε)⁻¹ := by field_simp; ring
      rw [heq]; linarith
    have h3 : ε / 2 ≤ ε / (1 + ε) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by linarith : (0 : ℝ) < 1 + ε)]
      have hmul : ε * ε ≤ ε * 1 := by
        have := mul_le_mul_of_nonneg_left hε1 hε0.le; simpa using this
      nlinarith
    linarith
  rw [div_lt_div_iff₀ (mul_pos hK0 hlogpos) hK0]
  have hpos : (0 : ℝ) < ε * (n * p * t) * K :=
    mul_pos (mul_pos hε0 hA) hK0
  have hmul := mul_lt_mul_of_pos_right hlogε hpos
  ring_nf at hmul ⊢
  linarith

/-- Proof step: the second bound in equation (11) after Lemma 2.3. -/
def claim_17 : Prop :=
  ∀ ε K n p : ℝ, 0 < ε → 0 < p → p < 1 → 0 < K → p ^ (-ε) < K → 0 < n * p →
    ε ^ 2 * n * p * Real.log (1 / p) / (K * Real.log K) < ε * n * p / K

theorem prove_claim_17 : claim_17 := by
  intro ε K n p hε0 hp0 hp1 hK0 hKp hnpt
  have hlognn : 0 ≤ Real.log (1 / p) := by
    rw [one_div]; exact Real.log_nonneg ((one_le_inv₀ hp0).mpr hp1.le)
  have h1 : Real.log (p ^ (-ε)) < Real.log K :=
    Real.log_lt_log (Real.rpow_pos_of_pos hp0 _) hKp
  have h2 : Real.log (p ^ (-ε)) = ε * Real.log (1 / p) := by
    rw [Real.log_rpow hp0, one_div, Real.log_inv]; ring
  have hlogεt : ε * Real.log (1 / p) < Real.log K := by rw [h2] at h1; exact h1
  have hlogpos : 0 < Real.log K := lt_of_le_of_lt (mul_nonneg hε0.le hlognn) hlogεt
  rw [div_lt_div_iff₀ (mul_pos hK0 hlogpos) hK0]
  have hpos : (0 : ℝ) < ε * (n * p) * K := mul_pos (mul_pos hε0 hnpt) hK0
  have hmul := mul_lt_mul_of_pos_right hlogεt hpos
  ring_nf at hmul ⊢
  linarith

/-- Proof step: the triangle count in G(m,p) is at most the number of triples. -/
def claim_18 : Prop :=
  ∀ m : ℕ, ∀ ω : {p : Fin m × Fin m // p.1 < p.2} → Bool, (triCount ω : ℝ) ≤ (m.choose 3 : ℝ)

theorem prove_claim_18 : claim_18 := by
  intro m ω; exact triCount_le_choose ω

/-- Proof step: the tripartite triangle count is at most n cubed. -/
def claim_19 : Prop :=
  ∀ n : ℕ, ∀ ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool),
    (triCount3 ω : ℝ) ≤ (n : ℝ) ^ 3

theorem prove_claim_19 : claim_19 := by
  intro n ω; exact triCount3_le_cube ω

/-- Proof step: in the zero case of Proposition 1.2 the triangle count cannot exceed the threshold. -/
def claim_20 : Prop :=
  ∀ m : ℕ, ∀ p : ℝ, ∀ ω : {p : Fin m × Fin m // p.1 < p.2} → Bool,
    (m.choose 3 : ℝ) ≤ 2 * (m.choose 3 : ℝ) * p ^ 3 → (triCount ω : ℝ) ≤ 2 * (m.choose 3 : ℝ) * p ^ 3

theorem prove_claim_20 : claim_20 := by
  intro m p ω h
  have hle := triCount_le_choose ω
  linarith

/-- Proof step: when p is not small in the proof of Theorem 1.4 the tripartite count cannot exceed the threshold. -/
def claim_21 : Prop :=
  ∀ n : ℕ, ∀ p δ : ℝ, ∀ ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool),
    (n : ℝ) ^ 3 ≤ (1 + δ) * (n : ℝ) ^ 3 * p ^ 3 → (triCount3 ω : ℝ) ≤ (1 + δ) * (n : ℝ) ^ 3 * p ^ 3

theorem prove_claim_21 : claim_21 := by
  intro n p δ ω h
  have hle := triCount3_le_cube ω
  linarith

/-- Proof step: binomial probabilities sum to one. -/
def claim_22 : Prop :=
  ∀ m : ℕ, ∀ α : ℝ, ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * α ^ k * (1 - α) ^ (m - k) = 1

theorem prove_claim_22 : claim_22 := by
  intro m α; exact binsum_eq m α

/-- Proof step: the binomial upper tail probability is at most one. -/
def claim_23 : Prop :=
  ∀ m : ℕ, ∀ α K : ℝ, 0 ≤ α → α ≤ 1 → binProb m α K ≤ 1

theorem prove_claim_23 : claim_23 := by
  intro m α K hα0 hα1
  calc binProb m α K ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * α ^ k * (1 - α) ^ (m - k) := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hk : K * (m : ℝ) * α ≤ (k : ℝ)
        · simp [hk]
        · simp only [hk, ite_false]
          positivity
    _ = 1 := binsum_eq m α

/-- Proof step: choosing three vertices after removing disjoint triangles uses at most the full choose factor. -/
def claim_24 : Prop :=
  ∀ m i : ℕ, (m - 3 * i).choose 3 ≤ m.choose 3

theorem prove_claim_24 : claim_24 := by
  intro m i
  exact Nat.choose_mono 3 (by omega)

/-- Proof step: the denominator in the alpha bound of the deduction of Theorem 1.3 is positive. -/
def claim_25 : Prop :=
  ∀ ρ δ : ℝ, 0 < δ → δ < 1 → 0 ≤ ρ → ρ ≤ 1 → 0 < 1 - ρ + ρ * δ

theorem prove_claim_25 : claim_25 := by
  intro ρ δ hδ0 hδ1 hρ0 hρ1
  rcases eq_or_lt_of_le hρ0 with hzero | hρpos
  · rw [← hzero]; norm_num
  · have hpos : 0 < ρ * δ := mul_pos hρpos hδ0
    linarith

/-- Proof step: log of 1/p is nonnegative for probabilities p up to one. -/
def claim_26 : Prop :=
  ∀ p : ℝ, 0 < p → p ≤ 1 → 0 ≤ Real.log (1 / p)

theorem prove_claim_26 : claim_26 := by
  intro p hp0 hp1
  rw [one_div]; exact Real.log_nonneg ((one_le_inv₀ hp0).mpr hp1)

end Audit.A3514
