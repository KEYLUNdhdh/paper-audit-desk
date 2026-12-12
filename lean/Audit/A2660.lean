import Mathlib

set_option autoImplicit false

namespace Audit.A2660

open Finset Filter Topology MeasureTheory ProbabilityTheory

def isKGraph (n k : ℕ) (H : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ H, e.card = k

def deg {n : ℕ} (H : Finset (Finset (Fin n))) (S : Finset (Fin n)) : ℕ :=
  (H.filter (fun e => S ⊆ e)).card

noncomputable def minDeg {n : ℕ} (d : ℕ) (H : Finset (Finset (Fin n))) : ℕ :=
  sInf {t : ℕ | ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d, deg H S = t}

def isMatching {n : ℕ} (H : Finset (Finset (Fin n))) (M : Finset (Finset (Fin n))) : Prop :=
  M ⊆ H ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id

def isFracMatching {n : ℕ} (H : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℝ) : Prop :=
  (∀ e ∈ H, 0 ≤ w e ∧ w e ≤ 1) ∧
  (∀ v : Fin n, ∑ e ∈ H.filter (fun e => v ∈ e), w e ≤ 1)

noncomputable def nuStar {n : ℕ} (H : Finset (Finset (Fin n))) : ℝ :=
  sSup {t : ℝ | ∃ w, isFracMatching H w ∧ t = ∑ e ∈ H, w e}

noncomputable def m_d (k n d s : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ H : Finset (Finset (Fin n)), isKGraph n k H → m ≤ minDeg d H →
    ∃ M, isMatching H M ∧ s ≤ M.card}

noncomputable def f_d (k n d : ℕ) (s : ℝ) : ℕ :=
  sInf {m : ℕ | ∀ H : Finset (Finset (Fin n)), isKGraph n k H → m ≤ minDeg d H →
    s ≤ nuStar H}

noncomputable def Q_val (l : ℕ) (μ : Fin l → ℝ) (t : Fin l) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin l => t.val ≤ i.val),
    (1 - μ i / (1 - ∑ j ∈ Finset.univ.filter (fun j : Fin l => j.val < t.val), μ j))

noncomputable def samuelsInf (l : ℕ) (μ : Fin l → ℝ) : ℝ :=
  sInf {p : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (X : Fin l → Ω → ℝ),
    (∀ i, Measurable (X i)) ∧
    (∀ i, Integrable (X i) P) ∧
    (∀ i ω, 0 ≤ X i ω) ∧
    iIndepFun X P ∧
    (∀ i, ∫ ω, X i ω ∂P = μ i) ∧
    p = (P {ω | ∑ i, X i ω < 1}).toReal}

/-- Proposition 1.1 -/
def claim_1 : Prop :=
  ∀ k d n : ℕ, 3 ≤ k → 1 ≤ d → d ≤ k - 1 → k ≤ n →
    f_d k n d ((n : ℝ) / k) ≤ f_d (k - d) (n - d) 0 ((n : ℝ) / k)

/-- Theorem 1.2 as printed -/
def claim_2 : Prop :=
  ∀ k d : ℕ, 3 ≤ k → (k : ℤ) - 4 ≤ (d : ℤ) → d ≤ k - 1 →
    Tendsto
      (fun n : ℕ => (f_d k n d ((n : ℝ) / k) : ℝ) /
        ((1 - ((k - 1 : ℝ) / k) ^ (k - d)) * (Nat.choose (n - d) (k - d) : ℝ)))
      atTop (nhds 1)

/-- Proposition 2.1 -/
def claim_3 : Prop :=
  ∀ l : ℕ, (hl : 2 ≤ l) → ∀ x : ℝ, 0 < x → x ≤ 1 / ((l : ℝ) + 1) →
    Finset.inf' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (Q_val l (fun _ => x)) =
      Q_val l (fun _ => x) ⟨0, by omega⟩ ∧
    Q_val l (fun _ => x) ⟨0, by omega⟩ = (1 - x) ^ l

/-- Theorem 2.1 -/
def claim_4 : Prop :=
  ∀ l : ℕ, (hl : 3 ≤ l) → ∀ x : ℝ, 0 < x → x ≤ 1 / ((l : ℝ) + 1) →
    samuelsInf l (fun _ => x) =
      Finset.inf' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (Q_val l (fun _ => x)) →
    Tendsto
      (fun m : ℕ => (f_d l m 0 (x * (m : ℝ)) : ℝ) /
        ((1 - (1 - x) ^ l) * (Nat.choose m l : ℝ)))
      atTop (nhds 1)

/-- Section 5, lines 954-956 as printed -/
def claim_5 : Prop :=
  ∀ n T : ℕ, 2 ≤ n → 0 < T →
    (2 : ℝ) / 5 * (n : ℝ) ≤ (T : ℝ) → (T : ℝ) ≤ (1 : ℝ) / 2 * (n : ℝ) →
    max (Nat.choose (2 * T) 2) (Nat.choose n 2 - Nat.choose (n - T) 2) =
      Nat.choose (2 * T) 2

/-- Section 5, lines 954-956 intended -/
def claim_6 : Prop :=
  ∀ n T : ℕ, 2 ≤ n → 0 < T →
    (2 * (n : ℝ) + 1) / 5 ≤ (T : ℝ) → (T : ℝ) ≤ (1 : ℝ) / 2 * (n : ℝ) →
    max (Nat.choose (2 * T) 2) (Nat.choose n 2 - Nat.choose (n - T) 2) =
      Nat.choose (2 * T) 2

/-- Theorem 1.1 -/
def claim_7 : Prop :=
  ∀ k d : ℕ, 1 ≤ d → d + 1 ≤ k → ∀ c : ℝ, 0 < c →
    Tendsto
      (fun n : ℕ => (f_d k n d ((n : ℝ) / k) : ℝ) /
        (c * (Nat.choose (n - d) (k - d) : ℝ)))
      atTop (nhds 1) →
    Tendsto
      (fun q : ℕ => (m_d k (k * q) d q : ℝ) /
        (max c (1 / 2) * (Nat.choose (k * q - d) (k - d) : ℝ)))
      atTop (nhds 1)

/-- Corollary 1.1 -/
def claim_8 : Prop :=
  Tendsto (fun q : ℕ => (m_d 4 (4 * q) 1 q : ℝ) /
    ((37 / 64 : ℝ) * (Nat.choose (4 * q - 1) 3 : ℝ))) atTop (nhds 1) ∧
  Tendsto (fun q : ℕ => (m_d 5 (5 * q) 2 q : ℝ) /
    ((1 / 2 : ℝ) * (Nat.choose (5 * q - 2) 3 : ℝ))) atTop (nhds 1) ∧
  Tendsto (fun q : ℕ => (m_d 5 (5 * q) 1 q : ℝ) /
    ((369 / 625 : ℝ) * (Nat.choose (5 * q - 1) 4 : ℝ))) atTop (nhds 1) ∧
  Tendsto (fun q : ℕ => (m_d 6 (6 * q) 2 q : ℝ) /
    ((671 / 1296 : ℝ) * (Nat.choose (6 * q - 2) 4 : ℝ))) atTop (nhds 1) ∧
  Tendsto (fun q : ℕ => (m_d 7 (7 * q) 3 q : ℝ) /
    ((1 / 2 : ℝ) * (Nat.choose (7 * q - 3) 4 : ℝ))) atTop (nhds 1)

-- ============================================================================
-- Helper lemmas for fractional matchings, LP duality, and hypergraph degrees
-- ============================================================================

private lemma nuStar_set_nonempty {n : ℕ} (H : Finset (Finset (Fin n))) :
    {t : ℝ | ∃ w, isFracMatching H w ∧ t = ∑ e ∈ H, w e}.Nonempty := by
  refine ⟨0, fun _ => 0, ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ => by simp⟩, by simp⟩

private lemma nuStar_set_bddAbove {n : ℕ} (H : Finset (Finset (Fin n))) :
    BddAbove {t : ℝ | ∃ w, isFracMatching H w ∧ t = ∑ e ∈ H, w e} := by
  refine ⟨(H.card : ℝ), ?_⟩
  rintro t ⟨w, hw, rfl⟩
  calc ∑ e ∈ H, w e ≤ ∑ _e ∈ H, (1 : ℝ) := Finset.sum_le_sum (fun e he => (hw.1 e he).2)
    _ = (H.card : ℝ) := by simp

private lemma frac_weak_duality {n : ℕ} (H : Finset (Finset (Fin n)))
    (y : Fin n → ℝ) (hy0 : ∀ v, 0 ≤ y v) (hy1 : ∀ e ∈ H, 1 ≤ ∑ v ∈ e, y v) :
    nuStar H ≤ ∑ v : Fin n, y v := by
  refine csSup_le (nuStar_set_nonempty H) ?_
  rintro t ⟨w, hw, rfl⟩
  have h1 : ∑ e ∈ H, w e ≤ ∑ e ∈ H, w e * ∑ v ∈ e, y v := by
    refine Finset.sum_le_sum (fun e he => ?_)
    have hwe := (hw.1 e he).1
    have hye := hy1 e he
    nlinarith
  have h2 : ∑ e ∈ H, w e * ∑ v ∈ e, y v =
      ∑ v : Fin n, y v * ∑ e ∈ H.filter (fun e => v ∈ e), w e := by
    simp_rw [Finset.mul_sum]
    have hl : ∀ e ∈ H, ∑ v ∈ e, w e * y v = ∑ v : Fin n, if v ∈ e then w e * y v else 0 := by
      intro e _
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp
    rw [Finset.sum_congr rfl hl, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases hv : v ∈ e <;> simp [hv, mul_comm]
  have h3 : ∑ v : Fin n, y v * ∑ e ∈ H.filter (fun e => v ∈ e), w e ≤ ∑ v : Fin n, y v := by
    refine Finset.sum_le_sum (fun v _ => ?_)
    have hyv := hy0 v
    have hwv := hw.2 v
    nlinarith
  linarith

private lemma frac_strong_duality_lt {n k : ℕ} (hk : 1 ≤ k) (H : Finset (Finset (Fin n)))
    (hH : isKGraph n k H) (s : ℝ) (hs : 0 < s) (hnu : nuStar H < s) :
    ∃ y : Fin n → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ 1) ∧
      (∑ v : Fin n, y v < s) ∧ (∀ e ∈ H, 1 ≤ ∑ v ∈ e, y v) := by
  by_cases hE : H = ∅
  · subst hE
    exact ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, by simpa, by simp⟩
  have hEne : H.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
  -- Compact convex simplex B in (H → ℝ)
  let B : Set (H → ℝ) := {w | (∀ e, 0 ≤ w e) ∧ ∑ e : H, w e = s}
  have hB_conv : Convex ℝ B := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    refine ⟨fun e => add_nonneg (mul_nonneg ha (hw₁.1 e)) (mul_nonneg hb (hw₂.1 e)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hw₁.2, hw₂.2]
    nlinarith
  have hB_closed : IsClosed B := by
    have h1 : IsClosed {w : H → ℝ | ∀ e, 0 ≤ w e} := by
      have : {w : H → ℝ | ∀ e, 0 ≤ w e} = ⋂ e : H, {w : H → ℝ | 0 ≤ w e} := by ext; simp
      rw [this]
      exact isClosed_iInter (fun e => isClosed_le continuous_const (continuous_apply e))
    have h2 : IsClosed {w : H → ℝ | ∑ e : H, w e = s} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  have hB_sub : B ⊆ Set.pi Set.univ (fun _ : H => Set.Icc (0 : ℝ) s) := by
    intro w hw e _
    refine ⟨hw.1 e, ?_⟩
    have := Finset.single_le_sum (fun x _ => hw.1 x) (Finset.mem_univ e)
    linarith [hw.2]
  have hB_comp : IsCompact B :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset hB_closed hB_sub
  -- Linear incidence map T : (H → ℝ) →ₗ[ℝ] (Fin n → ℝ)
  let T : (H → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun w v => ∑ e : H, if v ∈ e.1 then w e else 0
      map_add' := fun w₁ w₂ => by
        ext v
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        split_ifs <;> simp
      map_smul' := fun c w => by
        ext v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        split_ifs <;> simp }
  have hT_cont : Continuous T := LinearMap.continuous_of_finiteDimensional T
  let K₁ : Set (Fin n → ℝ) := T '' B
  let K₂ : Set (Fin n → ℝ) := {u | ∀ v, u v ≤ 1}
  have hK₁_conv : Convex ℝ K₁ := hB_conv.linear_image T
  have hK₁_comp : IsCompact K₁ := hB_comp.image hT_cont
  have hK₂_conv : Convex ℝ K₂ := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hu₁ v
    have h2 := hu₂ v
    nlinarith
  have hK₂_closed : IsClosed K₂ := by
    have : K₂ = ⋂ v : Fin n, {u : Fin n → ℝ | u v ≤ 1} := by ext; simp [K₂]
    rw [this]
    exact isClosed_iInter (fun v => isClosed_le (continuous_apply v) continuous_const)
  have hdisj : Disjoint K₁ K₂ := by
    rw [Set.disjoint_left]
    rintro u ⟨w, hwB, rfl⟩ hu2
    let w' : Finset (Fin n) → ℝ := fun e => if he : e ∈ H then w ⟨e, he⟩ else 0
    have hw'_match : isFracMatching H w' := by
      have hdeg : ∀ v : Fin n, ∑ e ∈ H.filter (fun e => v ∈ e), w' e ≤ 1 := by
        intro v
        have hsum : ∑ e ∈ H.filter (fun e => v ∈ e), w' e = T w v := by
          rw [Finset.sum_filter]
          simp only [T, LinearMap.coe_mk, AddHom.coe_mk, w']
          rw [← Finset.sum_attach H]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          simp only [e.2, dite_true]
        rw [hsum]
        exact hu2 v
      refine ⟨fun e he => ⟨?_, ?_⟩, hdeg⟩
      · simp only [w', he, dite_true]
        exact hwB.1 ⟨e, he⟩
      · have hcard : 0 < e.card := by rw [hH e he]; omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard
        have hle : w' e ≤ ∑ e' ∈ H.filter (fun e' => v ∈ e'), w' e' := by
          refine Finset.single_le_sum (fun e' he' => ?_) (Finset.mem_filter.mpr ⟨he, hv⟩)
          have he'H := (Finset.mem_filter.mp he').1
          simp only [w', he'H, dite_true]
          exact hwB.1 ⟨e', he'H⟩
        exact le_trans hle (hdeg v)
    have htot : ∑ e ∈ H, w' e = s := by
      rw [← Finset.sum_coe_sort H w', ← hwB.2]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      simp [w']
    have hle : s ≤ nuStar H := by
      rw [← htot]
      exact le_csSup (nuStar_set_bddAbove H) ⟨w', hw'_match, rfl⟩
    linarith
  obtain ⟨f, u, v, hf1, huv, hf2⟩ :=
    geometric_hahn_banach_compact_closed hK₁_conv hK₁_comp hK₂_conv hK₂_closed hdisj
  let α : Fin n → ℝ := fun i => -f (Pi.single i 1)
  have hf_eq : ∀ z : Fin n → ℝ, -f z = ∑ i : Fin n, α i * z i := by
    intro z
    have hz : z = ∑ i : Fin n, z i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [α]
    ring
  have hα_nonneg : ∀ i : Fin n, 0 ≤ α i := by
    intro i
    by_contra hneg
    push_neg at hneg
    let M : ℝ := max 0 ((|v| + 1) / (-α i))
    have hM0 : 0 ≤ M := le_max_left _ _
    let b : Fin n → ℝ := fun j => if j = i then -M else 0
    have hb : b ∈ K₂ := by
      intro j
      simp only [b]
      split_ifs <;> linarith
    have hfb := hf2 b hb
    have hgb : -f b = α i * (-M) := by
      rw [hf_eq b]
      rw [Finset.sum_eq_single i]
      · simp [b]
      · intro j _ hji; simp [b, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hM1 : (|v| + 1) / (-α i) ≤ M := le_max_right _ _
    have hnegpos : 0 < -α i := by linarith
    have hmul : |v| + 1 ≤ (-α i) * M := by
      have := (div_le_iff₀ hnegpos).mp hM1
      linarith
    have hvle : -v ≤ |v| := neg_le_abs v
    linarith
  have hsum_lt : ∑ i : Fin n, α i < -v := by
    have h1K₂ : (fun _ : Fin n => (1 : ℝ)) ∈ K₂ := fun _ => le_rfl
    have h := hf2 (fun _ => 1) h1K₂
    have heq : -f (fun _ => 1) = ∑ i : Fin n, α i := by
      rw [hf_eq]
      simp
    linarith
  have hc_pos : 0 < -v := by
    have h0 : (0 : ℝ) ≤ ∑ i : Fin n, α i := Finset.sum_nonneg (fun i _ => hα_nonneg i)
    linarith
  let c : ℝ := -v
  let y : Fin n → ℝ := fun i => min 1 ((s / c) * α i)
  refine ⟨y, fun i => ⟨le_min zero_le_one (mul_nonneg (div_nonneg hs.le hc_pos.le) (hα_nonneg i)),
    min_le_left _ _⟩, ?_, ?_⟩
  · calc ∑ i : Fin n, y i ≤ ∑ i : Fin n, (s / c) * α i :=
          Finset.sum_le_sum (fun i _ => min_le_right _ _)
      _ = (s / c) * ∑ i : Fin n, α i := by rw [← Finset.mul_sum]
      _ < (s / c) * c := mul_lt_mul_of_pos_left hsum_lt (div_pos hs hc_pos)
      _ = s := div_mul_cancel₀ s (ne_of_gt hc_pos)
  · intro e he
    by_cases hex : ∃ i ∈ e, 1 ≤ (s / c) * α i
    · obtain ⟨i, hi, hge⟩ := hex
      have hyi : y i = 1 := min_eq_left hge
      calc (1 : ℝ) = y i := hyi.symm
        _ ≤ ∑ j ∈ e, y j := Finset.single_le_sum
            (fun j _ => le_min zero_le_one (mul_nonneg (div_nonneg hs.le hc_pos.le) (hα_nonneg j))) hi
    · push_neg at hex
      have hye : ∑ i ∈ e, y i = (s / c) * ∑ i ∈ e, α i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => min_eq_right (hex i hi).le)
      rw [hye]
      let w0 : H → ℝ := Pi.single ⟨e, he⟩ s
      have hw0B : w0 ∈ B := by
        refine ⟨fun x => ?_, ?_⟩
        · by_cases hx : x = ⟨e, he⟩
          · subst hx; simp [w0, hs.le]
          · simp [w0, hx]
        · rw [Finset.sum_eq_single ⟨e, he⟩]
          · simp [w0]
          · intro x _ hx; simp [w0, hx]
          · intro hx; exact absurd (Finset.mem_univ _) hx
      have hTw0 : T w0 ∈ K₁ := ⟨w0, hw0B, rfl⟩
      have h1 := hf1 (T w0) hTw0
      have hTw0_val : ∀ i : Fin n, T w0 i = if i ∈ e then s else 0 := by
        intro i
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk, w0]
        rw [Finset.sum_eq_single ⟨e, he⟩]
        · simp
        · intro x _ hx; simp [Pi.single_eq_of_ne hx]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      have hgTw0 : -f (T w0) = s * ∑ i ∈ e, α i := by
        rw [hf_eq (T w0)]
        simp_rw [hTw0_val, mul_ite, mul_zero, ← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ e) = e := by ext i; simp
        rw [hfilt, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      have hgt : c < s * ∑ i ∈ e, α i := by linarith
      have : (s / c) * ∑ i ∈ e, α i = (s * ∑ i ∈ e, α i) / c := by ring
      rw [this, one_le_div hc_pos]
      exact hgt.le

private lemma minDeg_le_deg {n d : ℕ} (H : Finset (Finset (Fin n)))
    (S : Finset (Fin n)) (hS : S.card = d) : minDeg d H ≤ deg H S := by
  refine Nat.sInf_le ?_
  exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩, rfl⟩

private lemma minDeg_zero_eq_card {n : ℕ} (H : Finset (Finset (Fin n))) :
    minDeg 0 H = H.card := by
  have hdeg0 : deg H ∅ = H.card := by
    unfold deg
    have : H.filter (fun e => (∅ : Finset (Fin n)) ⊆ e) = H :=
      Finset.filter_true_of_mem (fun e _ => Finset.empty_subset e)
    rw [this]
  have hset : {t : ℕ | ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 0, deg H S = t} =
      {H.card} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Finset.mem_powersetCard,
      Finset.card_eq_zero]
    constructor
    · rintro ⟨S, ⟨_, rfl⟩, rfl⟩
      exact hdeg0
    · rintro rfl
      exact ⟨∅, ⟨Finset.empty_subset _, rfl⟩, hdeg0⟩
  rw [minDeg, hset, csInf_singleton]

private lemma f_d_set_nonempty (k n d : ℕ) (s : ℝ) (hd : d ≤ n) :
    {m : ℕ | ∀ H : Finset (Finset (Fin n)), isKGraph n k H → m ≤ minDeg d H →
      s ≤ nuStar H}.Nonempty := by
  refine ⟨Nat.choose n k + 1, ?_⟩
  intro H hH hm
  have hS_ne : ((Finset.univ : Finset (Fin n)).powersetCard d).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hd
  obtain ⟨S, hS⟩ := hS_ne
  have hS_card : S.card = d := (Finset.mem_powersetCard.mp hS).2
  have h1 : minDeg d H ≤ deg H S := minDeg_le_deg H S hS_card
  have h2 : deg H S ≤ H.card := Finset.card_filter_le _ _
  have h3 : H.card ≤ Nat.choose n k := by
    have hsub : H ⊆ (Finset.univ : Finset (Fin n)).powersetCard k := by
      intro e he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hH e he⟩
    calc H.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard k).card := Finset.card_le_card hsub
      _ = Nat.choose n k := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  omega

private lemma le_f_d_of_exists_lt {k n d : ℕ} {s : ℝ} (hd : d ≤ n)
    (H : Finset (Finset (Fin n))) (hH : isKGraph n k H) (hnu : nuStar H < s) :
    minDeg d H + 1 ≤ f_d k n d s := by
  have hmem := Nat.sInf_mem (f_d_set_nonempty k n d s hd)
  by_contra hlt
  push_neg at hlt
  have hge : f_d k n d s ≤ minDeg d H := Nat.lt_succ_iff.mp hlt
  have := hmem H hH hge
  linarith

-- ============================================================================
-- Proof of claim_1 (Proposition 1.1)
-- ============================================================================

theorem prove_claim_1 : claim_1 := by
  intro k d n hk hd hdk hkn
  refine Nat.sInf_le ?_
  intro H hH hm
  by_contra hnu_lt
  push_neg at hnu_lt
  have hn_pos_nat : 0 < n := by omega
  have hk_pos_nat : 0 < k := by omega
  have hs_pos : 0 < (n : ℝ) / (k : ℝ) := div_pos (by positivity) (by positivity)
  obtain ⟨w, hw01, hwsum, hwcov⟩ := frac_strong_duality_lt (by omega) H hH ((n : ℝ) / k) hs_pos hnu_lt
  -- Choose a set L of d vertices with smallest weights w
  have hexL : ∃ L : Finset (Fin n), L.card = d ∧ ∀ u ∈ L, ∀ v ∉ L, w u ≤ w v := by
    let P : Finset (Fin n) → Prop := fun L => L.card = d
    have hne : ((Finset.univ : Finset (Fin n)).powersetCard d).Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos (by omega)
    obtain ⟨L, hLmem, hLmin⟩ := Finset.exists_min_image _ (fun L => ∑ v ∈ L, w v) hne
    refine ⟨L, (Finset.mem_powersetCard.mp hLmem).2, ?_⟩
    intro u hu v hv
    let L' := insert v (L.erase u)
    have hL'card : L'.card = d := by
      have hv' : v ∉ L.erase u := fun h => hv (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hv', Finset.card_erase_of_mem hu]
      have hLc : L.card = d := (Finset.mem_powersetCard.mp hLmem).2
      omega
    have hL'mem : L' ∈ (Finset.univ : Finset (Fin n)).powersetCard d :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL'card⟩
    have hle := hLmin L' hL'mem
    have hsum1 : ∑ x ∈ L', w x = w v + ∑ x ∈ L.erase u, w x := by
      rw [Finset.sum_insert (fun h => hv (Finset.mem_of_mem_erase h))]
    have hsum2 : ∑ x ∈ L, w x = w u + ∑ x ∈ L.erase u, w x := (Finset.add_sum_erase L w hu).symm
    linarith
  obtain ⟨L, hLcard, hLmin⟩ := hexL
  let w₀ : ℝ := (∑ u ∈ L, w u) / (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hw₀_ge : 0 ≤ w₀ := div_nonneg (Finset.sum_nonneg (fun u _ => (hw01 u).1)) hd_pos.le
  have hw₀_le_outside : ∀ v ∉ L, w₀ ≤ w v := by
    intro v hv
    rw [div_le_iff₀ hd_pos]
    calc ∑ u ∈ L, w u ≤ ∑ _u ∈ L, w v := Finset.sum_le_sum (fun u hu => hLmin u hu v hv)
      _ = (d : ℝ) * w v := by simp [hLcard]
      _ = w v * (d : ℝ) := mul_comm _ _
  have hw₀_lt_invk : w₀ < 1 / (k : ℝ) := by
    have hcomp : (n : ℝ) * w₀ ≤ ∑ v : Fin n, w v := by
      have hsplit : ∑ v : Fin n, w v = (∑ u ∈ L, w u) + ∑ v ∈ Finset.univ \ L, w v := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1
        ext x; simp [or_comm]
      have h1 : ∑ u ∈ L, w u = (d : ℝ) * w₀ := by
        simp only [w₀]; field_simp
      have h2 : ((n - d : ℕ) : ℝ) * w₀ ≤ ∑ v ∈ Finset.univ \ L, w v := by
        calc ((n - d : ℕ) : ℝ) * w₀ = ∑ _v ∈ Finset.univ \ L, w₀ := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ L),
                Finset.card_univ, Fintype.card_fin, hLcard]
          _ ≤ ∑ v ∈ Finset.univ \ L, w v :=
              Finset.sum_le_sum (fun v hv => hw₀_le_outside v (Finset.mem_sdiff.mp hv).2)
      have hnd : (d : ℝ) + ((n - d : ℕ) : ℝ) = (n : ℝ) := by
        rw [Nat.cast_sub (by omega)]; ring
      nlinarith
    have hlt : (n : ℝ) * w₀ < (n : ℝ) / (k : ℝ) := lt_of_le_of_lt hcomp hwsum
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_eq_mul_inv] at hlt
    have := lt_of_mul_lt_mul_left hlt hn_pos.le
    simpa [one_div] using this
  have hden_pos : 0 < 1 - (k : ℝ) * w₀ := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have := (lt_div_iff₀ hk_pos).mp hw₀_lt_invk
    linarith
  -- Construct link (k-d)-graph H' on Fin (n - d) via bijection with (Finset.univ \ L)
  have hcard_compl : Fintype.card {v : Fin n // v ∉ L} = n - d := by
    have h1 : Fintype.card {v : Fin n // v ∉ L} = (Finset.univ \ L).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext v; simp
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ L), Finset.card_univ, Fintype.card_fin, hLcard]
  let eEquiv : Fin (n - d) ≃ {v : Fin n // v ∉ L} :=
    (Fintype.equivFinOfCardEq hcard_compl).symm
  let emb : Fin (n - d) ↪ Fin n :=
    ⟨fun i => (eEquiv i).1, fun i j hij => eEquiv.injective (Subtype.ext hij)⟩
  let H' : Finset (Finset (Fin (n - d))) :=
    ((Finset.univ : Finset (Fin (n - d))).powersetCard (k - d)).filter
      (fun S => S.map emb ∪ L ∈ H)
  have hH'_kg : isKGraph (n - d) (k - d) H' := by
    intro S hS
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
  -- Show deg H L ≤ H'.card
  have hdeg_le : deg H L ≤ H'.card := by
    let φ : Finset (Fin n) → Finset (Fin (n - d)) :=
      fun e => Finset.univ.filter (fun i => emb i ∈ e)
    have hmaps : ∀ e ∈ H.filter (fun e => L ⊆ e), φ e ∈ H' := by
      intro e he
      have heH : e ∈ H := (Finset.mem_filter.mp he).1
      have hLe : L ⊆ e := (Finset.mem_filter.mp he).2
      have hmap_eq : (φ e).map emb = e \ L := by
        ext v
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, φ,
          Finset.mem_sdiff]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨hi, (eEquiv i).2⟩
        · rintro ⟨hve, hvL⟩
          refine ⟨eEquiv.symm ⟨v, hvL⟩, ?_, ?_⟩
          · show (eEquiv (eEquiv.symm ⟨v, hvL⟩)).1 ∈ e
            simp [hve]
          · show (eEquiv (eEquiv.symm ⟨v, hvL⟩)).1 = v
            simp
      have hcard_φ : (φ e).card = k - d := by
        rw [← Finset.card_map emb, hmap_eq, Finset.card_sdiff_of_subset hLe, hH e heH, hLcard]
      have hunion : (φ e).map emb ∪ L = e := by
        rw [hmap_eq, Finset.sdiff_union_of_subset hLe]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_φ⟩, by rwa [hunion]⟩
    have hinj : Set.InjOn φ (H.filter (fun e => L ⊆ e) : Set (Finset (Fin n))) := by
      intro e₁ he₁ e₂ he₂ heq
      have hLe₁ : L ⊆ e₁ := (Finset.mem_filter.mp he₁).2
      have hLe₂ : L ⊆ e₂ := (Finset.mem_filter.mp he₂).2
      have hmap_eq : ∀ e, L ⊆ e → (φ e).map emb ∪ L = e := by
        intro e hLe
        have hm1 : (φ e).map emb = e \ L := by
          ext v
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, φ,
            Finset.mem_sdiff]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact ⟨hi, (eEquiv i).2⟩
          · rintro ⟨hve, hvL⟩
            refine ⟨eEquiv.symm ⟨v, hvL⟩, ?_, ?_⟩
            · show (eEquiv (eEquiv.symm ⟨v, hvL⟩)).1 ∈ e; simp [hve]
            · show (eEquiv (eEquiv.symm ⟨v, hvL⟩)).1 = v; simp
        rw [hm1, Finset.sdiff_union_of_subset hLe]
      rw [← hmap_eq e₁ hLe₁, ← hmap_eq e₂ hLe₂, heq]
    exact Finset.card_le_card_of_injOn φ hmaps hinj
  -- Show nuStar H' < n / k using w'(i) = (w (emb i) - w₀) / (1 - k * w₀)
  let w' : Fin (n - d) → ℝ := fun i => (w (emb i) - w₀) / (1 - (k : ℝ) * w₀)
  have hw'_nonneg : ∀ i, 0 ≤ w' i := fun i =>
    div_nonneg (sub_nonneg.mpr (hw₀_le_outside (emb i) (eEquiv i).2)) hden_pos.le
  have hw'_cov : ∀ S ∈ H', 1 ≤ ∑ i ∈ S, w' i := by
    intro S hS
    have hScard : S.card = k - d := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have hSU : S.map emb ∪ L ∈ H := (Finset.mem_filter.mp hS).2
    have hdisj : Disjoint (S.map emb) L := by
      rw [Finset.disjoint_left]
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
      exact (eEquiv i).2
    have hcov := hwcov (S.map emb ∪ L) hSU
    rw [Finset.sum_union hdisj, Finset.sum_map] at hcov
    have hLsum : ∑ u ∈ L, w u = (d : ℝ) * w₀ := by
      simp only [w₀]; field_simp
    have hsum_w' : ∑ i ∈ S, w' i = ((∑ i ∈ S, w (emb i)) - ((k - d : ℕ) : ℝ) * w₀) / (1 - (k : ℝ) * w₀) := by
      simp only [w', ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hScard]
    rw [hsum_w', one_le_div hden_pos]
    have hkd : ((k - d : ℕ) : ℝ) + (d : ℝ) = (k : ℝ) := by
      rw [Nat.cast_sub (by omega)]; ring
    nlinarith
  have hw'_sum : ∑ i : Fin (n - d), w' i < (n : ℝ) / (k : ℝ) := by
    have hsum_emb : ∑ i : Fin (n - d), w (emb i) = ∑ v ∈ Finset.univ \ L, w v := by
      have hbij : Finset.univ.map emb = Finset.univ \ L := by
        ext v
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_sdiff]
        constructor
        · rintro ⟨i, rfl⟩; exact (eEquiv i).2
        · intro hvL
          exact ⟨eEquiv.symm ⟨v, hvL⟩, by show (eEquiv (eEquiv.symm ⟨v, hvL⟩)).1 = v; simp⟩
      rw [← hbij, Finset.sum_map]
    have hsplit : ∑ v : Fin n, w v = (∑ u ∈ L, w u) + ∑ v ∈ Finset.univ \ L, w v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; ext x; simp [or_comm]
    have hLsum : ∑ u ∈ L, w u = (d : ℝ) * w₀ := by
      simp only [w₀]; field_simp
    have hsum_eq : ∑ i : Fin (n - d), w' i =
        ((∑ v : Fin n, w v) - (n : ℝ) * w₀) / (1 - (k : ℝ) * w₀) := by
      simp only [w', ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hsum_emb]
      congr 1
      have hnd : ((n - d : ℕ) : ℝ) + (d : ℝ) = (n : ℝ) := by
        rw [Nat.cast_sub (by omega)]; ring
      nlinarith
    rw [hsum_eq, div_lt_iff₀ hden_pos]
    have hident : (n : ℝ) / (k : ℝ) * (1 - (k : ℝ) * w₀) = (n : ℝ) / (k : ℝ) - (n : ℝ) * w₀ := by
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  have hnu'_lt : nuStar H' < (n : ℝ) / (k : ℝ) :=
    lt_of_le_of_lt (frac_weak_duality H' w' hw'_nonneg hw'_cov) hw'_sum
  have hf0_ge : H'.card + 1 ≤ f_d (k - d) (n - d) 0 ((n : ℝ) / k) := by
    have := le_f_d_of_exists_lt (Nat.zero_le (n - d)) H' hH'_kg hnu'_lt
    rwa [minDeg_zero_eq_card] at this
  have hmin_le : minDeg d H ≤ deg H L := minDeg_le_deg H L hLcard
  omega

-- ============================================================================
-- Refutation of claim_2 (Theorem 1.2 as printed, at k = 4, d = 0)
-- ============================================================================

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have h40 := h 4 0 (by omega) (by omega) (by omega)
  simp only [Nat.sub_zero, Nat.cast_ofNat] at h40
  have hconst : (1 - ((4 - 1 : ℝ) / 4) ^ 4) = 175 / 256 := by norm_num
  rw [hconst] at h40
  -- For every n ≥ 5, f_d 4 n 0 (n / 4) ≥ choose (n - 1) 4 + 1
  have hlb : ∀ n : ℕ, 5 ≤ n → Nat.choose (n - 1) 4 + 1 ≤ f_d 4 n 0 ((n : ℝ) / 4) := by
    intro n hn
    let v0 : Fin n := ⟨0, by omega⟩
    let H : Finset (Finset (Fin n)) :=
      ((Finset.univ.erase v0).powersetCard 4)
    have hH : isKGraph n 4 H := fun e he => (Finset.mem_powersetCard.mp he).2
    let y : Fin n → ℝ := fun v => if v = v0 then 0 else 1
    have hy0 : ∀ v, 0 ≤ y v := fun v => by simp only [y]; split_ifs <;> norm_num
    have hycov : ∀ e ∈ H, 1 ≤ ∑ v ∈ e, y v := by
      intro e he
      have hsub : e ⊆ Finset.univ.erase v0 := (Finset.mem_powersetCard.mp he).1
      have hcard : e.card = 4 := (Finset.mem_powersetCard.mp he).2
      have hsum : ∑ v ∈ e, y v = (e.card : ℝ) := by
        calc ∑ v ∈ e, y v = ∑ _v ∈ e, (1 : ℝ) := by
              refine Finset.sum_congr rfl (fun v hv => ?_)
              have hne : v ≠ v0 := (Finset.mem_erase.mp (hsub hv)).1
              simp [y, hne]
          _ = (e.card : ℝ) := by simp
      rw [hsum, hcard]
      norm_num
    have hysum : ∑ v : Fin n, y v = ((n - 1 : ℕ) : ℝ) := by
      have h1 : ∑ v : Fin n, y v = ∑ v ∈ Finset.univ.erase v0, (1 : ℝ) := by
        rw [← Finset.add_sum_erase _ y (Finset.mem_univ v0)]
        simp only [y, ite_true, zero_add]
        refine Finset.sum_congr rfl (fun v hv => ?_)
        simp [(Finset.mem_erase.mp hv).1]
      rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v0),
        Finset.card_univ, Fintype.card_fin]
      simp
    -- Actually nuStar H ≤ (n - 1) / 4 using y v = 1/4 for v ≠ v0
    let y4 : Fin n → ℝ := fun v => if v = v0 then 0 else (1 : ℝ) / 4
    have hy4_0 : ∀ v, 0 ≤ y4 v := fun v => by simp only [y4]; split_ifs <;> norm_num
    have hy4_cov : ∀ e ∈ H, 1 ≤ ∑ v ∈ e, y4 v := by
      intro e he
      have hsub : e ⊆ Finset.univ.erase v0 := (Finset.mem_powersetCard.mp he).1
      have hcard : e.card = 4 := (Finset.mem_powersetCard.mp he).2
      have hsum : ∑ v ∈ e, y4 v = (e.card : ℝ) * ((1 : ℝ) / 4) := by
        calc ∑ v ∈ e, y4 v = ∑ _v ∈ e, ((1 : ℝ) / 4) := by
              refine Finset.sum_congr rfl (fun v hv => ?_)
              have hne : v ≠ v0 := (Finset.mem_erase.mp (hsub hv)).1
              simp [y4, hne]
          _ = (e.card : ℝ) * ((1 : ℝ) / 4) := by simp
      rw [hsum, hcard]
      norm_num
    have hy4_sum : ∑ v : Fin n, y4 v = ((n - 1 : ℕ) : ℝ) / 4 := by
      have h1 : ∑ v : Fin n, y4 v = ∑ v ∈ Finset.univ.erase v0, ((1 : ℝ) / 4) := by
        rw [← Finset.add_sum_erase _ y4 (Finset.mem_univ v0)]
        simp only [y4, ite_true, zero_add]
        refine Finset.sum_congr rfl (fun v hv => ?_)
        simp [(Finset.mem_erase.mp hv).1]
      rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v0),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hnu : nuStar H < (n : ℝ) / 4 := by
      have hle := frac_weak_duality H y4 hy4_0 hy4_cov
      rw [hy4_sum, Nat.cast_sub (by omega)] at hle
      linarith
    have hcardH : H.card = Nat.choose (n - 1) 4 := by
      simp only [H, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v0),
        Finset.card_univ, Fintype.card_fin]
    have := le_f_d_of_exists_lt (Nat.zero_le n) H hH hnu
    rwa [minDeg_zero_eq_card, hcardH] at this
  -- For n ≥ 20, ratio is ≥ (256/175) * (n - 4) / n ≥ 1.1 > 1, contradicting Tendsto ... (nhds 1)
  have hev : ∀ᶠ n : ℕ in atTop,
      (11 / 10 : ℝ) ≤ (f_d 4 n 0 ((n : ℝ) / 4) : ℝ) / ((175 / 256 : ℝ) * (Nat.choose n 4 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 20] with n hn
    have h1 : (Nat.choose (n - 1) 4 : ℝ) ≤ (f_d 4 n 0 ((n : ℝ) / 4) : ℝ) := by
      have := hlb n (by omega)
      exact_mod_cast (by omega : Nat.choose (n - 1) 4 ≤ f_d 4 n 0 ((n : ℝ) / 4))
    have hch_pos : (0 : ℝ) < (Nat.choose n 4 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 4 ≤ n)
    have hch_rel : (n : ℝ) * (Nat.choose (n - 1) 4 : ℝ) = ((n - 4 : ℕ) : ℝ) * (Nat.choose n 4 : ℝ) := by
      have hnat : n * Nat.choose (n - 1) 4 = (n - 4) * Nat.choose n 4 := by
        have hfac1 : Nat.choose (n - 1) 4 * Nat.factorial 4 * (n - 5).factorial = (n - 1).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (by omega : 4 ≤ n - 1)
          have hsub : n - 1 - 4 = n - 5 := by omega
          rwa [hsub] at this
        have hfac2 : Nat.choose n 4 * Nat.factorial 4 * (n - 4).factorial = n.factorial :=
          Nat.choose_mul_factorial_mul_factorial (by omega : 4 ≤ n)
        have hfn : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
        have hfn4 : (n - 4) * (n - 5).factorial = (n - 4).factorial := by
          have := Nat.mul_factorial_pred (by omega : n - 4 ≠ 0)
          have hsub : n - 4 - 1 = n - 5 := by omega
          rwa [hsub] at this
        have hpos : 0 < Nat.factorial 4 * (n - 5).factorial := by positivity
        have heq : (n * Nat.choose (n - 1) 4) * (Nat.factorial 4 * (n - 5).factorial) =
            ((n - 4) * Nat.choose n 4) * (Nat.factorial 4 * (n - 5).factorial) := by
          calc (n * Nat.choose (n - 1) 4) * (Nat.factorial 4 * (n - 5).factorial)
              = n * (Nat.choose (n - 1) 4 * Nat.factorial 4 * (n - 5).factorial) := by ring
            _ = n * (n - 1).factorial := by rw [hfac1]
            _ = n.factorial := hfn
            _ = Nat.choose n 4 * Nat.factorial 4 * (n - 4).factorial := hfac2.symm
            _ = Nat.choose n 4 * Nat.factorial 4 * ((n - 4) * (n - 5).factorial) := by rw [← hfn4]
            _ = ((n - 4) * Nat.choose n 4) * (Nat.factorial 4 * (n - 5).factorial) := by ring
        exact Nat.eq_of_mul_eq_mul_right hpos heq
      exact_mod_cast hnat
    have hden_pos : (0 : ℝ) < (175 / 256 : ℝ) * (Nat.choose n 4 : ℝ) := by positivity
    rw [le_div_iff₀ hden_pos]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hrat : ((n - 4 : ℕ) : ℝ) / (n : ℝ) * (Nat.choose n 4 : ℝ) = (Nat.choose (n - 1) 4 : ℝ) := by
      field_simp
      linarith [hch_rel]
    have h20 : (4 : ℝ) / 5 ≤ ((n - 4 : ℕ) : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hn_pos, Nat.cast_sub (by omega), Nat.cast_ofNat]
      have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h3 : (4 : ℝ) / 5 * (Nat.choose n 4 : ℝ) ≤ (Nat.choose (n - 1) 4 : ℝ) := by
      rw [← hrat]
      exact mul_le_mul_of_nonneg_right h20 hch_pos.le
    nlinarith
  have hlim_ge : (11 / 10 : ℝ) ≤ 1 := ge_of_tendsto h40 hev
  norm_num at hlim_ge

-- ============================================================================
-- Proof of claim_3 (Proposition 2.1)
-- ============================================================================

private lemma Q_val_const_eq_of_ne (l : ℕ) (x : ℝ) (t : Fin l)
    (hden : 1 - (t.val : ℝ) * x ≠ 0) :
    Q_val l (fun _ => x) t = ((1 - ((t.val : ℝ) + 1) * x) / (1 - (t.val : ℝ) * x)) ^ (l - t.val) := by
  unfold Q_val
  have hsum_card : (Finset.univ.filter (fun j : Fin l => j.val < t.val)).card = t.val := by
    have hbij : Finset.univ.filter (fun j : Fin l => j.val < t.val) =
        (Finset.range t.val).attach.map
          ⟨fun a => ⟨a.1, lt_trans (Finset.mem_range.mp a.2) t.2⟩,
           fun a b h => Subtype.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Function.Embedding.coeFn_mk]
      constructor
      · intro hj
        exact ⟨⟨j.val, Finset.mem_range.mpr hj⟩, by ext; rfl⟩
      · rintro ⟨⟨a, ha⟩, rfl⟩
        exact Finset.mem_range.mp ha
    rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hprod_card : (Finset.univ.filter (fun i : Fin l => t.val ≤ i.val)).card = l - t.val := by
    have h1 : (Finset.univ.filter (fun i : Fin l => t.val ≤ i.val)).card +
        (Finset.univ.filter (fun j : Fin l => j.val < t.val)).card = l := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin l))) (p := fun i : Fin l => t.val ≤ i.val)
      have hneg : Finset.univ.filter (fun i : Fin l => ¬ t.val ≤ i.val) =
          Finset.univ.filter (fun j : Fin l => j.val < t.val) := by
        ext j; simp [not_le]
      rw [hneg, Finset.card_univ, Fintype.card_fin] at hpart
      exact hpart
    omega
  simp only [Finset.sum_const, hsum_card, nsmul_eq_mul, Finset.prod_const, hprod_card]
  congr 1
  have hden' : 1 - x * (t.val : ℝ) ≠ 0 := by rwa [mul_comm]
  field_simp [hden, hden']
  ring

theorem prove_claim_3 : claim_3 := by
  intro l hl x hx0 hxle
  have hQ0 : Q_val l (fun _ => x) ⟨0, by omega⟩ = (1 - x) ^ l := by
    have h := Q_val_const_eq_of_ne l x ⟨0, by omega⟩ (by norm_num)
    simpa using h
  refine ⟨?_, hQ0⟩
  apply le_antisymm
  · exact Finset.inf'_le _ (Finset.mem_univ _)
  · refine Finset.le_inf' _ _ (fun t _ => ?_)
    rw [hQ0]
    have htx_lt : (t.val : ℝ) * x < 1 := by
      have ht_le : (t.val : ℝ) < (l : ℝ) := by exact_mod_cast t.2
      have hx1 : x * ((l : ℝ) + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hxle
      nlinarith
    have ht1x_lt : ((t.val : ℝ) + 1) * x < 1 := by
      have ht_le : (t.val : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast t.2
      have hx1 : x * ((l : ℝ) + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hxle
      nlinarith
    have h1x_pos : 0 < 1 - x := by
      have hx1 : x * ((l : ℝ) + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hxle
      have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      nlinarith
    have hden1 : 0 < 1 - (t.val : ℝ) * x := by linarith
    have hden2 : 0 < 1 - ((t.val : ℝ) + 1) * x := by linarith
    rw [Q_val_const_eq_of_ne l x t (ne_of_gt hden1)]
    -- Use weighted AM-GM on 1 (weight t/l) and (1 - t*x)/(1 - (t+1)*x) (weight (l-t)/l)
    let a : ℝ := (1 - (t.val : ℝ) * x) / (1 - ((t.val : ℝ) + 1) * x)
    have ha_pos : 0 < a := div_pos hden1 hden2
    have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
    let w1 : ℝ := (t.val : ℝ) / (l : ℝ)
    let w2 : ℝ := ((l - t.val : ℕ) : ℝ) / (l : ℝ)
    have hw1 : 0 ≤ w1 := div_nonneg (Nat.cast_nonneg _) hl_pos.le
    have hw2 : 0 ≤ w2 := div_nonneg (Nat.cast_nonneg _) hl_pos.le
    have hwsum : w1 + w2 = 1 := by
      simp only [w1, w2]
      rw [← add_div, Nat.cast_sub (le_of_lt t.2)]
      field_simp
      ring
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 zero_le_one ha_pos.le hwsum
    rw [Real.one_rpow, one_mul, mul_one] at hamgm
    -- Raise hamgm to the l-th power
    have hpow : a ^ (l - t.val) ≤ (w1 + w2 * a) ^ l := by
      have h1 : (a ^ w2) ^ l ≤ (w1 + w2 * a) ^ l :=
        pow_le_pow_left₀ (Real.rpow_nonneg ha_pos.le w2) hamgm l
      have h2 : (a ^ w2) ^ l = a ^ (l - t.val) := by
        rw [← Real.rpow_natCast (a ^ w2) l, ← Real.rpow_mul ha_pos.le]
        have heq : w2 * (l : ℝ) = ((l - t.val : ℕ) : ℝ) := by
          simp only [w2]
          exact div_mul_cancel₀ _ (ne_of_gt hl_pos)
        rw [heq, Real.rpow_natCast]
      rwa [h2] at h1
    -- Show w1 + w2 * a ≤ 1 / (1 - x)
    have hrhs : w1 + w2 * a ≤ 1 / (1 - x) := by
      have hsub : ((l - t.val : ℕ) : ℝ) = (l : ℝ) - (t.val : ℝ) := Nat.cast_sub (le_of_lt t.2)
      have hx1 : x * ((l : ℝ) + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hxle
      have hstep : ((1 - (t.val : ℝ) * x) * ((l : ℝ) - (t.val : ℝ))) /
          (1 - ((t.val : ℝ) + 1) * x) + (t.val : ℝ) ≤ (l : ℝ) / (1 - x) := by
        rw [div_add' _ _ _ (ne_of_gt hden2), div_le_div_iff₀ hden2 h1x_pos]
        have hident : ((1 - (t.val : ℝ) * x) * ((l : ℝ) - (t.val : ℝ)) +
            (t.val : ℝ) * (1 - ((t.val : ℝ) + 1) * x)) * (1 - x) -
            (l : ℝ) * (1 - ((t.val : ℝ) + 1) * x) =
            (t.val : ℝ) * x * (x * ((l : ℝ) + 1) - 1) := by ring
        have hnonpos : (t.val : ℝ) * x * (x * ((l : ℝ) + 1) - 1) ≤ 0 := by
          have htx0 : 0 ≤ (t.val : ℝ) * x := mul_nonneg (Nat.cast_nonneg _) hx0.le
          nlinarith
        linarith
      have heq2 : w1 + w2 * a = (((1 - (t.val : ℝ) * x) * ((l : ℝ) - (t.val : ℝ))) /
          (1 - ((t.val : ℝ) + 1) * x) + (t.val : ℝ)) / (l : ℝ) := by
        simp only [w1, w2, a, hsub]
        field_simp
        ring
      rw [heq2, div_le_iff₀ hl_pos]
      calc ((1 - (t.val : ℝ) * x) * ((l : ℝ) - (t.val : ℝ))) /
            (1 - ((t.val : ℝ) + 1) * x) + (t.val : ℝ)
          ≤ (l : ℝ) / (1 - x) := hstep
        _ = 1 / (1 - x) * (l : ℝ) := by ring
    have hpow2 : a ^ (l - t.val) ≤ (1 / (1 - x)) ^ l := by
      refine le_trans hpow (pow_le_pow_left₀ ?_ hrhs l)
      exact add_nonneg hw1 (mul_nonneg hw2 ha_pos.le)
    -- Invert both sides: (1 - x)^l ≤ (a⁻¹)^(l - t)
    have hinv : a⁻¹ = (1 - ((t.val : ℝ) + 1) * x) / (1 - (t.val : ℝ) * x) := by
      simp only [a, inv_div]
    rw [← hinv, inv_pow]
    have h1x_pow : (1 - x) ^ l = ((1 / (1 - x)) ^ l)⁻¹ := by
      rw [one_div, inv_pow, inv_inv]
    rw [h1x_pow]
    exact inv_anti₀ (pow_pos ha_pos _) hpow2

-- ============================================================================
-- Proof of claim_4 (Theorem 2.1)
-- ============================================================================

private lemma tendsto_const_div_nat (c : ℝ) :
    Tendsto (fun m : ℕ => c / (m : ℝ)) atTop (nhds 0) := by
  simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private lemma choose_ratio_tendsto (l : ℕ) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun m : ℕ => (Nat.choose (m - (Nat.ceil (x * (m : ℝ)) - 1)) l : ℝ) /
      (Nat.choose m l : ℝ)) atTop (nhds ((1 - x) ^ l)) := by
  have hlim_r : Tendsto (fun m : ℕ => ((Nat.ceil (x * (m : ℝ)) - 1 : ℕ) : ℝ) / (m : ℝ))
      atTop (nhds x) := by
    have hlo : Tendsto (fun m : ℕ => x - 1 / (m : ℝ)) atTop (nhds x) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hceil_pos : 1 ≤ Nat.ceil (x * (m : ℝ)) := by
        rw [Nat.one_le_iff_ne_zero]
        intro h0
        have := Nat.ceil_eq_zero.mp h0
        have : 0 < x * (m : ℝ) := mul_pos hx0 hm_pos
        linarith
      have hle : x * (m : ℝ) ≤ (Nat.ceil (x * (m : ℝ)) : ℝ) := Nat.le_ceil _
      rw [Nat.cast_sub hceil_pos, Nat.cast_one, sub_div]
      have hxle' : x ≤ (Nat.ceil (x * (m : ℝ)) : ℝ) / (m : ℝ) := (le_div_iff₀ hm_pos).mpr hle
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hceil_pos : 1 ≤ Nat.ceil (x * (m : ℝ)) := by
        rw [Nat.one_le_iff_ne_zero]
        intro h0
        have := Nat.ceil_eq_zero.mp h0
        have : 0 < x * (m : ℝ) := mul_pos hx0 hm_pos
        linarith
      have hlt : ((Nat.ceil (x * (m : ℝ)) - 1 : ℕ) : ℝ) < x * (m : ℝ) := by
        rw [Nat.cast_sub hceil_pos, Nat.cast_one]
        have := Nat.ceil_lt_add_one (mul_nonneg hx0.le hm_pos.le)
        linarith
      rw [div_le_iff₀ hm_pos]
      exact hlt.le
  have hterm : ∀ i : ℕ,
      Tendsto (fun m : ℕ => ((m : ℝ) - ((Nat.ceil (x * (m : ℝ)) - 1 : ℕ) : ℝ) - (i : ℝ)) /
        ((m : ℝ) - (i : ℝ))) atTop (nhds (1 - x)) := by
    intro i
    have hnum : Tendsto (fun m : ℕ => 1 - ((Nat.ceil (x * (m : ℝ)) - 1 : ℕ) : ℝ) / (m : ℝ) -
        (i : ℝ) / (m : ℝ)) atTop (nhds (1 - x)) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_r).sub (tendsto_const_div_nat (i : ℝ))
      simpa using this
    have hden : Tendsto (fun m : ℕ => 1 - (i : ℝ) / (m : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_nat (i : ℝ))
    have hdiv : Tendsto (fun m : ℕ =>
        (1 - ((Nat.ceil (x * (m : ℝ)) - 1 : ℕ) : ℝ) / (m : ℝ) - (i : ℝ) / (m : ℝ)) /
        (1 - (i : ℝ) / (m : ℝ))) atTop (nhds (1 - x)) := by
      simpa [Pi.div_def] using hnum.div hden one_ne_zero
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (i + 1)] with m hm
    have hm_pos_nat : 0 < m := by omega
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hmi : (m : ℝ) - (i : ℝ) ≠ 0 := by
      have : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    field_simp
  have hprod : Tendsto (fun m : ℕ => ∏ i ∈ Finset.range l,
      (((m : ℝ) - ((Nat.ceil (x * (m : ℝ)) - 1 : ℕ) : ℝ) - (i : ℝ)) /
        ((m : ℝ) - (i : ℝ)))) atTop (nhds ((1 - x) ^ l)) := by
    induction l with
    | zero => simp [tendsto_const_nhds]
    | succ k ih =>
      simp_rw [Finset.prod_range_succ, pow_succ]
      exact ih.mul (hterm k)
  refine hprod.congr' ?_
  let M₀ : ℕ := Nat.ceil (((l : ℝ) + 2) / (1 - x)) + l + 2
  filter_upwards [Filter.eventually_ge_atTop M₀] with m hm
  have hm_ge : l ≤ m := by omega
  have h1x_pos : 0 < 1 - x := by linarith
  have h4 : (Nat.ceil (x * (m : ℝ)) - 1 : ℕ) + l ≤ m := by
    have hceil_lt : (Nat.ceil (x * (m : ℝ)) : ℝ) < x * (m : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hx0.le (Nat.cast_nonneg m))
    have hM : ((l : ℝ) + 2) / (1 - x) ≤ (m : ℝ) := by
      have h1 : ((l : ℝ) + 2) / (1 - x) ≤ (Nat.ceil (((l : ℝ) + 2) / (1 - x)) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (((l : ℝ) + 2) / (1 - x)) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (((l : ℝ) + 2) / (1 - x)) ≤ m)
      linarith
    have h3 : (l : ℝ) + 2 ≤ (1 - x) * (m : ℝ) := by
      have := (div_le_iff₀ h1x_pos).mp hM
      linarith
    have hr_le : ((Nat.ceil (x * (m : ℝ)) - 1 : ℕ) : ℝ) ≤ (Nat.ceil (x * (m : ℝ)) : ℝ) := by
      exact_mod_cast Nat.sub_le _ _
    have : ((Nat.ceil (x * (m : ℝ)) - 1 : ℕ) : ℝ) + (l : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hmr_ge : l ≤ m - (Nat.ceil (x * (m : ℝ)) - 1) := by omega
  have hr_le_m : Nat.ceil (x * (m : ℝ)) - 1 ≤ m := by omega
  have hdesc1 : (Nat.choose (m - (Nat.ceil (x * (m : ℝ)) - 1)) l : ℝ) * (l.factorial : ℝ) =
      ∏ i ∈ Finset.range l, ((m : ℝ) - ((Nat.ceil (x * (m : ℝ)) - 1 : ℕ) : ℝ) - (i : ℝ)) := by
    have hnat : Nat.choose (m - (Nat.ceil (x * (m : ℝ)) - 1)) l * l.factorial =
        ∏ i ∈ Finset.range l, ((m - (Nat.ceil (x * (m : ℝ)) - 1)) - i) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have hcast : ((Nat.choose (m - (Nat.ceil (x * (m : ℝ)) - 1)) l * l.factorial : ℕ) : ℝ) =
        ((∏ i ∈ Finset.range l, ((m - (Nat.ceil (x * (m : ℝ)) - 1)) - i) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_prod] at hcast
    rw [hcast]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hil : i < l := Finset.mem_range.mp hi
    rw [Nat.cast_sub (by omega), Nat.cast_sub hr_le_m]
  have hdesc2 : (Nat.choose m l : ℝ) * (l.factorial : ℝ) =
      ∏ i ∈ Finset.range l, ((m : ℝ) - (i : ℝ)) := by
    have hnat : Nat.choose m l * l.factorial = ∏ i ∈ Finset.range l, (m - i) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have hcast : ((Nat.choose m l * l.factorial : ℕ) : ℝ) =
        ((∏ i ∈ Finset.range l, (m - i) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_prod] at hcast
    rw [hcast]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hil : i < l := Finset.mem_range.mp hi
    rw [Nat.cast_sub (by omega)]
  have hfac_ne : (l.factorial : ℝ) ≠ 0 := by positivity
  have hch_ne : (Nat.choose m l : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hm_ge).ne'
  rw [Finset.prod_div_distrib, ← hdesc1, ← hdesc2]
  field_simp

private lemma pow_div_fac_choose_tendsto (l : ℕ) :
    Tendsto (fun m : ℕ => (m : ℝ) ^ l / ((l.factorial : ℝ) * (Nat.choose m l : ℝ)))
      atTop (nhds 1) := by
  have hterm : ∀ i : ℕ, Tendsto (fun m : ℕ => (m : ℝ) / ((m : ℝ) - (i : ℝ))) atTop (nhds 1) := by
    intro i
    have hden : Tendsto (fun m : ℕ => 1 - (i : ℝ) / (m : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_nat (i : ℝ))
    have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / (1 - (i : ℝ) / (m : ℝ))) atTop (nhds 1) := by
      simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (i + 1)] with m hm
    have hm_pos_nat : 0 < m := by omega
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hmi : (m : ℝ) - (i : ℝ) ≠ 0 := by
      have : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    field_simp
  have hprod : Tendsto (fun m : ℕ => ∏ i ∈ Finset.range l, ((m : ℝ) / ((m : ℝ) - (i : ℝ))))
      atTop (nhds 1) := by
    induction l with
    | zero => simp [tendsto_const_nhds]
    | succ k ih =>
      simp_rw [Finset.prod_range_succ]
      simpa using ih.mul (hterm k)
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop l] with m hm
  have hdesc : (Nat.choose m l : ℝ) * (l.factorial : ℝ) =
      ∏ i ∈ Finset.range l, ((m : ℝ) - (i : ℝ)) := by
    have hnat : Nat.choose m l * l.factorial = ∏ i ∈ Finset.range l, (m - i) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have hcast : ((Nat.choose m l * l.factorial : ℕ) : ℝ) =
        ((∏ i ∈ Finset.range l, (m - i) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_prod] at hcast
    rw [hcast]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hil : i < l := Finset.mem_range.mp hi
    rw [Nat.cast_sub (by omega)]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, ← hdesc, mul_comm]

private lemma card_noninj_tuples_le (l m : ℕ) (hl : 1 ≤ l) :
    (Finset.univ.filter (fun ω : Fin l → Fin m => ¬ Function.Injective ω)).card ≤
      l ^ 2 * m ^ (l - 1) := by
  let pairs : Finset (Fin l × Fin l) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hsub : Finset.univ.filter (fun ω : Fin l → Fin m => ¬ Function.Injective ω) ⊆
      pairs.biUnion (fun p => Finset.univ.filter (fun ω : Fin l → Fin m => ω p.1 = ω p.2)) := by
    intro ω hω
    have hnot : ¬ Function.Injective ω := (Finset.mem_filter.mp hω).2
    unfold Function.Injective at hnot
    push_neg at hnot
    obtain ⟨i, j, hij, hne⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  have hpair_card : ∀ p ∈ pairs,
      (Finset.univ.filter (fun ω : Fin l → Fin m => ω p.1 = ω p.2)).card ≤ m ^ (l - 1) := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    let φ : (Fin l → Fin m) → ({k : Fin l // k ≠ p.2} → Fin m) := fun ω k => ω k.1
    have hinj : Set.InjOn φ
        (Finset.univ.filter (fun ω : Fin l → Fin m => ω p.1 = ω p.2) : Set (Fin l → Fin m)) := by
      intro ω₁ h₁ ω₂ h₂ heq
      have h1 : ω₁ p.1 = ω₁ p.2 := (Finset.mem_filter.mp h₁).2
      have h2 : ω₂ p.1 = ω₂ p.2 := (Finset.mem_filter.mp h₂).2
      funext k
      by_cases hk : k = p.2
      · subst hk
        have hp1 : ω₁ p.1 = ω₂ p.1 := congrFun heq ⟨p.1, hne⟩
        rw [← h1, ← h2, hp1]
      · exact congrFun heq ⟨k, hk⟩
    have hcard_dom : Fintype.card ({k : Fin l // k ≠ p.2} → Fin m) = m ^ (l - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      have hc : Fintype.card {k : Fin l // k ≠ p.2} = l - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [hc]
    calc (Finset.univ.filter (fun ω : Fin l → Fin m => ω p.1 = ω p.2)).card
        ≤ (Finset.univ : Finset ({k : Fin l // k ≠ p.2} → Fin m)).card :=
          Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_univ _) hinj
      _ = m ^ (l - 1) := by rw [Finset.card_univ, hcard_dom]
  calc (Finset.univ.filter (fun ω : Fin l → Fin m => ¬ Function.Injective ω)).card
      ≤ (pairs.biUnion (fun p => Finset.univ.filter (fun ω : Fin l → Fin m => ω p.1 = ω p.2))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ pairs, (Finset.univ.filter (fun ω : Fin l → Fin m => ω p.1 = ω p.2)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ pairs, m ^ (l - 1) := Finset.sum_le_sum hpair_card
    _ = pairs.card * m ^ (l - 1) := by simp
    _ ≤ l ^ 2 * m ^ (l - 1) := by
        refine Nat.mul_le_mul_right _ ?_
        calc pairs.card ≤ (Finset.univ : Finset (Fin l × Fin l)).card := Finset.card_filter_le _ _
          _ = l ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]

private lemma card_inj_tuples_in_compl_le {l m : ℕ}
    (H : Finset (Finset (Fin m))) (hH : isKGraph m l H) (w' : Fin m → ℝ)
    (hwcov : ∀ e ∈ H, 1 ≤ ∑ v ∈ e, w' v) :
    (Finset.univ.filter (fun ω : Fin l → Fin m =>
      Function.Injective ω ∧ ∑ i : Fin l, w' (ω i) < 1)).card ≤
      l.factorial * (Nat.choose m l - H.card) := by
  let S : Finset (Fin l → Fin m) :=
    Finset.univ.filter (fun ω => Function.Injective ω ∧ ∑ i : Fin l, w' (ω i) < 1)
  let T : Finset (Finset (Fin m)) :=
    ((Finset.univ : Finset (Fin m)).powersetCard l) \ H
  have hmaps : ∀ ω ∈ S, Finset.univ.image ω ∈ T := by
    intro ω hω
    have h1 := (Finset.mem_filter.mp hω).2
    have hcard : (Finset.univ.image ω).card = l := by
      rw [Finset.card_image_of_injective _ h1.1, Finset.card_univ, Fintype.card_fin]
    have hnotH : Finset.univ.image ω ∉ H := by
      intro hin
      have hge := hwcov (Finset.univ.image ω) hin
      rw [Finset.sum_image (fun a _ b _ hab => h1.1 hab)] at hge
      linarith [h1.2]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, hnotH⟩
  have hfiber : ∀ e ∈ T,
      (S.filter (fun ω => Finset.univ.image ω = e)).card ≤ l.factorial := by
    intro e he
    have hecard : e.card = l := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2
    have hcard_e : Fintype.card {v : Fin m // v ∈ e} = l := by
      rw [Fintype.card_coe, hecard]
    let eFin : {v : Fin m // v ∈ e} ≃ Fin l := Fintype.equivFinOfCardEq hcard_e
    let F := S.filter (fun ω => Finset.univ.image ω = e)
    let ψ : {ω // ω ∈ F} → Equiv.Perm (Fin l) := fun ω =>
      let hmem := Finset.mem_filter.mp ω.2
      let hinj : Function.Injective ω.1 := (Finset.mem_filter.mp hmem.1).2.1
      let himg : Finset.univ.image ω.1 = e := hmem.2
      let g : Fin l → Fin l := fun i =>
        eFin ⟨ω.1 i, by rw [← himg]; exact Finset.mem_image_of_mem ω.1 (Finset.mem_univ i)⟩
      have hginj : Function.Injective g := fun i j hij =>
        hinj (congrArg Subtype.val (eFin.injective hij))
      Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
    have hψ_inj : Function.Injective ψ := by
      intro a b hab
      apply Subtype.ext
      funext i
      have hgi : ψ a i = ψ b i := congrArg (fun p => p i) hab
      exact congrArg Subtype.val (eFin.injective hgi)
    calc F.card = F.attach.card := (Finset.card_attach).symm
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin l))).card :=
          Finset.card_le_card_of_injOn ψ (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => hψ_inj h)
      _ = l.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hTcard : T.card = Nat.choose m l - H.card := by
    have hsub : H ⊆ (Finset.univ : Finset (Fin m)).powersetCard l := by
      intro e he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hH e he⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc S.card = ∑ e ∈ T, (S.filter (fun ω => Finset.univ.image ω = e)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _e ∈ T, l.factorial := Finset.sum_le_sum hfiber
    _ = T.card * l.factorial := by simp
    _ = l.factorial * (Nat.choose m l - H.card) := by rw [hTcard, mul_comm]

private lemma uniform_pi_prob_toReal (l m : ℕ) (hm : 1 ≤ m)
    (S : Finset (Fin l → Fin m)) :
    let μ₀ : Measure (Fin m) := ((m : ENNReal)⁻¹) • Measure.count
    let P : Measure (Fin l → Fin m) := Measure.pi (fun _ : Fin l => μ₀)
    (P (S : Set (Fin l → Fin m))).toReal = (S.card : ℝ) / (m : ℝ) ^ l := by
  intro μ₀ P
  have hm_ne0 : (m : ENNReal) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hm_ne_top : (m : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top m
  haveI hμ₀_prob : IsProbabilityMeasure μ₀ := by
    constructor
    simp only [μ₀, Measure.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel hm_ne0 hm_ne_top
  have hsingle : ∀ ω : Fin l → Fin m, P ({ω} : Set (Fin l → Fin m)) = ((m : ENNReal)⁻¹) ^ l := by
    intro ω
    have hpi : ({ω} : Set (Fin l → Fin m)) = Set.univ.pi (fun i => ({ω i} : Set (Fin m))) := by
      ext f
      simp [funext_iff]
    rw [hpi, Measure.pi_pi]
    have hμ : ∀ i : Fin l, μ₀ ({ω i} : Set (Fin m)) = (m : ENNReal)⁻¹ := by
      intro i
      simp [μ₀]
    simp [hμ]
  have hP_S : P (S : Set (Fin l → Fin m)) = (S.card : ENNReal) * ((m : ENNReal)⁻¹) ^ l := by
    have hEq : (S : Set (Fin l → Fin m)) = ⋃ ω ∈ S, ({ω} : Set (Fin l → Fin m)) := by
      ext ω; simp
    rw [hEq, measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
      (fun _ _ => MeasurableSet.singleton _)]
    simp [hsingle]
  rw [hP_S, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_pow, div_eq_mul_inv]

theorem prove_claim_4 : claim_4 := by
  intro l hl x hx0 hxle hsam
  have hQmin : Finset.inf' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (Q_val l (fun _ => x)) =
      (1 - x) ^ l := by
    have h3 := prove_claim_3 l (by omega) x hx0 hxle
    rw [h3.1, h3.2]
  have hsam_eq : samuelsInf l (fun _ => x) = (1 - x) ^ l := hsam.trans hQmin
  have hx1 : x < 1 := by
    have h1 : x * ((l : ℝ) + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hxle
    have hl3 : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    nlinarith
  have hc_pos : 0 < 1 - (1 - x) ^ l := by
    have h1x_pos : 0 < 1 - x := by linarith
    have h1x_lt : 1 - x < 1 := by linarith
    have hpow_lt : (1 - x) ^ l < 1 := pow_lt_one₀ h1x_pos.le h1x_lt (by omega)
    linarith
  -- Lower bound sequence tending to 1
  have hlo_lim : Tendsto (fun m : ℕ =>
      (1 - (Nat.choose (m - (Nat.ceil (x * (m : ℝ)) - 1)) l : ℝ) / (Nat.choose m l : ℝ)) /
        (1 - (1 - x) ^ l)) atTop (nhds 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (choose_ratio_tendsto l x hx0 hx1)
    have h2 := h1.div_const (1 - (1 - x) ^ l)
    simpa [div_self (ne_of_gt hc_pos)] using h2
  -- Upper bound sequence tending to 1
  have hhi_lim : Tendsto (fun m : ℕ =>
      (1 - (1 - x) ^ l * ((m : ℝ) ^ l / ((l.factorial : ℝ) * (Nat.choose m l : ℝ))) +
        ((l : ℝ) ^ 2 / (m : ℝ)) * ((m : ℝ) ^ l / ((l.factorial : ℝ) * (Nat.choose m l : ℝ))) +
        1 / (Nat.choose m l : ℝ)) / (1 - (1 - x) ^ l)) atTop (nhds 1) := by
    have hfac := pow_div_fac_choose_tendsto l
    have ht1 : Tendsto (fun m : ℕ => (1 - x) ^ l *
        ((m : ℝ) ^ l / ((l.factorial : ℝ) * (Nat.choose m l : ℝ)))) atTop (nhds ((1 - x) ^ l)) := by
      simpa using (tendsto_const_nhds (x := (1 - x) ^ l)).mul hfac
    have ht2 : Tendsto (fun m : ℕ => ((l : ℝ) ^ 2 / (m : ℝ)) *
        ((m : ℝ) ^ l / ((l.factorial : ℝ) * (Nat.choose m l : ℝ)))) atTop (nhds 0) := by
      simpa using (tendsto_const_div_nat ((l : ℝ) ^ 2)).mul hfac
    have ht3 : Tendsto (fun m : ℕ => (1 : ℝ) / (Nat.choose m l : ℝ)) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_div_nat 1) ?_ ?_
      · exact Eventually.of_forall (fun m => by positivity)
      · filter_upwards [Filter.eventually_ge_atTop (l + 1)] with m hm
        have hm_pos_nat : 0 < m := by omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hch_ge : m ≤ Nat.choose m l := by
          have hind : ∀ k : ℕ, l + 1 + k ≤ Nat.choose (l + 1 + k) l := by
            intro k
            induction k with
            | zero =>
              simp [Nat.choose_succ_self_right]
            | succ k ih =>
              have heq : l + 1 + (k + 1) = (l + 1 + k) + 1 := by omega
              rw [heq]
              have hrec : Nat.choose ((l + 1 + k) + 1) l =
                  Nat.choose (l + 1 + k) (l - 1) + Nat.choose (l + 1 + k) l := by
                have hl1 : (l - 1).succ = l := by omega
                conv_lhs => rw [← hl1]
                rw [Nat.choose_succ_succ, hl1]
              have hpos : 1 ≤ Nat.choose (l + 1 + k) (l - 1) :=
                Nat.choose_pos (by omega)
              omega
          have hsub : m = l + 1 + (m - (l + 1)) := by omega
          rw [hsub]
          exact hind (m - (l + 1))
        have hch_ge_r : (m : ℝ) ≤ (Nat.choose m l : ℝ) := by exact_mod_cast hch_ge
        exact one_div_le_one_div_of_le hm_pos hch_ge_r
    have hnum : Tendsto (fun m : ℕ =>
        1 - (1 - x) ^ l * ((m : ℝ) ^ l / ((l.factorial : ℝ) * (Nat.choose m l : ℝ))) +
        ((l : ℝ) ^ 2 / (m : ℝ)) * ((m : ℝ) ^ l / ((l.factorial : ℝ) * (Nat.choose m l : ℝ))) +
        1 / (Nat.choose m l : ℝ)) atTop (nhds (1 - (1 - x) ^ l)) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub ht1).add ht2).add ht3
    have hdiv := hnum.div_const (1 - (1 - x) ^ l)
    simpa [div_self (ne_of_gt hc_pos)] using hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · -- Eventually lower bound holds
    let M₀ : ℕ := Nat.ceil (((l : ℝ) + 2) / (1 - x)) + l + 2
    filter_upwards [Filter.eventually_ge_atTop M₀] with m hm
    have hm_pos_nat : 0 < m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hch_pos : (0 : ℝ) < (Nat.choose m l : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : l ≤ m)
    let r : ℕ := Nat.ceil (x * (m : ℝ)) - 1
    have hceil_pos : 1 ≤ Nat.ceil (x * (m : ℝ)) := by
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      have := Nat.ceil_eq_zero.mp h0
      have : 0 < x * (m : ℝ) := mul_pos hx0 hm_pos
      linarith
    have hr_lt : (r : ℝ) < x * (m : ℝ) := by
      simp only [r]
      rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      have := Nat.ceil_lt_add_one (mul_nonneg hx0.le hm_pos.le)
      linarith
    have hr_le_m : r ≤ m := by
      have : (r : ℝ) ≤ (m : ℝ) := by nlinarith
      exact_mod_cast this
    let A : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => v.val < r)
    have hA_card : A.card = r := by
      have hbij : A = (Finset.range r).attach.map
          ⟨fun a => ⟨a.1, lt_of_lt_of_le (Finset.mem_range.mp a.2) hr_le_m⟩,
           fun a b h => Subtype.ext (by simpa using congrArg Fin.val h)⟩ := by
        ext v
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Function.Embedding.coeFn_mk]
        constructor
        · intro hv; exact ⟨⟨v.val, Finset.mem_range.mpr hv⟩, by ext; rfl⟩
        · rintro ⟨⟨a, ha⟩, rfl⟩; exact Finset.mem_range.mp ha
      rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
    let H₁ : Finset (Finset (Fin m)) :=
      ((Finset.univ : Finset (Fin m)).powersetCard l).filter (fun e => (e ∩ A).Nonempty)
    have hH₁_kg : isKGraph m l H₁ := fun e he =>
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
    let y : Fin m → ℝ := fun v => if v ∈ A then 1 else 0
    have hy0 : ∀ v, 0 ≤ y v := fun v => by simp only [y]; split_ifs <;> norm_num
    have hycov : ∀ e ∈ H₁, 1 ≤ ∑ v ∈ e, y v := by
      intro e he
      obtain ⟨v₀, hv₀⟩ := (Finset.mem_filter.mp he).2
      have hv₀e : v₀ ∈ e := (Finset.mem_inter.mp hv₀).1
      have hv₀A : v₀ ∈ A := (Finset.mem_inter.mp hv₀).2
      calc (1 : ℝ) = y v₀ := by simp [y, hv₀A]
        _ ≤ ∑ v ∈ e, y v := Finset.single_le_sum (fun v _ => hy0 v) hv₀e
    have hysum : ∑ v : Fin m, y v = (r : ℝ) := by
      simp only [y, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun v : Fin m => v ∈ A) = A := by ext v; simp
      rw [hfilt, Finset.sum_const, hA_card]
      simp
    have hnu₁ : nuStar H₁ < x * (m : ℝ) := by
      have hle := frac_weak_duality H₁ y hy0 hycov
      linarith
    have hcardH₁ : H₁.card = Nat.choose m l - Nat.choose (m - r) l := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m)).powersetCard l) (p := fun e => (e ∩ A).Nonempty)
      have hcomp : ((Finset.univ : Finset (Fin m)).powersetCard l).filter
          (fun e => ¬ (e ∩ A).Nonempty) = (Finset.univ \ A).powersetCard l := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.not_nonempty_iff_eq_empty]
        constructor
        · rintro ⟨hcard, hinter⟩
          refine ⟨?_, hcard⟩
          intro v hv
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvA => ?_⟩
          have : v ∈ e ∩ A := Finset.mem_inter.mpr ⟨hv, hvA⟩
          rw [hinter] at this
          exact Finset.notMem_empty v this
        · rintro ⟨hsub, hcard⟩
          refine ⟨hcard, ?_⟩
          ext v
          simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro hve hvA
          exact (Finset.mem_sdiff.mp (hsub hve)).2 hvA
      rw [hcomp, Finset.card_powersetCard, Finset.card_powersetCard,
        Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin, hA_card] at hpart
      change H₁.card + Nat.choose (m - r) l = Nat.choose m l at hpart
      omega
    have hf_ge : Nat.choose m l - Nat.choose (m - r) l ≤ f_d l m 0 (x * (m : ℝ)) := by
      have := le_f_d_of_exists_lt (Nat.zero_le m) H₁ hH₁_kg hnu₁
      rw [minDeg_zero_eq_card, hcardH₁] at this
      omega
    have hsub_le : Nat.choose (m - r) l ≤ Nat.choose m l := Nat.choose_le_choose l (Nat.sub_le m r)
    have hf_ge_r : (Nat.choose m l : ℝ) - (Nat.choose (m - r) l : ℝ) ≤
        (f_d l m 0 (x * (m : ℝ)) : ℝ) := by
      rw [← Nat.cast_sub hsub_le]
      exact_mod_cast hf_ge
    have hden_pos : 0 < (1 - (1 - x) ^ l) * (Nat.choose m l : ℝ) := mul_pos hc_pos hch_pos
    have hlhs : (1 - (Nat.choose (m - r) l : ℝ) / (Nat.choose m l : ℝ)) / (1 - (1 - x) ^ l) =
        ((Nat.choose m l : ℝ) - (Nat.choose (m - r) l : ℝ)) /
          ((1 - (1 - x) ^ l) * (Nat.choose m l : ℝ)) := by
      field_simp
    rw [hlhs]
    exact div_le_div_of_nonneg_right hf_ge_r hden_pos.le
  · -- Eventually upper bound holds
    filter_upwards [Filter.eventually_ge_atTop (l + 1)] with m hm
    have hm_pos_nat : 0 < m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hch_pos : (0 : ℝ) < (Nat.choose m l : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : l ≤ m)
    have hden_pos : 0 < (1 - (1 - x) ^ l) * (Nat.choose m l : ℝ) := mul_pos hc_pos hch_pos
    -- Upper bound on H.card for any l-graph H with nuStar H < x * m
    have hH_ub : ∀ H : Finset (Finset (Fin m)), isKGraph m l H → nuStar H < x * (m : ℝ) →
        (H.card : ℝ) ≤ (Nat.choose m l : ℝ) -
          ((1 - x) ^ l * (m : ℝ) ^ l - (l : ℝ) ^ 2 * (m : ℝ) ^ (l - 1)) / (l.factorial : ℝ) := by
      intro H hH hnu
      have hxm_pos : 0 < x * (m : ℝ) := mul_pos hx0 hm_pos
      obtain ⟨w, hw01, hwsum, hwcov⟩ := frac_strong_duality_lt (by omega) H hH (x * (m : ℝ)) hxm_pos hnu
      let δ : ℝ := (x * (m : ℝ) - ∑ v : Fin m, w v) / (m : ℝ)
      have hδ_pos : 0 < δ := div_pos (by linarith) hm_pos
      let w' : Fin m → ℝ := fun v => w v + δ
      have hw'0 : ∀ v, 0 ≤ w' v := fun v => by linarith [(hw01 v).1]
      have hw'sum : ∑ v : Fin m, w' v = x * (m : ℝ) := by
        simp only [w', Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, δ]
        field_simp
        ring
      have hw'cov : ∀ e ∈ H, 1 ≤ ∑ v ∈ e, w' v := by
        intro e he
        calc (1 : ℝ) ≤ ∑ v ∈ e, w v := hwcov e he
          _ ≤ ∑ v ∈ e, w' v := Finset.sum_le_sum (fun v _ => by simp only [w']; linarith)
      -- Construct product uniform probability measure on Fin l → Fin m
      let μ₀ : Measure (Fin m) := ((m : ENNReal)⁻¹) • Measure.count
      haveI hμ₀_prob : IsProbabilityMeasure μ₀ := by
        constructor
        simp only [μ₀, Measure.smul_apply, smul_eq_mul, Measure.count_univ,
          ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe]
        exact ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : m ≠ 0)) (ENNReal.natCast_ne_top m)
      let P : Measure (Fin l → Fin m) := Measure.pi (fun _ : Fin l => μ₀)
      let X : Fin l → (Fin l → Fin m) → ℝ := fun i ω => w' (ω i)
      have hX_meas : ∀ i, Measurable (X i) := fun _ => Measurable.of_discrete
      have hX_int : ∀ i, Integrable (X i) P := fun _ => Integrable.of_finite
      have hX_nonneg : ∀ i ω, 0 ≤ X i ω := fun i ω => hw'0 (ω i)
      have hX_indep : iIndepFun X P :=
        iIndepFun_pi (fun _ => (Measurable.of_discrete (f := w')).aemeasurable)
      have hX_mean : ∀ i, ∫ ω, X i ω ∂P = x := by
        intro i
        have hmp := measurePreserving_eval (fun _ : Fin l => μ₀) i
        have h1 : ∫ ω, w' (ω i) ∂P = ∫ v, w' v ∂μ₀ := by
          rw [← hmp.map_eq, integral_map (Measurable.of_discrete).aemeasurable
            (Measurable.of_discrete).aestronglyMeasurable]
        rw [h1, integral_fintype Integrable.of_finite]
        have hμv : ∀ v : Fin m, μ₀.real ({v} : Set (Fin m)) = (m : ℝ)⁻¹ := by
          intro v
          simp only [Measure.real, μ₀, Measure.smul_apply, smul_eq_mul, Measure.count_singleton,
            mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        simp_rw [hμv, smul_eq_mul, ← Finset.mul_sum, hw'sum]
        field_simp
      -- Apply Samuels' conjecture hypothesis
      have hbdd : BddBelow {p : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
          (_ : IsProbabilityMeasure P) (X : Fin l → Ω → ℝ),
          (∀ i, Measurable (X i)) ∧ (∀ i, Integrable (X i) P) ∧
          (∀ i ω, 0 ≤ X i ω) ∧ iIndepFun X P ∧
          (∀ i, ∫ ω, X i ω ∂P = x) ∧ p = (P {ω | ∑ i, X i ω < 1}).toReal} := by
        refine ⟨0, ?_⟩
        rintro p ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
        exact ENNReal.toReal_nonneg
      have hprob_ge : (1 - x) ^ l ≤ (P {ω | ∑ i, X i ω < 1}).toReal := by
        rw [← hsam_eq]
        exact csInf_le hbdd ⟨Fin l → Fin m, inferInstance, P, inferInstance, X,
          hX_meas, hX_int, hX_nonneg, hX_indep, hX_mean, rfl⟩
      let S₁ : Finset (Fin l → Fin m) :=
        Finset.univ.filter (fun ω => ∑ i : Fin l, w' (ω i) < 1)
      have hS₁_set : ({ω : Fin l → Fin m | ∑ i, X i ω < 1}) = (S₁ : Set (Fin l → Fin m)) := by
        ext ω; simp [S₁, X]
      rw [hS₁_set, uniform_pi_prob_toReal l m (by omega) S₁] at hprob_ge
      have hN₁_ge : (1 - x) ^ l * (m : ℝ) ^ l ≤ (S₁.card : ℝ) :=
        (le_div_iff₀ (by positivity)).mp hprob_ge
      -- Split S₁ into injective and non-injective tuples
      have hS₁_le : S₁.card ≤
          (Finset.univ.filter (fun ω : Fin l → Fin m =>
            Function.Injective ω ∧ ∑ i : Fin l, w' (ω i) < 1)).card +
          (Finset.univ.filter (fun ω : Fin l → Fin m => ¬ Function.Injective ω)).card := by
        have hsub : S₁ ⊆
            (Finset.univ.filter (fun ω : Fin l → Fin m =>
              Function.Injective ω ∧ ∑ i : Fin l, w' (ω i) < 1)) ∪
            (Finset.univ.filter (fun ω : Fin l → Fin m => ¬ Function.Injective ω)) := by
          intro ω hω
          have hsum := (Finset.mem_filter.mp hω).2
          by_cases hinj : Function.Injective ω
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, hsum⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hN₂ := card_inj_tuples_in_compl_le H hH w' hw'cov
      have hnoninj := card_noninj_tuples_le l m (by omega)
      have hcomb_nat : S₁.card ≤ l.factorial * (Nat.choose m l - H.card) + l ^ 2 * m ^ (l - 1) :=
        le_trans hS₁_le (Nat.add_le_add hN₂ hnoninj)
      have hH_le_ch : H.card ≤ Nat.choose m l := by
        have hsub : H ⊆ (Finset.univ : Finset (Fin m)).powersetCard l := fun e he =>
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hH e he⟩
        calc H.card ≤ ((Finset.univ : Finset (Fin m)).powersetCard l).card := Finset.card_le_card hsub
          _ = Nat.choose m l := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hcomb_r : (S₁.card : ℝ) ≤
          (l.factorial : ℝ) * ((Nat.choose m l : ℝ) - (H.card : ℝ)) +
          (l : ℝ) ^ 2 * (m : ℝ) ^ (l - 1) := by
        have hcast : (S₁.card : ℝ) ≤
            ((l.factorial * (Nat.choose m l - H.card) + l ^ 2 * m ^ (l - 1) : ℕ) : ℝ) := by
          exact_mod_cast hcomb_nat
        simpa [Nat.cast_sub hH_le_ch] using hcast
      have hfac_pos : (0 : ℝ) < (l.factorial : ℝ) := by positivity
      have hstep : (1 - x) ^ l * (m : ℝ) ^ l - (l : ℝ) ^ 2 * (m : ℝ) ^ (l - 1) ≤
          (l.factorial : ℝ) * ((Nat.choose m l : ℝ) - (H.card : ℝ)) := by linarith
      have hstep2 : ((1 - x) ^ l * (m : ℝ) ^ l - (l : ℝ) ^ 2 * (m : ℝ) ^ (l - 1)) / (l.factorial : ℝ) ≤
          (Nat.choose m l : ℝ) - (H.card : ℝ) := (div_le_iff₀ hfac_pos).mpr (by linarith)
      linarith
    -- Deduce upper bound on f_d l m 0 (x * m)
    let U : ℝ := (Nat.choose m l : ℝ) -
      ((1 - x) ^ l * (m : ℝ) ^ l - (l : ℝ) ^ 2 * (m : ℝ) ^ (l - 1)) / (l.factorial : ℝ)
    have hf_le : (f_d l m 0 (x * (m : ℝ)) : ℝ) ≤ U + 1 := by
      let M : ℕ := Nat.floor U + 1
      have hM_in : M ∈ {k : ℕ | ∀ H : Finset (Finset (Fin m)), isKGraph m l H → k ≤ minDeg 0 H →
          x * (m : ℝ) ≤ nuStar H} := by
        intro H hH hMle
        by_contra hlt
        push_neg at hlt
        have hub := hH_ub H hH hlt
        rw [minDeg_zero_eq_card] at hMle
        have h1 : (M : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hMle
        have h2 : U < (M : ℝ) := by
          simp only [M, Nat.cast_add, Nat.cast_one]
          exact Nat.lt_floor_add_one U
        linarith
      have hle_M : f_d l m 0 (x * (m : ℝ)) ≤ M := Nat.sInf_le hM_in
      have hM_le_U1 : (M : ℝ) ≤ U + 1 := by
        simp only [M, Nat.cast_add, Nat.cast_one]
        by_cases hU0 : 0 ≤ U
        · linarith [Nat.floor_le hU0]
        · have : Nat.floor U = 0 := Nat.floor_eq_zero.mpr (by linarith)
          -- Wait: if U < 0 then M = 1 while U + 1 could be < 1!
          -- Wait: is U ≥ 0 always? YES! Because H = ∅ has nuStar ∅ = 0 < x * m, so 0 = ∅.card ≤ U!
          have h0_le_U : 0 ≤ U := by
            have hnu0 : nuStar (∅ : Finset (Finset (Fin m))) < x * (m : ℝ) := by
              have hle0 := frac_weak_duality (∅ : Finset (Finset (Fin m))) (fun _ => 0)
                (fun _ => le_rfl) (by simp)
              simp only [Finset.sum_const_zero] at hle0
              exact lt_of_le_of_lt hle0 (mul_pos hx0 hm_pos)
            have := hH_ub ∅ (by intro e he; exact absurd he (Finset.notMem_empty e)) hnu0
            simpa [U] using this
          linarith
      have hle_Mr : (f_d l m 0 (x * (m : ℝ)) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle_M
      linarith
    have hrhs_eq : (U + 1) / ((1 - (1 - x) ^ l) * (Nat.choose m l : ℝ)) =
        (1 - (1 - x) ^ l * ((m : ℝ) ^ l / ((l.factorial : ℝ) * (Nat.choose m l : ℝ))) +
          ((l : ℝ) ^ 2 / (m : ℝ)) * ((m : ℝ) ^ l / ((l.factorial : ℝ) * (Nat.choose m l : ℝ))) +
          1 / (Nat.choose m l : ℝ)) / (1 - (1 - x) ^ l) := by
      have hm_pow : (m : ℝ) ^ l = (m : ℝ) * (m : ℝ) ^ (l - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ l), pow_succ']
      have hfac_ne : (l.factorial : ℝ) ≠ 0 := by positivity
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      have hch_ne : (Nat.choose m l : ℝ) ≠ 0 := ne_of_gt hch_pos
      have hc_ne : 1 - (1 - x) ^ l ≠ 0 := ne_of_gt hc_pos
      simp only [U]
      rw [hm_pow]
      field_simp
      ring
    rw [← hrhs_eq]
    exact div_le_div_of_nonneg_right hf_le hden_pos.le

-- ============================================================================
-- Refutation of claim_5 and proof of claim_6 (Section 5, lines 954-956)
-- ============================================================================

theorem refute_claim_5 : ¬ claim_5 := by
  intro h
  have h52 := h 5 2 (by omega) (by omega) (by norm_num) (by norm_num)
  norm_num [Nat.choose] at h52

theorem prove_claim_6 : claim_6 := by
  intro n T hn hT hlo hhi
  have hlo_nat : 2 * n + 1 ≤ 5 * T := by
    have h1 : (2 * (n : ℝ) + 1) ≤ 5 * (T : ℝ) := by linarith
    exact_mod_cast h1
  have hhi_nat : 2 * T ≤ n := by
    have h1 : 2 * (T : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast h1
  rw [max_eq_left_iff]
  have hch2 : ∀ a : ℕ, 2 * Nat.choose a 2 = a * (a - 1) := by
    intro a
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd
  have hle : Nat.choose (n - T) 2 ≤ Nat.choose n 2 := Nat.choose_le_choose 2 (by omega)
  have h1 := hch2 (2 * T)
  have h2 := hch2 n
  have h3 := hch2 (n - T)
  -- Need 2 * (choose n 2 - choose (n - T) 2) ≤ 2 * choose (2 * T) 2
  have hgoal : n * (n - 1) - (n - T) * (n - T - 1) ≤ (2 * T) * (2 * T - 1) := by
    zify [show 1 ≤ n by omega, show T ≤ n by omega, show 1 ≤ n - T by omega,
      show 1 ≤ 2 * T by omega,
      show (n - T) * (n - T - 1) ≤ n * (n - 1) by nlinarith]
    have hlo_z : (2 : ℤ) * n + 1 ≤ 5 * T := by exact_mod_cast hlo_nat
    have hT_z : (1 : ℤ) ≤ T := by exact_mod_cast hT
    nlinarith
  omega

end Audit.A2660
