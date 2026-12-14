import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3593

noncomputable def proj (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) (hne : X.Nonempty)
    (hcl : IsClosed X) (hcv : Convex ℝ X) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hcv x)

theorem proj_mem (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) (hne : X.Nonempty)
    (hcl : IsClosed X) (hcv : Convex ℝ X) (x : EuclideanSpace ℝ (Fin n)) :
    proj n X hne hcl hcv x ∈ X :=
  (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hcv x)).1

theorem proj_spec (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) (hne : X.Nonempty)
    (hcl : IsClosed X) (hcv : Convex ℝ X) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - proj n X hne hcl hcv x‖ = ⨅ w : X, ‖x - (w : EuclideanSpace ℝ (Fin n))‖ :=
  (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hcv x)).2

theorem proj_inner (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) (hne : X.Nonempty)
    (hcl : IsClosed X) (hcv : Convex ℝ X) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ w ∈ X, inner ℝ (x - proj n X hne hcl hcv x) (w - proj n X hne hcl hcv x) ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hcv (proj_mem n X hne hcl hcv x)).1
    (proj_spec n X hne hcl hcv x)

def claim_1 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) (hne : X.Nonempty) (hcl : IsClosed X)
    (hcv : Convex ℝ X) (x : EuclideanSpace ℝ (Fin n)),
    ∀ y ∈ X,
      inner ℝ (proj n X hne hcl hcv x - x) (x - y) ≤ -‖proj n X hne hcl hcv x - x‖ ^ 2

theorem prove_claim_1 : claim_1 := by
  intro n X hne hcl hcv x y hy
  set p := proj n X hne hcl hcv x with hp
  have h0 : inner ℝ (x - p) (y - p) ≤ 0 := proj_inner n X hne hcl hcv x y hy
  have h1 : 0 ≤ inner ℝ (p - x) (y - p) := by
    have : inner ℝ (p - x) (y - p) = -inner ℝ (x - p) (y - p) := by
      rw [show p - x = -(x - p) from by abel, inner_neg_left]
    rw [this]; linarith
  have h2 : inner ℝ (p - x) (x - y) = -inner ℝ (p - x) (y - p) - ‖p - x‖ ^ 2 := by
    rw [show x - y = -((p - x) + (y - p)) from by abel, inner_neg_right, inner_add_right,
      real_inner_self_eq_norm_sq]
    ring
  rw [h2]
  linarith

def claim_2 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) (hne : X.Nonempty) (hcl : IsClosed X)
    (hcv : Convex ℝ X) (x : EuclideanSpace ℝ (Fin n)),
    ∀ y ∈ X,
      ‖proj n X hne hcl hcv x - y‖ ^ 2
        ≤ ‖x - y‖ ^ 2 - ‖proj n X hne hcl hcv x - x‖ ^ 2

theorem prove_claim_2 : claim_2 := by
  intro n X hne hcl hcv x y hy
  have hb : inner ℝ (proj n X hne hcl hcv x - x) (x - y)
      ≤ -‖proj n X hne hcl hcv x - x‖ ^ 2 := prove_claim_1 n X hne hcl hcv x y hy
  have h3 : ‖proj n X hne hcl hcv x - y‖ ^ 2
      = ‖proj n X hne hcl hcv x - x‖ ^ 2
        + 2 * inner ℝ (proj n X hne hcl hcv x - x) (x - y) + ‖x - y‖ ^ 2 := by
    rw [show proj n X hne hcl hcv x - y = (proj n X hne hcl hcv x - x) + (x - y) from by abel,
      norm_add_sq_real]
  rw [h3]
  linarith

def claim_6 : Prop :=
  ∀ (n : ℕ) (Y : Set (EuclideanSpace ℝ (Fin n))) (u : ℕ → EuclideanSpace ℝ (Fin n))
    (yt : EuclideanSpace ℝ (Fin n)),
    Y.Nonempty → IsClosed Y → Convex ℝ Y → yt ∈ Y →
    Filter.Tendsto u Filter.atTop (nhds yt) →
    (∀ k, ∀ y ∈ Y, ‖u (k + 1) - y‖ ≤ ‖u k - y‖) →
    ∀ k, ‖u k - yt‖ ≤ 2 * Metric.infDist (u k) Y

theorem prove_claim_6 : claim_6 := by
  intro n Y u yt hne hcl hcv hyt htend hmono k
  obtain ⟨p, hpY, hpd⟩ := hcl.exists_infDist_eq_dist hne (u k)
  have hmono' : ∀ m, k ≤ m → ‖u m - p‖ ≤ ‖u k - p‖ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (hmono j p hpY).trans ih
  have htend2 : Filter.Tendsto (fun m => ‖u m - p‖) Filter.atTop (nhds ‖yt - p‖) := by
    have h1 : Filter.Tendsto (fun m => u m - p) Filter.atTop (nhds (yt - p)) :=
      htend.sub tendsto_const_nhds
    simpa using h1.norm
  have hlim : ‖yt - p‖ ≤ ‖u k - p‖ :=
    le_of_tendsto htend2 (Filter.eventually_atTop.2 ⟨k, fun m hm => hmono' m hm⟩)
  have htri : ‖u k - yt‖ ≤ ‖u k - p‖ + ‖p - yt‖ := by
    have := dist_triangle (u k) p yt
    simpa [dist_eq_norm, norm_sub_rev] using this
  have hd : Metric.infDist (u k) Y = ‖u k - p‖ := by
    rw [hpd, dist_eq_norm]
  rw [hd]
  have := norm_sub_rev yt p
  linarith

noncomputable def avg (n m : ℕ) (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ((m : ℝ)⁻¹) • ∑ i, x i

noncomputable def eps (n m : ℕ) (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (xhat : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j, Metric.infDist xhat (X j)

noncomputable def svec (n m : ℕ) (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (xbar xhat : EuclideanSpace ℝ (Fin n)) (d : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (eps n m X xhat / (eps n m X xhat + d)) • xbar + (d / (eps n m X xhat + d)) • xhat

def claim_3 : Prop :=
  ∀ (n m : ℕ) (_hm : 0 < m) (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (xbar : EuclideanSpace ℝ (Fin n)) (d : ℝ),
    (∀ i, IsClosed (X i)) → (∀ i, Convex ℝ (X i)) → (∀ i, x i ∈ X i) → 0 < d →
    (∀ z, ‖z - xbar‖ ≤ d → ∀ i, z ∈ X i) →
    svec n m X xbar (avg n m x) d ∈ ⋂ i : Fin m, X i

theorem prove_claim_3 : claim_3 := by
  intro n m hm X x xbar d hcl hcv hx hd hball
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hεnn : 0 ≤ eps n m X (avg n m x) :=
    Finset.sum_nonneg (fun j _ => Metric.infDist_nonneg)
  rw [Set.mem_iInter]
  intro i
  obtain ⟨p, hpX, hpd⟩ := (hcl i).exists_infDist_eq_dist ⟨x i, hx i⟩ (avg n m x)
  have hεi : Metric.infDist (avg n m x) (X i) ≤ eps n m X (avg n m x) :=
    Finset.single_le_sum (f := fun j => Metric.infDist (avg n m x) (X j))
      (fun j _ => Metric.infDist_nonneg) (Finset.mem_univ i)
  have hpnorm : ‖avg n m x - p‖ = Metric.infDist (avg n m x) (X i) := by
    rw [hpd, dist_eq_norm]
  by_cases hε0 : eps n m X (avg n m x) = 0
  · have h0 : ‖avg n m x - p‖ = 0 := by
      rw [hpnorm]
      linarith [Metric.infDist_nonneg (x := avg n m x) (s := X i)]
    have hxhat : avg n m x = p := sub_eq_zero.1 (norm_eq_zero.1 h0)
    have hsv : svec n m X xbar (avg n m x) d = avg n m x := by
      simp [svec, hε0, hd.ne']
    rw [hsv, hxhat]
    exact hpX
  · have hεpos : 0 < eps n m X (avg n m x) := lt_of_le_of_ne hεnn (Ne.symm hε0)
    have hεd : 0 < eps n m X (avg n m x) + d := by linarith
    set z := xbar + (d / eps n m X (avg n m x)) • (avg n m x - p) with hzdef
    have hzmem : z ∈ X i := by
      apply hball
      have h1 : z - xbar = (d / eps n m X (avg n m x)) • (avg n m x - p) := by
        rw [hzdef]; abel
      rw [h1, norm_smul, Real.norm_of_nonneg (by positivity)]
      have key : d / eps n m X (avg n m x) * Metric.infDist (avg n m x) (X i)
          ≤ d / eps n m X (avg n m x) * eps n m X (avg n m x) := by
        apply mul_le_mul_of_nonneg_left hεi (by positivity)
      calc d / eps n m X (avg n m x) * ‖avg n m x - p‖
          = d / eps n m X (avg n m x) * Metric.infDist (avg n m x) (X i) := by rw [hpnorm]
        _ ≤ d / eps n m X (avg n m x) * eps n m X (avg n m x) := key
        _ = d := by field_simp
    have hs : svec n m X xbar (avg n m x) d
        = (eps n m X (avg n m x) / (eps n m X (avg n m x) + d)) • z
          + (d / (eps n m X (avg n m x) + d)) • p := by
      rw [hzdef, svec]
      simp only [smul_add, smul_smul, smul_sub]
      rw [show eps n m X (avg n m x) / (eps n m X (avg n m x) + d)
              * (d / eps n m X (avg n m x))
            = d / (eps n m X (avg n m x) + d) from by
            rw [div_mul_div_comm]
            field_simp [ne_of_gt hεpos, ne_of_gt hεd]]
      abel
    rw [hs]
    have hab : eps n m X (avg n m x) / (eps n m X (avg n m x) + d)
        + d / (eps n m X (avg n m x) + d) = 1 := by
      rw [← add_div, div_self (ne_of_gt hεd)]
    exact hcv i hzmem hpX (by positivity) (by positivity) hab

theorem combo_sub {n : ℕ} (xbar xhat : EuclideanSpace ℝ (Fin n)) (a b : ℝ) (hab : a + b = 1) :
    xhat - (a • xbar + b • xhat) = a • (xhat - xbar) := by
  have hx : xhat = a • xhat + b • xhat := by rw [← add_smul, hab, one_smul]
  nth_rewrite 1 [hx]
  module

def claim_4 : Prop :=
  ∀ (n m : ℕ) (_hm : 0 < m) (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (xbar : EuclideanSpace ℝ (Fin n)) (d : ℝ),
    (∀ i, IsClosed (X i)) → (∀ i, Convex ℝ (X i)) → (∀ i, x i ∈ X i) → 0 < d →
    (∀ z, ‖z - xbar‖ ≤ d → ∀ i, z ∈ X i) →
    ‖avg n m x - svec n m X xbar (avg n m x) d‖
      ≤ (1 / (d * (m : ℝ))) * (∑ j, ‖x j - xbar‖) * (eps n m X (avg n m x))

theorem prove_claim_4 : claim_4 := by
  intro n m hm X x xbar d hcl hcv hx hd hball
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hεnn : 0 ≤ eps n m X (avg n m x) :=
    Finset.sum_nonneg (fun j _ => Metric.infDist_nonneg)
  have hsum : ∑ j, (x j - xbar) = (∑ j, x j) - (m : ℝ) • xbar := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact congrArg (fun v => (∑ j, x j) - v) (Nat.cast_smul_eq_nsmul ℝ m xbar).symm
  have havg : avg n m x - xbar = (m : ℝ)⁻¹ • ∑ j, (x j - xbar) := by
    rw [hsum]
    simp only [avg, smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hmR), one_smul]
  have hnorm : ‖avg n m x - xbar‖ ≤ (m : ℝ)⁻¹ * ∑ j, ‖x j - xbar‖ := by
    rw [havg, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ (fun j => x j - xbar))
      (by positivity)
  have hab : eps n m X (avg n m x) / (eps n m X (avg n m x) + d)
      + d / (eps n m X (avg n m x) + d) = 1 := by
    rw [← add_div]
    exact div_self (by linarith)
  have hsv : avg n m x - svec n m X xbar (avg n m x) d
      = (eps n m X (avg n m x) / (eps n m X (avg n m x) + d)) • (avg n m x - xbar) := by
    have hc := combo_sub xbar (avg n m x)
      (eps n m X (avg n m x) / (eps n m X (avg n m x) + d))
      (d / (eps n m X (avg n m x) + d)) hab
    simpa [svec] using hc
  have hle1 : eps n m X (avg n m x) / (eps n m X (avg n m x) + d)
      ≤ eps n m X (avg n m x) / d := by
    rw [div_le_div_iff₀ (by linarith) hd]
    nlinarith [hεnn]
  have hstep : ‖avg n m x - svec n m X xbar (avg n m x) d‖
      = (eps n m X (avg n m x) / (eps n m X (avg n m x) + d)) * ‖avg n m x - xbar‖ := by
    rw [hsv, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc ‖avg n m x - svec n m X xbar (avg n m x) d‖
      = (eps n m X (avg n m x) / (eps n m X (avg n m x) + d)) * ‖avg n m x - xbar‖ := hstep
    _ ≤ (eps n m X (avg n m x) / d) * ‖avg n m x - xbar‖ :=
        mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
    _ ≤ (eps n m X (avg n m x) / d) * ((m : ℝ)⁻¹ * ∑ j, ‖x j - xbar‖) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = (1 / (d * (m : ℝ))) * (∑ j, ‖x j - xbar‖) * (eps n m X (avg n m x)) := by
        field_simp

def claim_5 : Prop :=
  ∀ (n m : ℕ) (_hm : 0 < m) (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (xbar : EuclideanSpace ℝ (Fin n)) (d : ℝ),
    (∀ i, IsClosed (X i)) → (∀ i, Convex ℝ (X i)) → (∀ i, x i ∈ X i) → 0 < d →
    (∀ z, ‖z - xbar‖ ≤ d → ∀ i, z ∈ X i) →
    Metric.infDist (avg n m x) (⋂ i : Fin m, X i)
      ≤ (1 / (d * (m : ℝ))) * (∑ j, ‖x j - xbar‖) * (eps n m X (avg n m x))

theorem prove_claim_5 : claim_5 := by
  intro n m hm X x xbar d hcl hcv hx hd hball
  have hmem := prove_claim_3 n m hm X x xbar d hcl hcv hx hd hball
  have h1 : Metric.infDist (avg n m x) (⋂ i : Fin m, X i)
      ≤ dist (avg n m x) (svec n m X xbar (avg n m x) d) :=
    Metric.infDist_le_dist_of_mem hmem
  rw [dist_eq_norm] at h1
  exact h1.trans (prove_claim_4 n m hm X x xbar d hcl hcv hx hd hball)

def claim_7 : Prop :=
  ∀ (b : ℝ) (γ : ℕ → ℝ), 0 < b → b < 1 → (∀ k, 0 < γ k) →
    Filter.Tendsto γ Filter.atTop (nhds 0) →
    Filter.Tendsto (fun k => ∑ l ∈ Finset.range (k + 1), b ^ (k - l) * γ l)
      Filter.atTop (nhds 0)

theorem geom_partial_le (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b < 1) (n : ℕ) :
    ∑ t ∈ Finset.range n, b ^ t ≤ (1 - b)⁻¹ := by
  have hgs : HasSum (fun t : ℕ => b ^ t) (1 - b)⁻¹ := hasSum_geometric_of_lt_one hb0 hb1
  have h1 := hgs.summable.sum_le_tsum (Finset.range n)
    (fun i _ => pow_nonneg hb0 i)
  rwa [hgs.tsum_eq] at h1

theorem prove_claim_7 : claim_7 := by
  intro b γ hb0 hb1 hγpos hγ
  have hb0' : 0 ≤ b := hb0.le
  have h1mb : 0 < 1 - b := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  set e0 : ℝ := ε * (1 - b) / 2 with he0
  have he0pos : 0 < e0 := by rw [he0]; positivity
  obtain ⟨K, hK⟩ : ∃ K, ∀ l ≥ K, |γ l| ≤ e0 := by
    obtain ⟨K0, hK0⟩ := (Metric.tendsto_atTop.1 hγ) e0 he0pos
    refine ⟨K0, fun l hl => ?_⟩
    have h := hK0 l hl
    rw [Real.dist_eq, sub_zero] at h
    exact le_of_lt h
  set C : ℝ := ∑ l ∈ Finset.range K, |γ l| with hC
  have hCnn : 0 ≤ C := Finset.sum_nonneg (fun l _ => abs_nonneg _)
  have hpow : Filter.Tendsto (fun n => b ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hb0' hb1
  have hdecay : ∀ᶠ n in Filter.atTop, b ^ n ≤ e0 / (C + 1) := by
    have hpos : (0 : ℝ) < e0 / (C + 1) := by positivity
    have hlt : ∀ᶠ n in Filter.atTop, b ^ n < e0 / (C + 1) :=
      (tendsto_order.1 hpow).2 (e0 / (C + 1)) hpos
    exact hlt.mono (fun n hn => le_of_lt hn)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hdecay
  refine ⟨N + K, fun k hk => ?_⟩
  have hkK : K ≤ k := by omega
  have hk1 : K ≤ k + 1 := by omega
  have hkn : N ≤ k - K := by omega
  have hSnn : 0 ≤ ∑ l ∈ Finset.range (k + 1), b ^ (k - l) * γ l :=
    Finset.sum_nonneg (fun l _ => mul_nonneg (pow_nonneg hb0' _) (le_of_lt (hγpos l)))
  have hsplit : ∑ l ∈ Finset.range (k + 1), b ^ (k - l) * γ l
      = (∑ l ∈ Finset.range K, b ^ (k - l) * γ l)
        + ∑ i ∈ Finset.range (k + 1 - K), b ^ (k - (K + i)) * γ (K + i) := by
    have hrange : Finset.range (k + 1) = Finset.range (K + (k + 1 - K)) := by
      rw [Nat.add_sub_cancel' hk1]
    rw [hrange, Finset.sum_range_add]
  have hhead : ∑ l ∈ Finset.range K, b ^ (k - l) * γ l ≤ b ^ (k - K) * C := by
    have h1 : ∑ l ∈ Finset.range K, b ^ (k - l) * γ l
        ≤ ∑ l ∈ Finset.range K, b ^ (k - K) * |γ l| := by
      apply Finset.sum_le_sum
      intro l hl
      have hlK : l ≤ K := by simp only [Finset.mem_range] at hl; omega
      have hexp : k - K ≤ k - l := by omega
      have hle : b ^ (k - l) ≤ b ^ (k - K) := pow_le_pow_of_le_one hb0' hb1.le hexp
      calc b ^ (k - l) * γ l ≤ b ^ (k - l) * |γ l| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg hb0' _)
        _ ≤ b ^ (k - K) * |γ l| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    calc ∑ l ∈ Finset.range K, b ^ (k - l) * γ l
        ≤ ∑ l ∈ Finset.range K, b ^ (k - K) * |γ l| := h1
      _ = b ^ (k - K) * C := by rw [hC, Finset.mul_sum]
  have htail : ∑ i ∈ Finset.range (k + 1 - K), b ^ (k - (K + i)) * γ (K + i)
      ≤ e0 * (1 - b)⁻¹ := by
    have h1 : ∑ i ∈ Finset.range (k + 1 - K), b ^ (k - (K + i)) * γ (K + i)
        ≤ ∑ i ∈ Finset.range (k + 1 - K), b ^ (k - (K + i)) * e0 := by
      apply Finset.sum_le_sum
      intro i hi
      have hKi : K ≤ K + i := Nat.le_add_right K i
      calc b ^ (k - (K + i)) * γ (K + i) ≤ b ^ (k - (K + i)) * |γ (K + i)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg hb0' _)
        _ ≤ b ^ (k - (K + i)) * e0 :=
            mul_le_mul_of_nonneg_left (hK (K + i) hKi) (pow_nonneg hb0' _)
    have h2 : ∑ i ∈ Finset.range (k + 1 - K), b ^ (k - (K + i)) * e0
        = e0 * ∑ i ∈ Finset.range (k + 1 - K), b ^ (k - (K + i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have h3 : ∑ i ∈ Finset.range (k + 1 - K), b ^ (k - (K + i)) ≤ (1 - b)⁻¹ := by
      have h4 : ∑ i ∈ Finset.range (k + 1 - K), b ^ (k - (K + i))
          = ∑ t ∈ Finset.range (k + 1 - K), b ^ (k + 1 - K - 1 - t) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Finset.mem_range] at hi
        congr 1
        omega
      rw [h4, Finset.sum_range_reflect]
      exact geom_partial_le b hb0' hb1 (k + 1 - K)
    calc ∑ i ∈ Finset.range (k + 1 - K), b ^ (k - (K + i)) * γ (K + i)
        ≤ ∑ i ∈ Finset.range (k + 1 - K), b ^ (k - (K + i)) * e0 := h1
      _ = e0 * ∑ i ∈ Finset.range (k + 1 - K), b ^ (k - (K + i)) := h2
      _ ≤ e0 * (1 - b)⁻¹ := mul_le_mul_of_nonneg_left h3 he0pos.le
  have hdec : b ^ (k - K) * C ≤ e0 := by
    have h1 : b ^ (k - K) ≤ e0 / (C + 1) := hN (k - K) hkn
    have h2 : b ^ (k - K) * C ≤ e0 / (C + 1) * C :=
      mul_le_mul_of_nonneg_right h1 hCnn
    have h3 : e0 / (C + 1) * C ≤ e0 := by
      rw [div_mul_eq_mul_div]
      rw [div_le_iff₀ (by positivity : (0:ℝ) < C + 1)]
      nlinarith
    linarith
  have hbnd : ∑ l ∈ Finset.range (k + 1), b ^ (k - l) * γ l ≤ e0 + e0 * (1 - b)⁻¹ := by
    rw [hsplit]
    linarith
  have hfin : e0 + e0 * (1 - b)⁻¹ < ε := by
    rw [he0]
    have hEq : ε * (1 - b) / 2 + ε * (1 - b) / 2 * (1 - b)⁻¹ = ε * (2 - b) / 2 := by
      field_simp
      ring
    nth_rewrite 1 [hEq]
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hSnn]
  linarith

def claim_8 : Prop :=
  ∀ (b : ℝ) (γ : ℕ → ℝ), 0 < b → b < 1 → (∀ k, 0 < γ k) → Summable γ →
    Summable (fun k => ∑ l ∈ Finset.range (k + 1), b ^ (k - l) * γ l)

theorem prove_claim_8 : claim_8 := by
  intro b γ hb0 hb1 hγpos hγsumm
  have hb0' : 0 ≤ b := hb0.le
  have h1mb : 0 < 1 - b := by linarith
  set T : ℝ := ∑' i, γ i with hT
  have hTnn : 0 ≤ T := tsum_nonneg (fun i => le_of_lt (hγpos i))
  refine summable_of_sum_range_le
    (f := fun k => ∑ l ∈ Finset.range (k + 1), b ^ (k - l) * γ l) (c := T * (1 - b)⁻¹)
    (fun k => Finset.sum_nonneg (fun l _ => mul_nonneg (pow_nonneg hb0' _) (le_of_lt (hγpos l))))
    (fun M => ?_)
  have hswap : ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range (j + 1), b ^ (j - l) * γ l
      = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.Ico i M, b ^ (j - i) * γ i := by
    have h := Finset.sum_Ico_Ico_comm (a := 0) (b := M) (f := fun i j => b ^ (j - i) * γ i)
    simpa only [Finset.range_eq_Ico] using h.symm
  rw [hswap]
  have hinner : ∀ i, ∑ j ∈ Finset.Ico i M, b ^ (j - i) * γ i ≤ γ i * (1 - b)⁻¹ := by
    intro i
    have h1 : ∑ j ∈ Finset.Ico i M, b ^ (j - i) * γ i
        = γ i * ∑ j ∈ Finset.Ico i M, b ^ (j - i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have h2 : ∑ j ∈ Finset.Ico i M, b ^ (j - i) = ∑ t ∈ Finset.range (M - i), b ^ t := by
      rw [Finset.sum_Ico_eq_sum_range]
      apply Finset.sum_congr rfl
      intro t _
      congr 1
      omega
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (geom_partial_le b hb0' hb1 (M - i)) (le_of_lt (hγpos i))
  calc ∑ i ∈ Finset.range M, ∑ j ∈ Finset.Ico i M, b ^ (j - i) * γ i
      ≤ ∑ i ∈ Finset.range M, γ i * (1 - b)⁻¹ := Finset.sum_le_sum (fun i _ => hinner i)
    _ = (∑ i ∈ Finset.range M, γ i) * (1 - b)⁻¹ := by rw [Finset.sum_mul]
    _ ≤ T * (1 - b)⁻¹ := by
        gcongr
        have := hγsumm.sum_le_tsum (Finset.range M) (fun i _ => le_of_lt (hγpos i))
        rwa [hT]

noncomputable def step (n m : ℕ) (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (X i).Nonempty) (hcl : ∀ i, IsClosed (X i)) (hcv : ∀ i, Convex ℝ (X i))
    (v : Fin m → EuclideanSpace ℝ (Fin n)) : Fin m → EuclideanSpace ℝ (Fin n) :=
  fun i => proj n (X i) (hne i) (hcl i) (hcv i) (v i)

theorem convexOn_norm_sq {n : ℕ} :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (fun v => ‖v‖ ^ 2) := by
  refine ⟨convex_univ, fun v _ w _ s t hs ht hst => ?_⟩
  show ‖s • v + t • w‖ ^ 2 ≤ s * ‖v‖ ^ 2 + t * ‖w‖ ^ 2
  have hxy : 2 * inner ℝ v w ≤ ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
    have h1 : inner ℝ v w ≤ ‖v‖ * ‖w‖ := real_inner_le_norm v w
    nlinarith [sq_nonneg (‖v‖ - ‖w‖), norm_nonneg v, norm_nonneg w]
  have hexp : ‖s • v + t • w‖ ^ 2
      = s ^ 2 * ‖v‖ ^ 2 + 2 * (s * t) * inner ℝ v w + t ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht,
      real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hexp]
  nlinarith [hxy, hs, ht, hst, mul_nonneg hs ht]

theorem norm_sq_sum_le {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hsum : ∑ j, a j = 1) :
    ‖∑ j, a j • v j‖ ^ 2 ≤ ∑ j, a j * ‖v j‖ ^ 2 := by
  have h := (convexOn_norm_sq (n := n)).map_sum_le (t := Finset.univ) (w := a) (p := v)
    (fun j _ => ha j) (by simpa using hsum) (fun j _ => Set.mem_univ _)
  simpa only [smul_eq_mul] using h

theorem wsub {n m : ℕ} (a : Fin m → ℝ) (v : Fin m → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (hsum : ∑ j, a j = 1) :
    (∑ j, a j • v j) - y = ∑ j, a j • (v j - y) := by
  have h1 : ∑ j, a j • (v j - y) = (∑ j, a j • v j) - ∑ j, a j • y := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by rw [smul_sub])
  rw [h1, (Finset.sum_smul).symm, hsum, one_smul]

def claim_9 : Prop :=
  ∀ (n m : ℕ) (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (X i).Nonempty) (hcl : ∀ i, IsClosed (X i)) (hcv : ∀ i, Convex ℝ (X i))
    (a : ℕ → Fin m → Fin m → ℝ) (x w e : ℕ → Fin m → EuclideanSpace ℝ (Fin n)),
    (∀ k i, w k i = ∑ j, a k i j • x k j) →
    (∀ k, x (k + 1) = step n m X hne hcl hcv (w k)) →
    (∀ k i, e k i = x (k + 1) i - w k i) →
    ∀ (y : EuclideanSpace ℝ (Fin n)), (∀ i, y ∈ X i) → ∀ (k : ℕ) (i : Fin m),
      ‖x (k + 1) i - y‖ ^ 2 ≤ ‖w k i - y‖ ^ 2 - ‖e k i‖ ^ 2

theorem prove_claim_9 : claim_9 := by
  intro n m X hne hcl hcv a x w e hw hx he y hy k i
  have h1 : x (k + 1) i = proj n (X i) (hne i) (hcl i) (hcv i) (w k i) := by
    rw [hx k]
    rfl
  have h3 : e k i = proj n (X i) (hne i) (hcl i) (hcv i) (w k i) - w k i := by
    rw [he k i, h1]
  have h2 := prove_claim_2 n (X i) (hne i) (hcl i) (hcv i) (w k i) y (hy i)
  rw [h1, h3]
  linarith [h2]

def claim_10 : Prop :=
  ∀ (n m : ℕ) (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (_hne : ∀ i, (X i).Nonempty) (_hcl : ∀ i, IsClosed (X i)) (_hcv : ∀ i, Convex ℝ (X i))
    (a : ℕ → Fin m → Fin m → ℝ) (x w : ℕ → Fin m → EuclideanSpace ℝ (Fin n)),
    (∀ k i, w k i = ∑ j, a k i j • x k j) →
    (∀ k i j, 0 ≤ a k i j) →
    (∀ k i, ∑ j, a k i j = 1) →
    (∀ k j, ∑ i, a k i j = 1) →
    ∀ (y : EuclideanSpace ℝ (Fin n)), (∀ i, y ∈ X i) → ∀ k,
      ∑ i, ‖w k i - y‖ ^ 2 ≤ ∑ i, ‖x k i - y‖ ^ 2

theorem prove_claim_10 : claim_10 := by
  intro n m X _hne _hcl _hcv a x w hw ha hr hc y hy k
  have hper : ∀ i, ‖w k i - y‖ ^ 2 ≤ ∑ j, a k i j * ‖x k j - y‖ ^ 2 := by
    intro i
    have hsub : w k i - y = ∑ j, a k i j • (x k j - y) := by
      rw [hw k i]
      exact wsub (fun j => a k i j) (fun j => x k j) y (hr k i)
    rw [hsub]
    exact norm_sq_sum_le (fun j => x k j - y) (fun j => a k i j) (ha k i) (hr k i)
  calc ∑ i, ‖w k i - y‖ ^ 2 ≤ ∑ i, ∑ j, a k i j * ‖x k j - y‖ ^ 2 :=
        Finset.sum_le_sum (fun i _ => hper i)
    _ = ∑ j, ∑ i, a k i j * ‖x k j - y‖ ^ 2 := Finset.sum_comm
    _ = ∑ j, (∑ i, a k i j) * ‖x k j - y‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
    _ = ∑ j, ‖x k j - y‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hc k j, one_mul]

def claim_11 : Prop :=
  ∀ (n m : ℕ) (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (_hne : ∀ i, (X i).Nonempty) (_hcl : ∀ i, IsClosed (X i)) (_hcv : ∀ i, Convex ℝ (X i))
    (a : ℕ → Fin m → Fin m → ℝ) (x w : ℕ → Fin m → EuclideanSpace ℝ (Fin n)),
    (∀ k i, w k i = ∑ j, a k i j • x k j) →
    (∀ k i j, 0 ≤ a k i j) →
    (∀ k i, ∑ j, a k i j = 1) →
    (∀ k j, ∑ i, a k i j = 1) →
    ∀ (y : EuclideanSpace ℝ (Fin n)), (∀ i, y ∈ X i) → ∀ k,
      ∑ i, ‖w k i - y‖ ≤ ∑ i, ‖x k i - y‖

theorem prove_claim_11 : claim_11 := by
  intro n m X _hne _hcl _hcv a x w hw ha hr hc y hy k
  have hper : ∀ i, ‖w k i - y‖ ≤ ∑ j, a k i j * ‖x k j - y‖ := by
    intro i
    have hsub : w k i - y = ∑ j, a k i j • (x k j - y) := by
      rw [hw k i]
      exact wsub (fun j => a k i j) (fun j => x k j) y (hr k i)
    rw [hsub]
    calc ‖∑ j, a k i j • (x k j - y)‖ ≤ ∑ j, ‖a k i j • (x k j - y)‖ := norm_sum_le _ _
      _ = ∑ j, a k i j * ‖x k j - y‖ := by
          apply Finset.sum_congr rfl
          intro j _
          rw [norm_smul, Real.norm_of_nonneg (ha k i j)]
  calc ∑ i, ‖w k i - y‖ ≤ ∑ i, ∑ j, a k i j * ‖x k j - y‖ :=
        Finset.sum_le_sum (fun i _ => hper i)
    _ = ∑ j, ∑ i, a k i j * ‖x k j - y‖ := Finset.sum_comm
    _ = ∑ j, (∑ i, a k i j) * ‖x k j - y‖ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
    _ = ∑ j, ‖x k j - y‖ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hc k j, one_mul]

def claim_12 : Prop :=
  ∀ (n m : ℕ) (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (X i).Nonempty) (hcl : ∀ i, IsClosed (X i)) (hcv : ∀ i, Convex ℝ (X i))
    (a : ℕ → Fin m → Fin m → ℝ) (x w e : ℕ → Fin m → EuclideanSpace ℝ (Fin n)),
    (∀ k i, w k i = ∑ j, a k i j • x k j) →
    (∀ k, x (k + 1) = step n m X hne hcl hcv (w k)) →
    (∀ k i, e k i = x (k + 1) i - w k i) →
    (∀ k i j, 0 ≤ a k i j) →
    (∀ k i, ∑ j, a k i j = 1) →
    (∀ k j, ∑ i, a k i j = 1) →
    ∀ (y : EuclideanSpace ℝ (Fin n)), (∀ i, y ∈ X i) → ∀ k,
      (∑ i, ‖x (k + 1) i - y‖ ^ 2 ≤ ∑ i, ‖x k i - y‖ ^ 2) ∧
      (∑ i, ‖w (k + 1) i - y‖ ^ 2 ≤ ∑ i, ‖w k i - y‖ ^ 2)

theorem prove_claim_12 : claim_12 := by
  intro n m X hne hcl hcv a x w e hw hx he ha hr hc y hy k
  have hsum9 : ∑ i, ‖x (k + 1) i - y‖ ^ 2 + ∑ i, ‖e k i‖ ^ 2 ≤ ∑ i, ‖w k i - y‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    linarith [prove_claim_9 n m X hne hcl hcv a x w e hw hx he y hy k i]
  have h10 := prove_claim_10 n m X hne hcl hcv a x w hw ha hr hc y hy k
  have h10' := prove_claim_10 n m X hne hcl hcv a x w hw ha hr hc y hy (k + 1)
  have hnn : 0 ≤ ∑ i, ‖e k i‖ ^ 2 := Finset.sum_nonneg (fun i _ => by positivity)
  constructor
  · linarith
  · linarith

def claim_13 : Prop :=
  ∀ (n m : ℕ) (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (X i).Nonempty) (hcl : ∀ i, IsClosed (X i)) (hcv : ∀ i, Convex ℝ (X i))
    (a : ℕ → Fin m → Fin m → ℝ) (x w e : ℕ → Fin m → EuclideanSpace ℝ (Fin n)),
    (∀ k i, w k i = ∑ j, a k i j • x k j) →
    (∀ k, x (k + 1) = step n m X hne hcl hcv (w k)) →
    (∀ k i, e k i = x (k + 1) i - w k i) →
    (∀ k i j, 0 ≤ a k i j) →
    (∀ k i, ∑ j, a k i j = 1) →
    (∀ k j, ∑ i, a k i j = 1) →
    ∀ (y : EuclideanSpace ℝ (Fin n)), (∀ i, y ∈ X i) → ∀ k,
      (∑ i, ‖x (k + 1) i - y‖ ≤ ∑ i, ‖x k i - y‖) ∧
      (∑ i, ‖w (k + 1) i - y‖ ≤ ∑ i, ‖w k i - y‖)

theorem prove_claim_13 : claim_13 := by
  intro n m X hne hcl hcv a x w e hw hx he ha hr hc y hy k
  have hper9 : ∀ i, ‖x (k + 1) i - y‖ ≤ ‖w k i - y‖ := by
    intro i
    have h9 := prove_claim_9 n m X hne hcl hcv a x w e hw hx he y hy k i
    have h9' : ‖x (k + 1) i - y‖ ^ 2 ≤ ‖w k i - y‖ ^ 2 := by
      nlinarith [h9, sq_nonneg ‖e k i‖]
    nlinarith [h9', norm_nonneg (x (k + 1) i - y), norm_nonneg (w k i - y)]
  have hsum9 : ∑ i, ‖x (k + 1) i - y‖ ≤ ∑ i, ‖w k i - y‖ :=
    Finset.sum_le_sum (fun i _ => hper9 i)
  have h11 := prove_claim_11 n m X hne hcl hcv a x w hw ha hr hc y hy k
  have h11' := prove_claim_11 n m X hne hcl hcv a x w hw ha hr hc y hy (k + 1)
  constructor
  · linarith
  · linarith

def claim_14 : Prop :=
  ∀ (n m : ℕ) (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (X i).Nonempty) (hcl : ∀ i, IsClosed (X i)) (hcv : ∀ i, Convex ℝ (X i))
    (a : ℕ → Fin m → Fin m → ℝ) (x w e : ℕ → Fin m → EuclideanSpace ℝ (Fin n)),
    (∀ k i, w k i = ∑ j, a k i j • x k j) →
    (∀ k, x (k + 1) = step n m X hne hcl hcv (w k)) →
    (∀ k i, e k i = x (k + 1) i - w k i) →
    (∀ k i j, 0 ≤ a k i j) →
    (∀ k i, ∑ j, a k i j = 1) →
    (∀ k j, ∑ i, a k i j = 1) →
    ∀ (y : EuclideanSpace ℝ (Fin n)), (∀ i, y ∈ X i) → ∀ i,
      Filter.Tendsto (fun k => e k i) Filter.atTop (nhds 0)

theorem prove_claim_14 : claim_14 := by
  intro n m X hne hcl hcv a x w e hw hx he ha hr hc y hy
  have hstep : ∀ k, ∑ i, ‖e k i‖ ^ 2 ≤ ∑ i, ‖x k i - y‖ ^ 2 - ∑ i, ‖x (k + 1) i - y‖ ^ 2 := by
    intro k
    have h9 : ∑ i, ‖x (k + 1) i - y‖ ^ 2 + ∑ i, ‖e k i‖ ^ 2 ≤ ∑ i, ‖w k i - y‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      linarith [prove_claim_9 n m X hne hcl hcv a x w e hw hx he y hy k i]
    have h10 := prove_claim_10 n m X hne hcl hcv a x w hw ha hr hc y hy k
    linarith
  have htel : ∀ N, ∑ k ∈ Finset.range N, ∑ i, ‖e k i‖ ^ 2
      ≤ ∑ i, ‖x 0 i - y‖ ^ 2 - ∑ i, ‖x N i - y‖ ^ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ]
        have := hstep N
        linarith
  intro i
  have hbdd : ∀ N, ∑ k ∈ Finset.range N, ‖e k i‖ ^ 2 ≤ ∑ i, ‖x 0 i - y‖ ^ 2 := by
    intro N
    have h1 : ∑ k ∈ Finset.range N, ‖e k i‖ ^ 2 ≤ ∑ k ∈ Finset.range N, ∑ i, ‖e k i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      exact Finset.single_le_sum (f := fun i => ‖e k i‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ i)
    have h2 := htel N
    have h3 : 0 ≤ ∑ i, ‖x N i - y‖ ^ 2 := Finset.sum_nonneg (fun i _ => by positivity)
    linarith
  have hsumm : Summable (fun k => ‖e k i‖ ^ 2) :=
    summable_of_sum_range_le (c := ∑ i, ‖x 0 i - y‖ ^ 2) (fun k => by positivity) hbdd
  have h0 : Filter.Tendsto (fun k => ‖e k i‖ ^ 2) Filter.atTop (nhds 0) := hsumm.tendsto_atTop_zero
  have h2 : Filter.Tendsto (fun k => Real.sqrt (‖e k i‖ ^ 2)) Filter.atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h0
  rw [Real.sqrt_zero] at h2
  have h3 : Filter.Tendsto (fun k => ‖e k i‖) Filter.atTop (nhds 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using h2
  exact tendsto_zero_iff_norm_tendsto_zero.2 h3

end Audit.A3593
