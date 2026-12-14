import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.GDelta.MetrizableSpace

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619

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
    (∀ k i j, 0 ≤ a k i j) →
    (∀ k i, ∑ j, a k i j = 1) →
    (∀ k j, ∑ i, a k i j = 1) →
    ∀ (y : EuclideanSpace ℝ (Fin n)), (∀ i, y ∈ X i) → ∀ (k : ℕ) (i : Fin m),
      ‖x (k + 1) i - y‖ ^ 2 ≤ ‖w k i - y‖ ^ 2 - ‖e k i‖ ^ 2

theorem prove_claim_9 : claim_9 := by
  intro n m X hne hcl hcv a x w e hw hx he _ha _hr _hc y hy k i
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
    linarith [prove_claim_9 n m X hne hcl hcv a x w e hw hx he ha hr hc y hy k i]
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
    have h9 := prove_claim_9 n m X hne hcl hcv a x w e hw hx he ha hr hc y hy k i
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
      linarith [prove_claim_9 n m X hne hcl hcv a x w e hw hx he ha hr hc y hy k i]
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

def weightMat {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) (s : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of (fun j i => a s i j)

def transMat {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) : ℕ → ℕ → Matrix (Fin m) (Fin m) ℝ
  | 0, s => weightMat a s
  | k + 1, s =>
    if k + 1 ≤ s then weightMat a s
    else transMat a k s * weightMat a (k + 1)

def infEdge {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) (j i : Fin m) : Prop :=
  Set.Infinite {k : ℕ | 0 < a k i j}

theorem transMat_self {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) (s : ℕ) :
    transMat a s s = weightMat a s := by
  cases s with
  | zero => rfl
  | succ k => simp [transMat]

theorem transMat_succ {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) {s k : ℕ} (h : s ≤ k) :
    transMat a (k + 1) s = transMat a k s * weightMat a (k + 1) := by
  have hnot : ¬ k + 1 ≤ s := by omega
  simp [transMat, hnot]

theorem transMat_mul {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) {s r k : ℕ} (hsr : s ≤ r) (hrk : r < k) :
    transMat a k s = transMat a r s * transMat a k (r + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases heq : r = k
    · subst heq
      rw [transMat_succ a hsr, transMat_self]
    · have hrk' : r < k := by omega
      rw [transMat_succ a (by omega), ih hrk', Matrix.mul_assoc,
        ← transMat_succ a (by omega)]

theorem transMat_nonneg {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) (ha : ∀ k i j, 0 ≤ a k i j)
    {s k : ℕ} (hsk : s ≤ k) (j i : Fin m) : 0 ≤ transMat a k s j i := by
  induction k, hsk using Nat.le_induction generalizing i with
  | base =>
    rw [transMat_self]
    exact ha s i j
  | succ k hsk ih =>
    rw [transMat_succ a hsk, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun l _ => mul_nonneg (ih l) (ha (k + 1) i l))

theorem transMat_col_sum {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) (hr : ∀ k i, ∑ j, a k i j = 1)
    {s k : ℕ} (hsk : s ≤ k) (i : Fin m) : ∑ j, transMat a k s j i = 1 := by
  induction k, hsk using Nat.le_induction generalizing i with
  | base =>
    rw [transMat_self]
    exact hr s i
  | succ k hsk ih =>
    rw [transMat_succ a hsk]
    calc ∑ j, (transMat a k s * weightMat a (k + 1)) j i
        = ∑ j, ∑ l, transMat a k s j l * a (k + 1) i l := by
          apply Finset.sum_congr rfl; intro j _; rfl
      _ = ∑ l, (∑ j, transMat a k s j l) * a (k + 1) i l := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro l _; rw [Finset.sum_mul]
      _ = ∑ l, a (k + 1) i l := by
          apply Finset.sum_congr rfl; intro l _; rw [ih l, one_mul]
      _ = 1 := hr (k + 1) i

theorem transMat_row_sum {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) (hc : ∀ k j, ∑ i, a k i j = 1)
    {s k : ℕ} (hsk : s ≤ k) (j : Fin m) : ∑ i, transMat a k s j i = 1 := by
  induction k, hsk using Nat.le_induction with
  | base =>
    rw [transMat_self]
    exact hc s j
  | succ k hsk ih =>
    rw [transMat_succ a hsk]
    calc ∑ i, (transMat a k s * weightMat a (k + 1)) j i
        = ∑ i, ∑ l, transMat a k s j l * a (k + 1) i l := by
          apply Finset.sum_congr rfl; intro i _; rfl
      _ = ∑ l, transMat a k s j l * (∑ i, a (k + 1) i l) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro l _; rw [Finset.mul_sum]
      _ = ∑ l, transMat a k s j l := by
          apply Finset.sum_congr rfl; intro l _; rw [hc (k + 1) l, mul_one]
      _ = 1 := ih

theorem transMat_le_one {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ)
    (ha : ∀ k i j, 0 ≤ a k i j) (hr : ∀ k i, ∑ j, a k i j = 1)
    {s k : ℕ} (hsk : s ≤ k) (j i : Fin m) : transMat a k s j i ≤ 1 := by
  have h1 : transMat a k s j i ≤ ∑ l, transMat a k s l i :=
    Finset.single_le_sum (f := fun l => transMat a k s l i)
      (fun l _ => transMat_nonneg a ha hsk l i) (Finset.mem_univ j)
  linarith [transMat_col_sum a hr hsk i]

theorem exists_short_path {m : ℕ} (r : Fin m → Fin m → Prop) (j i : Fin m)
    (h : Relation.ReflTransGen r j i) :
    ∃ (L : ℕ) (v : Fin (L + 1) → Fin m),
      L ≤ m - 1 ∧
      v ⟨0, Nat.zero_lt_succ L⟩ = j ∧
      v ⟨L, Nat.lt_succ_self L⟩ = i ∧
      ∀ (p : ℕ) (hp : p < L), r (v ⟨p, by omega⟩) (v ⟨p + 1, by omega⟩) := by
  classical
  have hex : ∃ L : ℕ, ∃ v : Fin (L + 1) → Fin m,
      v ⟨0, Nat.zero_lt_succ L⟩ = j ∧
      v ⟨L, Nat.lt_succ_self L⟩ = i ∧
      ∀ (p : ℕ) (hp : p < L), r (v ⟨p, by omega⟩) (v ⟨p + 1, by omega⟩) := by
    induction h with
    | refl =>
      refine ⟨0, fun _ => j, rfl, rfl, fun p hp => by omega⟩
    | @tail b c _ hstep ih =>
      obtain ⟨L, v, hv0, hvL, hvstep⟩ := ih
      refine ⟨L + 1, fun idx => if hlt : idx.1 ≤ L then v ⟨idx.1, by omega⟩ else c, ?_, ?_, ?_⟩
      · simpa using hv0
      · simp
      · intro p hp
        by_cases hpl : p < L
        · have hp1 : p + 1 ≤ L := by omega
          have hp0 : p ≤ L := by omega
          simp only [hp0, hp1, ↓reduceDIte]
          exact hvstep p hpl
        · have hpeq : p = L := by omega
          dsimp only
          simp only [show p ≤ L by omega, show ¬ p + 1 ≤ L by omega, ↓reduceDIte]
          have hp_fin : (⟨p, by omega⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext hpeq
          rw [hp_fin, hvL]
          exact hstep
  have hmin : ∃ L : ℕ, (∀ L' < L, ¬ ∃ v : Fin (L' + 1) → Fin m,
        v ⟨0, Nat.zero_lt_succ L'⟩ = j ∧
        v ⟨L', Nat.lt_succ_self L'⟩ = i ∧
        ∀ (p : ℕ) (hp : p < L'), r (v ⟨p, by omega⟩) (v ⟨p + 1, by omega⟩)) ∧
      ∃ v : Fin (L + 1) → Fin m,
        v ⟨0, Nat.zero_lt_succ L⟩ = j ∧
        v ⟨L, Nat.lt_succ_self L⟩ = i ∧
        ∀ (p : ℕ) (hp : p < L), r (v ⟨p, by omega⟩) (v ⟨p + 1, by omega⟩) :=
    ⟨Nat.find hex, fun L' hlt => Nat.find_min hex hlt, Nat.find_spec hex⟩
  obtain ⟨L, hLmin, v, hv0, hvL, hvstep⟩ := hmin
  refine ⟨L, v, ?_, hv0, hvL, hvstep⟩
  by_contra hbig
  have hm_lt : Fintype.card (Fin m) < Fintype.card (Fin (L + 1)) := by
    simp only [Fintype.card_fin]
    have hpos : 0 < m := Fin.pos j
    omega
  obtain ⟨a, b, hab, hvab⟩ := Fintype.exists_ne_map_eq_of_card_lt v hm_lt
  have hpair : ∃ p q : Fin (L + 1), p.1 < q.1 ∧ v p = v q := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨a, b, hlt, hvab⟩
    · exact ⟨b, a, hgt, hvab.symm⟩
  obtain ⟨p, q, hpq, hvpq⟩ := hpair
  let L' := L - (q.1 - p.1)
  have hL'_lt : L' < L := by
    have : q.1 ≤ L := Nat.lt_succ_iff.1 q.2
    omega
  refine hLmin L' hL'_lt ?_
  refine ⟨fun idx =>
      if hle : idx.1 ≤ p.1 then v ⟨idx.1, by omega⟩
      else v ⟨idx.1 + (q.1 - p.1), by omega⟩, ?_, ?_, ?_⟩
  · simpa using hv0
  · by_cases hLe : L' ≤ p.1
    · have hqL : q.1 = L := by omega
      have hL'p : L' = p.1 := by omega
      simp only [hLe, ↓reduceDIte]
      have hp_eq : (⟨L', by omega⟩ : Fin (L + 1)) = p := Fin.ext hL'p
      have hq_eq : q = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext hqL
      rw [hp_eq, hvpq, hq_eq, hvL]
    · simp only [hLe, ↓reduceDIte]
      have : L' + (q.1 - p.1) = L := by omega
      simpa [this] using hvL
  · intro t ht
    by_cases ht1 : t + 1 ≤ p.1
    · have ht0 : t ≤ p.1 := by omega
      simp only [ht0, ht1, ↓reduceDIte]
      exact hvstep t (by omega)
    · by_cases ht0 : t ≤ p.1
      · have htp : t = p.1 := by omega
        simp only [ht0, ht1, ↓reduceDIte]
        have h1 : (⟨t, by omega⟩ : Fin (L + 1)) = p := Fin.ext htp
        have h2 : t + 1 + (q.1 - p.1) = q.1 + 1 := by omega
        rw [h1, hvpq]
        have hq_lt : q.1 < L := by omega
        have hq_eq : (⟨q.1, by omega⟩ : Fin (L + 1)) = q := Fin.eta q _
        have hstepq := hvstep q.1 hq_lt
        rw [hq_eq] at hstepq
        simpa [h2] using hstepq
      · simp only [ht0, ht1, ↓reduceDIte]
        have hidx : t + 1 + (q.1 - p.1) = (t + (q.1 - p.1)) + 1 := by omega
        have hbd : t + (q.1 - p.1) < L := by omega
        simpa [hidx] using hvstep (t + (q.1 - p.1)) hbd

theorem transMat_diag_ge {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) (η : ℝ)
    (hη : 0 < η) (ha : ∀ k i j, 0 ≤ a k i j) (hdiag : ∀ k i, η ≤ a k i i)
    (t d : ℕ) (u : Fin m) : η ^ (d + 1) ≤ transMat a (t + d) t u u := by
  induction d with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_add, pow_one, transMat_self]
    exact hdiag t u
  | succ d ih =>
    rw [show t + (d + 1) = (t + d) + 1 by omega, transMat_succ a (by omega), Matrix.mul_apply]
    have hterm : transMat a (t + d) t u u * a (t + d + 1) u u
        ≤ ∑ l, transMat a (t + d) t u l * weightMat a (t + d + 1) l u :=
      Finset.single_le_sum (f := fun l => transMat a (t + d) t u l * weightMat a (t + d + 1) l u)
        (fun l _ => mul_nonneg (transMat_nonneg a ha (by omega) u l) (ha (t + d + 1) u l))
        (Finset.mem_univ u)
    calc η ^ (d + 1 + 1) = η ^ (d + 1) * η := pow_succ η (d + 1)
      _ ≤ transMat a (t + d) t u u * a (t + d + 1) u u :=
          mul_le_mul ih (hdiag (t + d + 1) u) hη.le (transMat_nonneg a ha (by omega) u u)
      _ ≤ ∑ l, transMat a (t + d) t u l * weightMat a (t + d + 1) l u := hterm

theorem transMat_edge_block_ge {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) (η : ℝ)
    (hη : 0 < η) (ha : ∀ k i j, 0 ≤ a k i j) (hdiag : ∀ k i, η ≤ a k i i)
    (t d τ : ℕ) (u w : Fin m) (ht1 : t ≤ τ) (ht2 : τ ≤ t + d) (hτ : η ≤ a τ w u) :
    η ^ (d + 1) ≤ transMat a (t + d) t u w := by
  induction d with
  | zero =>
    have heq : τ = t := by omega
    subst heq
    simp only [Nat.add_zero, Nat.zero_add, pow_one, transMat_self]
    exact hτ
  | succ d ih =>
    rw [show t + (d + 1) = (t + d) + 1 by omega, transMat_succ a (by omega), Matrix.mul_apply]
    by_cases hlast : τ = t + d + 1
    · have hterm : transMat a (t + d) t u u * a (t + d + 1) w u
          ≤ ∑ l, transMat a (t + d) t u l * weightMat a (t + d + 1) l w :=
        Finset.single_le_sum (f := fun l => transMat a (t + d) t u l * weightMat a (t + d + 1) l w)
          (fun l _ => mul_nonneg (transMat_nonneg a ha (by omega) u l) (ha (t + d + 1) w l))
          (Finset.mem_univ u)
      have hstep : η ≤ a (t + d + 1) w u := by rwa [← hlast]
      calc η ^ (d + 1 + 1) = η ^ (d + 1) * η := pow_succ η (d + 1)
        _ ≤ transMat a (t + d) t u u * a (t + d + 1) w u :=
            mul_le_mul (transMat_diag_ge a η hη ha hdiag t d u) hstep hη.le
              (transMat_nonneg a ha (by omega) u u)
        _ ≤ ∑ l, transMat a (t + d) t u l * weightMat a (t + d + 1) l w := hterm
    · have hle : τ ≤ t + d := by omega
      have hterm : transMat a (t + d) t u w * a (t + d + 1) w w
          ≤ ∑ l, transMat a (t + d) t u l * weightMat a (t + d + 1) l w :=
        Finset.single_le_sum (f := fun l => transMat a (t + d) t u l * weightMat a (t + d + 1) l w)
          (fun l _ => mul_nonneg (transMat_nonneg a ha (by omega) u l) (ha (t + d + 1) w l))
          (Finset.mem_univ w)
      calc η ^ (d + 1 + 1) = η ^ (d + 1) * η := pow_succ η (d + 1)
        _ ≤ transMat a (t + d) t u w * a (t + d + 1) w w :=
            mul_le_mul (ih hle) (hdiag (t + d + 1) w) hη.le
              (transMat_nonneg a ha (by omega) u w)
        _ ≤ ∑ l, transMat a (t + d) t u l * weightMat a (t + d + 1) l w := hterm

theorem transMat_full_block_ge {m : ℕ} (hm : 2 ≤ m) (a : ℕ → Fin m → Fin m → ℝ)
    (η : ℝ) (B : ℕ) (hη : 0 < η) (hdiag : ∀ k i, η ≤ a k i i)
    (hpos : ∀ k i j, 0 < a k i j → η ≤ a k i j) (ha : ∀ k i j, 0 ≤ a k i j)
    (hconn : ∀ j i, Relation.ReflTransGen (infEdge a) j i) (hB : 1 ≤ B)
    (hbound : ∀ j i, infEdge a j i → ∀ k, ∃ τ, k ≤ τ ∧ τ < k + B ∧ 0 < a τ i j)
    (t : ℕ) (j i : Fin m) :
    η ^ ((m - 1) * B) ≤ transMat a (t + (m - 1) * B - 1) t j i := by
  obtain ⟨L, v, hLm, hv0, hvL, hvstep⟩ := exists_short_path (infEdge a) j i (hconn j i)
  let u : ℕ → Fin m := fun r => if hr : r ≤ L then v ⟨r, by omega⟩ else i
  have hu0 : u 0 = j := by simpa [u] using hv0
  have huend : u (m - 1) = i := by
    by_cases h : m - 1 ≤ L
    · have heq : m - 1 = L := by omega
      simp only [u, h, ↓reduceDIte]
      simpa [heq] using hvL
    · simp [u, h]
  have hstep_block : ∀ r, η ^ B ≤ transMat a (t + (r + 1) * B - 1) (t + r * B) (u r) (u (r + 1)) := by
    intro r
    have hidx : t + (r + 1) * B - 1 = (t + r * B) + (B - 1) := by
      have : (r + 1) * B = r * B + B := Nat.succ_mul r B
      omega
    have hB1 : B = (B - 1) + 1 := by omega
    rw [hidx]
    by_cases hrL : r < L
    · have hr0 : r ≤ L := by omega
      have hr1 : r + 1 ≤ L := by omega
      have hedge : infEdge a (u r) (u (r + 1)) := by
        simp only [u, hr0, hr1, ↓reduceDIte]
        exact hvstep r hrL
      obtain ⟨τ, hτ1, hτ2, hτpos⟩ := hbound (u r) (u (r + 1)) hedge (t + r * B)
      have hge := transMat_edge_block_ge a η hη ha hdiag (t + r * B) (B - 1) τ (u r) (u (r + 1))
        hτ1 (by omega) (hpos τ (u (r + 1)) (u r) hτpos)
      rwa [← hB1] at hge
    · have heq : u (r + 1) = u r := by
        by_cases hr0 : r ≤ L
        · have hrEq : r = L := by omega
          have hr1 : ¬ r + 1 ≤ L := by omega
          simp only [u, hr0, hr1, ↓reduceDIte]
          simpa [hrEq] using hvL.symm
        · have hr1 : ¬ r + 1 ≤ L := by omega
          simp [u, hr0, hr1]
      rw [heq]
      have hge := transMat_diag_ge a η hη ha hdiag (t + r * B) (B - 1) (u r)
      rwa [← hB1] at hge
  have hind : ∀ q, 1 ≤ q → η ^ (q * B) ≤ transMat a (t + q * B - 1) t (u 0) (u q) := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base =>
      simpa using hstep_block 0
    | succ q hq ih =>
      have hpos1 : 1 ≤ q * B := Nat.mul_le_mul hq hB
      have hmul : transMat a (t + (q + 1) * B - 1) t
          = transMat a (t + q * B - 1) t * transMat a (t + (q + 1) * B - 1) (t + q * B) := by
        have h1 : t ≤ t + q * B - 1 := by omega
        have h2 : t + q * B - 1 < t + (q + 1) * B - 1 := by
          have : (q + 1) * B = q * B + B := Nat.succ_mul q B
          omega
        have h3 : (t + q * B - 1) + 1 = t + q * B := by omega
        rw [transMat_mul a h1 h2, h3]
      rw [hmul, Matrix.mul_apply]
      have hterm : transMat a (t + q * B - 1) t (u 0) (u q) *
            transMat a (t + (q + 1) * B - 1) (t + q * B) (u q) (u (q + 1))
          ≤ ∑ l, transMat a (t + q * B - 1) t (u 0) l *
            transMat a (t + (q + 1) * B - 1) (t + q * B) l (u (q + 1)) :=
        Finset.single_le_sum
          (f := fun l => transMat a (t + q * B - 1) t (u 0) l *
            transMat a (t + (q + 1) * B - 1) (t + q * B) l (u (q + 1)))
          (fun l _ => mul_nonneg (transMat_nonneg a ha (by omega) (u 0) l)
            (transMat_nonneg a ha (by
              have : (q + 1) * B = q * B + B := Nat.succ_mul q B
              omega) l (u (q + 1))))
          (Finset.mem_univ (u q))
      calc η ^ ((q + 1) * B) = η ^ (q * B) * η ^ B := by
            rw [Nat.succ_mul, pow_add]
        _ ≤ transMat a (t + q * B - 1) t (u 0) (u q) *
            transMat a (t + (q + 1) * B - 1) (t + q * B) (u q) (u (q + 1)) :=
            mul_le_mul ih (hstep_block q) (pow_nonneg hη.le B)
              (transMat_nonneg a ha (by omega) (u 0) (u q))
        _ ≤ ∑ l, transMat a (t + q * B - 1) t (u 0) l *
            transMat a (t + (q + 1) * B - 1) (t + q * B) l (u (q + 1)) := hterm
  have hres := hind (m - 1) (by omega)
  rwa [hu0, huend] at hres

theorem row_spread_step {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (hPnn : ∀ u v, 0 ≤ P u v) (hPcol : ∀ v, ∑ u, P u v = 1) :
    let ne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    let z' : Fin m → ℝ := fun v => ∑ u, z u * P u v
    Finset.univ.inf' ne z ≤ Finset.univ.inf' ne z' ∧
    Finset.univ.sup' ne z' ≤ Finset.univ.sup' ne z := by
  intro ne z'
  constructor
  · apply Finset.le_inf' ne
    intro v _
    calc Finset.univ.inf' ne z
        = Finset.univ.inf' ne z * (∑ u, P u v) := by rw [hPcol v, mul_one]
      _ = ∑ u, Finset.univ.inf' ne z * P u v := by rw [Finset.mul_sum]
      _ ≤ ∑ u, z u * P u v := by
          apply Finset.sum_le_sum
          intro u _
          exact mul_le_mul_of_nonneg_right (Finset.inf'_le z (Finset.mem_univ u)) (hPnn u v)
  · apply Finset.sup'_le ne
    intro v _
    calc ∑ u, z u * P u v
        ≤ ∑ u, Finset.univ.sup' ne z * P u v := by
          apply Finset.sum_le_sum
          intro u _
          exact mul_le_mul_of_nonneg_right (Finset.le_sup' z (Finset.mem_univ u)) (hPnn u v)
      _ = Finset.univ.sup' ne z * (∑ u, P u v) := by rw [Finset.mul_sum]
      _ = Finset.univ.sup' ne z := by rw [hPcol v, mul_one]

theorem row_spread_contract {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (ε : ℝ) (hPnn : ∀ u v, 0 ≤ P u v) (hPcol : ∀ v, ∑ u, P u v = 1)
    (hPeps : ∀ u v, ε ≤ P u v) :
    let ne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    let z' : Fin m → ℝ := fun v => ∑ u, z u * P u v
    Finset.univ.sup' ne z' - Finset.univ.inf' ne z'
      ≤ (1 - ε) * (Finset.univ.sup' ne z - Finset.univ.inf' ne z) := by
  intro ne z'
  have hstep := row_spread_step hm z P hPnn hPcol
  obtain ⟨u0, _, hu0⟩ := Finset.exists_min_image Finset.univ z ne
  have hmin_eq : Finset.univ.inf' ne z = z u0 :=
    le_antisymm (Finset.inf'_le z (Finset.mem_univ u0))
      (Finset.le_inf' ne z (fun u _ => hu0 u (Finset.mem_univ u)))
  have hle_max : Finset.univ.inf' ne z ≤ Finset.univ.sup' ne z :=
    (Finset.inf'_le z (Finset.mem_univ u0)).trans (Finset.le_sup' z (Finset.mem_univ u0))
  have hsup' : Finset.univ.sup' ne z'
      ≤ Finset.univ.sup' ne z - ε * (Finset.univ.sup' ne z - Finset.univ.inf' ne z) := by
    apply Finset.sup'_le ne
    intro v _
    have hsplit : ∑ u, z u * P u v
        = z u0 * P u0 v + ∑ u ∈ Finset.univ.erase u0, z u * P u v :=
      (Finset.add_sum_erase Finset.univ (fun u => z u * P u v) (Finset.mem_univ u0)).symm
    have hsum_er : ∑ u ∈ Finset.univ.erase u0, P u v = 1 - P u0 v := by
      have htot := Finset.add_sum_erase Finset.univ (fun u => P u v) (Finset.mem_univ u0)
      linarith [hPcol v]
    have hrest : ∑ u ∈ Finset.univ.erase u0, z u * P u v
        ≤ Finset.univ.sup' ne z * (1 - P u0 v) := by
      calc ∑ u ∈ Finset.univ.erase u0, z u * P u v
          ≤ ∑ u ∈ Finset.univ.erase u0, Finset.univ.sup' ne z * P u v := by
            apply Finset.sum_le_sum
            intro u _
            exact mul_le_mul_of_nonneg_right (Finset.le_sup' z (Finset.mem_univ u)) (hPnn u v)
        _ = Finset.univ.sup' ne z * ∑ u ∈ Finset.univ.erase u0, P u v := by rw [Finset.mul_sum]
        _ = Finset.univ.sup' ne z * (1 - P u0 v) := by rw [hsum_er]
    have hpe : ε * (Finset.univ.sup' ne z - Finset.univ.inf' ne z)
        ≤ P u0 v * (Finset.univ.sup' ne z - Finset.univ.inf' ne z) :=
      mul_le_mul_of_nonneg_right (hPeps u0 v) (by linarith)
    show ∑ u, z u * P u v ≤ _
    rw [hsplit, ← hmin_eq]
    nlinarith
  nlinarith [hstep.1, hsup']

def claim_16 : Prop :=
  ∀ (m : ℕ) (_hm : 2 ≤ m) (a : ℕ → Fin m → Fin m → ℝ) (η : ℝ) (B : ℕ),
    0 < η → η < 1 →
    (∀ k i, η ≤ a k i i) →
    (∀ k i j, 0 < a k i j → η ≤ a k i j) →
    (∀ k i j, 0 ≤ a k i j) →
    (∀ k i, ∑ j, a k i j = 1) →
    (∀ j i, Relation.ReflTransGen (infEdge a) j i) →
    1 ≤ B →
    (∀ j i, infEdge a j i → ∀ k, ∃ t, k ≤ t ∧ t < k + B ∧ 0 < a t i j) →
    ∃ φ : ℕ → Fin m → ℝ,
      (∀ s j, 0 ≤ φ s j) ∧
      (∀ s, ∑ j, φ s j = 1) ∧
      ∀ s k, s ≤ k → ∀ i j,
        |transMat a k s j i - φ s j| ≤
          2 * ((1 + η ^ (-(((m - 1) * B : ℕ) : ℤ))) / (1 - η ^ ((m - 1) * B))) *
            (1 - η ^ ((m - 1) * B)) ^ (((k : ℝ) - (s : ℝ)) / (((m - 1) * B : ℕ) : ℝ))

theorem prove_claim_16 : claim_16 := by
  intro m hm a η B hη0 hη1 hdiag hpos ha hr hconn hB hbound
  have hm0 : 0 < m := by omega
  let ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  let B0 : ℕ := (m - 1) * B
  have hB0pos : 0 < B0 := Nat.mul_pos (by omega) (by omega)
  have hηB0pos : 0 < η ^ B0 := pow_pos hη0 B0
  have hηB0lt : η ^ B0 < 1 := pow_lt_one₀ hη0.le hη1 (by omega)
  have h1m_pos : 0 < 1 - η ^ B0 := by linarith
  have h1m_le : 1 - η ^ B0 ≤ 1 := by linarith
  let rowMax : ℕ → Fin m → ℕ → ℝ := fun s j n =>
    Finset.univ.sup' ne (fun i => transMat a (s + n) s j i)
  let rowMin : ℕ → Fin m → ℕ → ℝ := fun s j n =>
    Finset.univ.inf' ne (fun i => transMat a (s + n) s j i)
  have hstep_mm : ∀ s j n,
      rowMin s j n ≤ rowMin s j (n + 1) ∧ rowMax s j (n + 1) ≤ rowMax s j n := by
    intro s j n
    have hmul : (fun i => transMat a (s + (n + 1)) s j i)
        = (fun i => ∑ u, transMat a (s + n) s j u * weightMat a (s + n + 1) u i) := by
      funext i
      rw [show s + (n + 1) = (s + n) + 1 by omega, transMat_succ a (by omega), Matrix.mul_apply]
    have hst := row_spread_step hm0 (fun i => transMat a (s + n) s j i)
      (weightMat a (s + n + 1)) (fun u v => ha (s + n + 1) v u) (fun v => hr (s + n + 1) v)
    dsimp only at hst
    rw [← hmul] at hst
    exact hst
  have hanti : ∀ s j, Antitone (rowMax s j) := by
    intro s j
    exact antitone_nat_of_succ_le (fun n => (hstep_mm s j n).2)
  have hmono : ∀ s j, Monotone (rowMin s j) := by
    intro s j
    exact monotone_nat_of_le_succ (fun n => (hstep_mm s j n).1)
  have hmin_le_max : ∀ s j n, rowMin s j n ≤ rowMax s j n := by
    intro s j n
    exact (Finset.inf'_le (fun i => transMat a (s + n) s j i) (Finset.mem_univ (⟨0, hm0⟩ : Fin m))).trans
      (Finset.le_sup' (fun i => transMat a (s + n) s j i) (Finset.mem_univ (⟨0, hm0⟩ : Fin m)))
  have hnn_min : ∀ s j n, 0 ≤ rowMin s j n := by
    intro s j n
    apply Finset.le_inf' ne
    intro i _
    exact transMat_nonneg a ha (by omega) j i
  have hle1_max : ∀ s j n, rowMax s j n ≤ 1 := by
    intro s j n
    apply Finset.sup'_le ne
    intro i _
    exact transMat_le_one a ha hr (by omega) j i
  have hblock_spread : ∀ s j q, rowMax s j (q * B0) - rowMin s j (q * B0) ≤ (1 - η ^ B0) ^ q := by
    intro s j q
    induction q with
    | zero =>
      simp only [Nat.zero_mul, pow_zero]
      linarith [hnn_min s j 0, hle1_max s j 0]
    | succ q ih =>
      have hmul : (fun i => transMat a (s + (q + 1) * B0) s j i)
          = (fun i => ∑ u, transMat a (s + q * B0) s j u *
              transMat a (s + (q + 1) * B0) (s + q * B0 + 1) u i) := by
        funext i
        have h1 : s ≤ s + q * B0 := by omega
        have h2 : s + q * B0 < s + (q + 1) * B0 := by
          have : (q + 1) * B0 = q * B0 + B0 := Nat.succ_mul q B0
          omega
        rw [transMat_mul a h1 h2, Matrix.mul_apply]
      have hidx : s + (q + 1) * B0 = (s + q * B0 + 1) + B0 - 1 := by
        have : (q + 1) * B0 = q * B0 + B0 := Nat.succ_mul q B0
        omega
      have hPge : ∀ u v, η ^ B0 ≤ transMat a (s + (q + 1) * B0) (s + q * B0 + 1) u v := by
        intro u v
        rw [hidx]
        exact transMat_full_block_ge hm a η B hη0 hdiag hpos ha hconn hB hbound
          (s + q * B0 + 1) u v
      have hPnn : ∀ u v, 0 ≤ transMat a (s + (q + 1) * B0) (s + q * B0 + 1) u v :=
        fun u v => transMat_nonneg a ha (by
          have : (q + 1) * B0 = q * B0 + B0 := Nat.succ_mul q B0
          omega) u v
      have hPcol : ∀ v, ∑ u, transMat a (s + (q + 1) * B0) (s + q * B0 + 1) u v = 1 :=
        fun v => transMat_col_sum a hr (by
          have : (q + 1) * B0 = q * B0 + B0 := Nat.succ_mul q B0
          omega) v
      have hcon := row_spread_contract hm0 (fun i => transMat a (s + q * B0) s j i)
        (transMat a (s + (q + 1) * B0) (s + q * B0 + 1)) (η ^ B0) hPnn hPcol hPge
      have hcon' : rowMax s j ((q + 1) * B0) - rowMin s j ((q + 1) * B0)
          ≤ (1 - η ^ B0) * (rowMax s j (q * B0) - rowMin s j (q * B0)) := by
        dsimp only at hcon
        rw [← hmul] at hcon
        exact hcon
      calc rowMax s j ((q + 1) * B0) - rowMin s j ((q + 1) * B0)
          ≤ (1 - η ^ B0) * (rowMax s j (q * B0) - rowMin s j (q * B0)) := hcon'
        _ ≤ (1 - η ^ B0) * (1 - η ^ B0) ^ q := mul_le_mul_of_nonneg_left ih h1m_pos.le
        _ = (1 - η ^ B0) ^ (q + 1) := by rw [pow_succ']
  let φ : ℕ → Fin m → ℝ := fun s j => ⨅ n, rowMax s j n
  have hbdd : ∀ s j, BddBelow (Set.range (rowMax s j)) := by
    intro s j
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hnn_min s j n).trans (hmin_le_max s j n)
  have hφ_le : ∀ s j n, φ s j ≤ rowMax s j n :=
    fun s j n => ciInf_le (hbdd s j) n
  have hmin_le_φ : ∀ s j n, rowMin s j n ≤ φ s j := by
    intro s j n
    have htend : Filter.Tendsto (rowMax s j) Filter.atTop (nhds (φ s j)) :=
      tendsto_atTop_ciInf (hanti s j) (hbdd s j)
    exact ge_of_tendsto htend (Filter.eventually_atTop.2 ⟨n, fun p hp =>
      (hmono s j hp).trans (hmin_le_max s j p)⟩)
  have hrate : ∀ s k, s ≤ k → ∀ i j,
      |transMat a k s j i - φ s j| ≤
        2 * ((1 + η ^ (-(((m - 1) * B : ℕ) : ℤ))) / (1 - η ^ ((m - 1) * B))) *
          (1 - η ^ ((m - 1) * B)) ^ (((k : ℝ) - (s : ℝ)) / (((m - 1) * B : ℕ) : ℝ)) := by
    intro s k hsk i j
    let n := k - s
    have hkn : s + n = k := by omega
    let q := n / B0
    have hqle : q * B0 ≤ n := Nat.div_mul_le_self n B0
    have hmem_min : rowMin s j n ≤ transMat a k s j i := by
      rw [← hkn]
      exact Finset.inf'_le (fun l => transMat a (s + n) s j l) (Finset.mem_univ i)
    have hmem_max : transMat a k s j i ≤ rowMax s j n := by
      rw [← hkn]
      exact Finset.le_sup' (fun l => transMat a (s + n) s j l) (Finset.mem_univ i)
    have habs : |transMat a k s j i - φ s j| ≤ rowMax s j n - rowMin s j n := by
      rw [abs_le]
      constructor
      · linarith [hmem_min, hφ_le s j n]
      · linarith [hmem_max, hmin_le_φ s j n]
    have hspr : rowMax s j n - rowMin s j n ≤ (1 - η ^ B0) ^ q := by
      have h1 := hanti s j hqle
      have h2 := hmono s j hqle
      linarith [hblock_spread s j q]
    have hB0R : (0 : ℝ) < (B0 : ℝ) := by exact_mod_cast hB0pos
    have hexp : ((k : ℝ) - (s : ℝ)) / (B0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
      have hlt : n < (q + 1) * B0 := by
        have h1 : B0 * q + n % B0 = n := Nat.div_add_mod n B0
        have h2 : n % B0 < B0 := Nat.mod_lt n hB0pos
        have h3 : (q + 1) * B0 = B0 * q + B0 := by ring
        omega
      have hltR : (n : ℝ) < ((q + 1 : ℕ) : ℝ) * (B0 : ℝ) := by
        exact_mod_cast hlt
      have hks : (k : ℝ) - (s : ℝ) = (n : ℝ) := by
        have : (n : ℝ) = ((k - s : ℕ) : ℝ) := rfl
        rw [this, Nat.cast_sub hsk]
      rw [hks, div_le_iff₀ hB0R]
      linarith
    have hrpow : (1 - η ^ B0) ^ (q + 1) ≤ (1 - η ^ B0) ^ (((k : ℝ) - (s : ℝ)) / (B0 : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge h1m_pos h1m_le hexp
    have hq_rpow : (1 - η ^ B0) ^ q
        ≤ (1 / (1 - η ^ B0)) * (1 - η ^ B0) ^ (((k : ℝ) - (s : ℝ)) / (B0 : ℝ)) := by
      have hmul : (1 - η ^ B0) * (1 - η ^ B0) ^ q ≤ (1 - η ^ B0) ^ (((k : ℝ) - (s : ℝ)) / (B0 : ℝ)) := by
        rwa [← pow_succ']
      rw [one_div, inv_mul_eq_div, le_div_iff₀ h1m_pos]
      linarith
    have hconst : 1 / (1 - η ^ B0) ≤ 2 * ((1 + η ^ (-(B0 : ℤ))) / (1 - η ^ B0)) := by
      have hinv_pos : 0 < η ^ (-(B0 : ℤ)) := by
        rw [zpow_neg, zpow_natCast]
        exact inv_pos.2 hηB0pos
      have hnum : 1 ≤ 2 * (1 + η ^ (-(B0 : ℤ))) := by linarith
      rw [show 2 * ((1 + η ^ (-(B0 : ℤ))) / (1 - η ^ B0)) = (2 * (1 + η ^ (-(B0 : ℤ)))) / (1 - η ^ B0) by ring]
      exact div_le_div_of_nonneg_right hnum h1m_pos.le
    have hrpow_nn : 0 ≤ (1 - η ^ B0) ^ (((k : ℝ) - (s : ℝ)) / (B0 : ℝ)) :=
      Real.rpow_nonneg h1m_pos.le _
    calc |transMat a k s j i - φ s j|
        ≤ rowMax s j n - rowMin s j n := habs
      _ ≤ (1 - η ^ B0) ^ q := hspr
      _ ≤ (1 / (1 - η ^ B0)) * (1 - η ^ B0) ^ (((k : ℝ) - (s : ℝ)) / (B0 : ℝ)) := hq_rpow
      _ ≤ 2 * ((1 + η ^ (-(B0 : ℤ))) / (1 - η ^ B0)) *
            (1 - η ^ B0) ^ (((k : ℝ) - (s : ℝ)) / (B0 : ℝ)) :=
          mul_le_mul_of_nonneg_right hconst hrpow_nn
  refine ⟨φ, ?_, ?_, hrate⟩
  · intro s j
    exact (hnn_min s j 0).trans (hmin_le_φ s j 0)
  · intro s
    let i0 : Fin m := ⟨0, hm0⟩
    have htend_j : ∀ j : Fin m,
        Filter.Tendsto (fun n => transMat a (s + n) s j i0) Filter.atTop (nhds (φ s j)) := by
      intro j
      have htmax : Filter.Tendsto (rowMax s j) Filter.atTop (nhds (φ s j)) :=
        tendsto_atTop_ciInf (hanti s j) (hbdd s j)
      have hdiff0 : Filter.Tendsto (fun n => rowMax s j n - rowMin s j n) Filter.atTop (nhds 0) := by
        have hbeta : Filter.Tendsto (fun n : ℕ => (1 / (1 - η ^ B0)) * ((1 - η ^ B0) ^ ((1 : ℝ) / (B0 : ℝ))) ^ n)
            Filter.atTop (nhds 0) := by
          have hb0 : 0 ≤ (1 - η ^ B0) ^ ((1 : ℝ) / (B0 : ℝ)) := Real.rpow_nonneg h1m_pos.le _
          have hb1 : (1 - η ^ B0) ^ ((1 : ℝ) / (B0 : ℝ)) < 1 :=
            Real.rpow_lt_one h1m_pos.le (by linarith) (by positivity)
          have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1
          simpa using h0.const_mul (1 / (1 - η ^ B0))
        refine squeeze_zero (fun n => by linarith [hmin_le_max s j n]) (fun n => ?_) hbeta
        let q := n / B0
        have hqle : q * B0 ≤ n := Nat.div_mul_le_self n B0
        have h1 : rowMax s j n - rowMin s j n ≤ (1 - η ^ B0) ^ q := by
          linarith [hanti s j hqle, hmono s j hqle, hblock_spread s j q]
        have hB0R : (0 : ℝ) < (B0 : ℝ) := by exact_mod_cast hB0pos
        have hexp : (n : ℝ) / (B0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
          have hlt : n < (q + 1) * B0 := by
            have hdiv : B0 * q + n % B0 = n := Nat.div_add_mod n B0
            have hmod : n % B0 < B0 := Nat.mod_lt n hB0pos
            have hmul : (q + 1) * B0 = B0 * q + B0 := by ring
            omega
          have hltR : (n : ℝ) < ((q + 1 : ℕ) : ℝ) * (B0 : ℝ) := by exact_mod_cast hlt
          rw [div_le_iff₀ hB0R]; linarith
        have h2 : (1 - η ^ B0) ^ (q + 1) ≤ (1 - η ^ B0) ^ ((n : ℝ) / (B0 : ℝ)) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge h1m_pos h1m_le hexp
        have h3 : (1 - η ^ B0) ^ ((n : ℝ) / (B0 : ℝ))
            = ((1 - η ^ B0) ^ ((1 : ℝ) / (B0 : ℝ))) ^ n := by
          rw [← Real.rpow_natCast ((1 - η ^ B0) ^ ((1 : ℝ) / (B0 : ℝ))) n,
            ← Real.rpow_mul h1m_pos.le]
          congr 1; ring
        rw [← h3]
        have h4 : (1 - η ^ B0) * (1 - η ^ B0) ^ q ≤ (1 - η ^ B0) ^ ((n : ℝ) / (B0 : ℝ)) := by
          rwa [← pow_succ']
        rw [one_div, inv_mul_eq_div]
        exact h1.trans ((le_div_iff₀ h1m_pos).2 (by linarith))
      have htmin : Filter.Tendsto (rowMin s j) Filter.atTop (nhds (φ s j)) := by
        have : rowMin s j = fun n => rowMax s j n - (rowMax s j n - rowMin s j n) := by
          funext n; ring
        rw [this]
        simpa using htmax.sub hdiff0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le htmin htmax
        (fun n => Finset.inf'_le (fun l => transMat a (s + n) s j l) (Finset.mem_univ i0))
        (fun n => Finset.le_sup' (fun l => transMat a (s + n) s j l) (Finset.mem_univ i0))
    have hsum_tend : Filter.Tendsto (fun n => ∑ j, transMat a (s + n) s j i0)
        Filter.atTop (nhds (∑ j, φ s j)) :=
      tendsto_finsetSum Finset.univ (fun j _ => htend_j j)
    have hsum_const : (fun n => ∑ j, transMat a (s + n) s j i0) = fun _ => (1 : ℝ) := by
      funext n
      exact transMat_col_sum a hr (by omega) i0
    rw [hsum_const] at hsum_tend
    exact tendsto_nhds_unique hsum_tend tendsto_const_nhds

def claim_15 : Prop :=
  ∀ (m : ℕ) (_hm : 2 ≤ m) (a : ℕ → Fin m → Fin m → ℝ) (η : ℝ) (B : ℕ),
    0 < η → η < 1 →
    (∀ k i, η ≤ a k i i) →
    (∀ k i j, 0 < a k i j → η ≤ a k i j) →
    (∀ k i j, 0 ≤ a k i j) →
    (∀ k i, ∑ j, a k i j = 1) →
    (∀ k j, ∑ i, a k i j = 1) →
    (∀ j i, Relation.ReflTransGen (infEdge a) j i) →
    1 ≤ B →
    (∀ j i, infEdge a j i → ∀ k, ∃ t, k ≤ t ∧ t < k + B ∧ 0 < a t i j) →
    ∀ s k, s ≤ k → ∀ i j,
      |transMat a k s j i - (1 : ℝ) / (m : ℝ)| ≤
        2 * ((1 + η ^ (-(((m - 1) * B : ℕ) : ℤ))) / (1 - η ^ ((m - 1) * B))) *
          (1 - η ^ ((m - 1) * B)) ^ (((k : ℝ) - (s : ℝ)) / (((m - 1) * B : ℕ) : ℝ))

theorem prove_claim_15 : claim_15 := by
  intro m hm a η B hη0 hη1 hdiag hpos ha hr hc hconn hB hbound s k hsk i j
  obtain ⟨φ, _hφnn, _hφsum, hrate⟩ :=
    prove_claim_16 m hm a η B hη0 hη1 hdiag hpos ha hr hconn hB hbound
  let B0 : ℕ := (m - 1) * B
  have hB0pos : 0 < B0 := Nat.mul_pos (by omega) (by omega)
  have hηB0pos : 0 < η ^ B0 := pow_pos hη0 B0
  have hηB0lt : η ^ B0 < 1 := pow_lt_one₀ hη0.le hη1 (by omega)
  have h1m_pos : 0 < 1 - η ^ B0 := by linarith
  have hφ_eq : φ s j = (1 : ℝ) / (m : ℝ) := by
    let C : ℝ := 2 * ((1 + η ^ (-(B0 : ℤ))) / (1 - η ^ B0))
    let β : ℝ := (1 - η ^ B0) ^ ((1 : ℝ) / (B0 : ℝ))
    have hβ0 : 0 ≤ β := Real.rpow_nonneg h1m_pos.le _
    have hβ1 : β < 1 := Real.rpow_lt_one h1m_pos.le (by linarith) (by positivity)
    have htend_i : ∀ l : Fin m,
        Filter.Tendsto (fun n => transMat a (s + n) s j l) Filter.atTop (nhds (φ s j)) := by
      intro l
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound0 : Filter.Tendsto (fun n : ℕ => C * β ^ n) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).const_mul C
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hbound0
      have hrn := hrate s (s + n) (by omega) l j
      have hexp : (((s + n : ℕ) : ℝ) - (s : ℝ)) / (B0 : ℝ) = ((1 : ℝ) / (B0 : ℝ)) * (n : ℝ) := by
        push_cast; ring
      have hrpow : (1 - η ^ B0) ^ ((((s + n : ℕ) : ℝ) - (s : ℝ)) / (B0 : ℝ)) = β ^ n := by
        rw [hexp, Real.rpow_mul h1m_pos.le, Real.rpow_natCast]
      rw [Real.norm_eq_abs, ← hrpow]
      exact hrn
    have hsum_tend : Filter.Tendsto (fun n => ∑ l, transMat a (s + n) s j l)
        Filter.atTop (nhds (∑ _l : Fin m, φ s j)) :=
      tendsto_finsetSum Finset.univ (fun l _ => htend_i l)
    have hsum_const : (fun n => ∑ l, transMat a (s + n) s j l) = fun _ => (1 : ℝ) := by
      funext n
      exact transMat_row_sum a hc (by omega) j
    rw [hsum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_tend
    have hm1 : (m : ℝ) * φ s j = 1 := tendsto_nhds_unique hsum_tend tendsto_const_nhds
    have hmpos : (m : ℝ) ≠ 0 := by positivity
    field_simp [hmpos]
    linarith
  rw [← hφ_eq]
  exact hrate s k hsk i j

theorem avg_w_eq_avg_x {n m : ℕ} (a : Fin m → Fin m → ℝ)
    (x w : Fin m → EuclideanSpace ℝ (Fin n))
    (hw : ∀ i, w i = ∑ j, a i j • x j) (hc : ∀ j, ∑ i, a i j = 1) :
    avg n m w = avg n m x := by
  simp only [avg]
  congr 1
  calc ∑ i, w i = ∑ i, ∑ j, a i j • x j := Finset.sum_congr rfl (fun i _ => hw i)
    _ = ∑ j, ∑ i, a i j • x j := Finset.sum_comm
    _ = ∑ j, (∑ i, a i j) • x j := Finset.sum_congr rfl (fun j _ => (Finset.sum_smul).symm)
    _ = ∑ j, x j := Finset.sum_congr rfl (fun j _ => by rw [hc j, one_smul])

theorem perturbed_evol {n m : ℕ} (a : ℕ → Fin m → Fin m → ℝ)
    (x p : ℕ → Fin m → EuclideanSpace ℝ (Fin n))
    (hrec : ∀ k i, x (k + 1) i = (∑ j, a k i j • x k j) + p k i) :
    ∀ s k, s ≤ k → ∀ i,
      x (k + 1) i = (∑ j, transMat a k s j i • x s j)
        + (∑ r ∈ Finset.Icc (s + 1) k, ∑ j, transMat a k r j i • p (r - 1) j)
        + p k i := by
  intro s k hsk
  induction k, hsk using Nat.le_induction with
  | base =>
    intro i
    have hempty : Finset.Icc (s + 1) s = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, add_zero, hrec s i]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [transMat_self]
    rfl
  | succ k hsk ih =>
    intro i
    rw [hrec (k + 1) i]
    have hsplit : ∑ l, a (k + 1) i l • x (k + 1) l
        = (∑ l, a (k + 1) i l • ∑ j, transMat a k s j l • x s j)
          + (∑ l, a (k + 1) i l • ∑ r ∈ Finset.Icc (s + 1) k, ∑ j, transMat a k r j l • p (r - 1) j)
          + (∑ l, a (k + 1) i l • p k l) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      rw [ih l, smul_add, smul_add]
    have hterm1 : ∑ l, a (k + 1) i l • ∑ j, transMat a k s j l • x s j
        = ∑ j, transMat a (k + 1) s j i • x s j := by
      calc ∑ l, a (k + 1) i l • ∑ j, transMat a k s j l • x s j
          = ∑ l, ∑ j, (transMat a k s j l * a (k + 1) i l) • x s j := by
            apply Finset.sum_congr rfl
            intro l _
            rw [Finset.smul_sum]
            apply Finset.sum_congr rfl
            intro j _
            rw [smul_smul, mul_comm]
        _ = ∑ j, ∑ l, (transMat a k s j l * a (k + 1) i l) • x s j := Finset.sum_comm
        _ = ∑ j, (∑ l, transMat a k s j l * a (k + 1) i l) • x s j :=
            Finset.sum_congr rfl (fun j _ => (Finset.sum_smul).symm)
        _ = ∑ j, transMat a (k + 1) s j i • x s j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [transMat_succ a hsk, Matrix.mul_apply]
            rfl
    have hterm2 : ∑ l, a (k + 1) i l • ∑ r ∈ Finset.Icc (s + 1) k, ∑ j, transMat a k r j l • p (r - 1) j
        = ∑ r ∈ Finset.Icc (s + 1) k, ∑ j, transMat a (k + 1) r j i • p (r - 1) j := by
      calc ∑ l, a (k + 1) i l • ∑ r ∈ Finset.Icc (s + 1) k, ∑ j, transMat a k r j l • p (r - 1) j
          = ∑ l, ∑ r ∈ Finset.Icc (s + 1) k, a (k + 1) i l • ∑ j, transMat a k r j l • p (r - 1) j :=
            Finset.sum_congr rfl (fun l _ => Finset.smul_sum)
        _ = ∑ r ∈ Finset.Icc (s + 1) k, ∑ l, a (k + 1) i l • ∑ j, transMat a k r j l • p (r - 1) j :=
            Finset.sum_comm
        _ = ∑ r ∈ Finset.Icc (s + 1) k, ∑ j, transMat a (k + 1) r j i • p (r - 1) j := by
            apply Finset.sum_congr rfl
            intro r hr
            have hrk : r ≤ k := (Finset.mem_Icc.1 hr).2
            calc ∑ l, a (k + 1) i l • ∑ j, transMat a k r j l • p (r - 1) j
                = ∑ l, ∑ j, (transMat a k r j l * a (k + 1) i l) • p (r - 1) j := by
                  apply Finset.sum_congr rfl
                  intro l _
                  rw [Finset.smul_sum]
                  apply Finset.sum_congr rfl
                  intro j _
                  rw [smul_smul, mul_comm]
              _ = ∑ j, ∑ l, (transMat a k r j l * a (k + 1) i l) • p (r - 1) j := Finset.sum_comm
              _ = ∑ j, (∑ l, transMat a k r j l * a (k + 1) i l) • p (r - 1) j :=
                  Finset.sum_congr rfl (fun j _ => (Finset.sum_smul).symm)
              _ = ∑ j, transMat a (k + 1) r j i • p (r - 1) j := by
                  apply Finset.sum_congr rfl
                  intro j _
                  rw [transMat_succ a hrk, Matrix.mul_apply]
                  rfl
    have hterm3 : ∑ l, a (k + 1) i l • p k l
        = ∑ j, transMat a (k + 1) (k + 1) j i • p ((k + 1) - 1) j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [transMat_self]
      rfl
    have hIcc : Finset.Icc (s + 1) (k + 1) = insert (k + 1) (Finset.Icc (s + 1) k) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc (s + 1) k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, hterm1, hterm2, hterm3, hIcc, Finset.sum_insert hnotmem]
    abel

theorem avg_evol {n m : ℕ} (a : ℕ → Fin m → Fin m → ℝ)
    (x p : ℕ → Fin m → EuclideanSpace ℝ (Fin n))
    (hrec : ∀ k i, x (k + 1) i = (∑ j, a k i j • x k j) + p k i)
    (hc : ∀ k j, ∑ i, a k i j = 1) :
    ∀ s k, s ≤ k →
      avg n m (x (k + 1)) = avg n m (x s)
        + (∑ r ∈ Finset.Icc (s + 1) k, ((m : ℝ)⁻¹ • ∑ j, p (r - 1) j))
        + ((m : ℝ)⁻¹ • ∑ j, p k j) := by
  intro s k hsk
  have hstep : ∀ t, avg n m (x (t + 1)) = avg n m (x t) + (m : ℝ)⁻¹ • ∑ j, p t j := by
    intro t
    simp only [avg]
    rw [← smul_add]
    congr 1
    calc ∑ i, x (t + 1) i
        = ∑ i, ((∑ j, a t i j • x t j) + p t i) := Finset.sum_congr rfl (fun i _ => hrec t i)
      _ = (∑ i, ∑ j, a t i j • x t j) + ∑ i, p t i := Finset.sum_add_distrib
      _ = (∑ j, ∑ i, a t i j • x t j) + ∑ i, p t i := by rw [Finset.sum_comm]
      _ = (∑ j, (∑ i, a t i j) • x t j) + ∑ i, p t i := by
          congr 1
          exact Finset.sum_congr rfl (fun j _ => (Finset.sum_smul).symm)
      _ = (∑ j, x t j) + ∑ i, p t i := by
          congr 1
          exact Finset.sum_congr rfl (fun j _ => by rw [hc t j, one_smul])
  induction k, hsk using Nat.le_induction with
  | base =>
    have hempty : Finset.Icc (s + 1) s = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, add_zero, hstep s]
  | succ k hsk ih =>
    have hIcc : Finset.Icc (s + 1) (k + 1) = insert (k + 1) (Finset.Icc (s + 1) k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc (s + 1) k := by
      simp only [Finset.mem_Icc]; omega
    rw [hstep (k + 1), ih, hIcc, Finset.sum_insert hnotmem]
    simp only [Nat.add_sub_cancel]
    abel

theorem perturbed_avg_dist_le {n m : ℕ} (hm : 0 < m) (a : ℕ → Fin m → Fin m → ℝ)
    (x p : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) (C β : ℝ)
    (hrec : ∀ k i, x (k + 1) i = (∑ j, a k i j • x k j) + p k i)
    (hc : ∀ k j, ∑ i, a k i j = 1)
    (hrate : ∀ s k, s ≤ k → ∀ i j, |transMat a k s j i - (1 : ℝ) / (m : ℝ)| ≤ C * β ^ (k - s))
    (s k : ℕ) (hsk : s ≤ k) (i : Fin m) :
    ‖x (k + 1) i - avg n m (x (k + 1))‖
      ≤ C * β ^ (k - s) * (∑ j, ‖x s j‖)
        + C * (∑ r ∈ Finset.Icc (s + 1) k, β ^ (k - r) * (∑ j, ‖p (r - 1) j‖))
        + ‖p k i‖ + (m : ℝ)⁻¹ * (∑ j, ‖p k j‖) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hdiff : x (k + 1) i - avg n m (x (k + 1))
      = (∑ j, (transMat a k s j i - (1 : ℝ) / (m : ℝ)) • x s j)
        + (∑ r ∈ Finset.Icc (s + 1) k,
            ∑ j, (transMat a k r j i - (1 : ℝ) / (m : ℝ)) • p (r - 1) j)
        + (p k i - (m : ℝ)⁻¹ • ∑ j, p k j) := by
    rw [perturbed_evol a x p hrec s k hsk i, avg_evol a x p hrec hc s k hsk]
    have h1 : (∑ j, transMat a k s j i • x s j) - avg n m (x s)
        = ∑ j, (transMat a k s j i - (1 : ℝ) / (m : ℝ)) • x s j := by
      simp only [avg, Finset.smul_sum, ← Finset.sum_sub_distrib, sub_smul, one_div]
    have h2 : (∑ r ∈ Finset.Icc (s + 1) k, ∑ j, transMat a k r j i • p (r - 1) j)
          - (∑ r ∈ Finset.Icc (s + 1) k, (m : ℝ)⁻¹ • ∑ j, p (r - 1) j)
        = ∑ r ∈ Finset.Icc (s + 1) k,
            ∑ j, (transMat a k r j i - (1 : ℝ) / (m : ℝ)) • p (r - 1) j := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, sub_smul, one_div]
    calc (∑ j, transMat a k s j i • x s j)
          + (∑ r ∈ Finset.Icc (s + 1) k, ∑ j, transMat a k r j i • p (r - 1) j) + p k i
          - (avg n m (x s) + (∑ r ∈ Finset.Icc (s + 1) k, (m : ℝ)⁻¹ • ∑ j, p (r - 1) j)
            + (m : ℝ)⁻¹ • ∑ j, p k j)
        = ((∑ j, transMat a k s j i • x s j) - avg n m (x s))
          + ((∑ r ∈ Finset.Icc (s + 1) k, ∑ j, transMat a k r j i • p (r - 1) j)
            - (∑ r ∈ Finset.Icc (s + 1) k, (m : ℝ)⁻¹ • ∑ j, p (r - 1) j))
          + (p k i - (m : ℝ)⁻¹ • ∑ j, p k j) := by abel
      _ = _ := by rw [h1, h2]
  have hb1 : ‖∑ j, (transMat a k s j i - (1 : ℝ) / (m : ℝ)) • x s j‖
      ≤ C * β ^ (k - s) * (∑ j, ‖x s j‖) := by
    calc ‖∑ j, (transMat a k s j i - (1 : ℝ) / (m : ℝ)) • x s j‖
        ≤ ∑ j, ‖(transMat a k s j i - (1 : ℝ) / (m : ℝ)) • x s j‖ := norm_sum_le _ _
      _ = ∑ j, |transMat a k s j i - (1 : ℝ) / (m : ℝ)| * ‖x s j‖ := by
          apply Finset.sum_congr rfl; intro j _; rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j, (C * β ^ (k - s)) * ‖x s j‖ := by
          apply Finset.sum_le_sum; intro j _
          exact mul_le_mul_of_nonneg_right (hrate s k hsk i j) (norm_nonneg _)
      _ = C * β ^ (k - s) * (∑ j, ‖x s j‖) := by rw [Finset.mul_sum]
  have hb2 : ‖∑ r ∈ Finset.Icc (s + 1) k,
        ∑ j, (transMat a k r j i - (1 : ℝ) / (m : ℝ)) • p (r - 1) j‖
      ≤ C * (∑ r ∈ Finset.Icc (s + 1) k, β ^ (k - r) * (∑ j, ‖p (r - 1) j‖)) := by
    calc ‖∑ r ∈ Finset.Icc (s + 1) k,
            ∑ j, (transMat a k r j i - (1 : ℝ) / (m : ℝ)) • p (r - 1) j‖
        ≤ ∑ r ∈ Finset.Icc (s + 1) k,
            ‖∑ j, (transMat a k r j i - (1 : ℝ) / (m : ℝ)) • p (r - 1) j‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.Icc (s + 1) k, (C * β ^ (k - r)) * (∑ j, ‖p (r - 1) j‖) := by
          apply Finset.sum_le_sum
          intro r hr
          have hrk : r ≤ k := (Finset.mem_Icc.1 hr).2
          calc ‖∑ j, (transMat a k r j i - (1 : ℝ) / (m : ℝ)) • p (r - 1) j‖
              ≤ ∑ j, ‖(transMat a k r j i - (1 : ℝ) / (m : ℝ)) • p (r - 1) j‖ := norm_sum_le _ _
            _ = ∑ j, |transMat a k r j i - (1 : ℝ) / (m : ℝ)| * ‖p (r - 1) j‖ := by
                apply Finset.sum_congr rfl; intro j _; rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ∑ j, (C * β ^ (k - r)) * ‖p (r - 1) j‖ := by
                apply Finset.sum_le_sum; intro j _
                exact mul_le_mul_of_nonneg_right (hrate r k hrk i j) (norm_nonneg _)
            _ = (C * β ^ (k - r)) * (∑ j, ‖p (r - 1) j‖) := by rw [Finset.mul_sum]
      _ = C * (∑ r ∈ Finset.Icc (s + 1) k, β ^ (k - r) * (∑ j, ‖p (r - 1) j‖)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r _; ring
  have hb3 : ‖p k i - (m : ℝ)⁻¹ • ∑ j, p k j‖ ≤ ‖p k i‖ + (m : ℝ)⁻¹ * (∑ j, ‖p k j‖) := by
    calc ‖p k i - (m : ℝ)⁻¹ • ∑ j, p k j‖
        ≤ ‖p k i‖ + ‖(m : ℝ)⁻¹ • ∑ j, p k j‖ := norm_sub_le _ _
      _ = ‖p k i‖ + (m : ℝ)⁻¹ * ‖∑ j, p k j‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ ‖p k i‖ + (m : ℝ)⁻¹ * (∑ j, ‖p k j‖) := by
          gcongr
          exact norm_sum_le _ _
  rw [hdiff]
  have htri1 := norm_add_le
    ((∑ j, (transMat a k s j i - (1 : ℝ) / (m : ℝ)) • x s j)
      + (∑ r ∈ Finset.Icc (s + 1) k,
          ∑ j, (transMat a k r j i - (1 : ℝ) / (m : ℝ)) • p (r - 1) j))
    (p k i - (m : ℝ)⁻¹ • ∑ j, p k j)
  have htri2 := norm_add_le
    (∑ j, (transMat a k s j i - (1 : ℝ) / (m : ℝ)) • x s j)
    (∑ r ∈ Finset.Icc (s + 1) k,
      ∑ j, (transMat a k r j i - (1 : ℝ) / (m : ℝ)) • p (r - 1) j)
  linarith

theorem transMat_geom_rate {m : ℕ} (hm : 2 ≤ m) (a : ℕ → Fin m → Fin m → ℝ)
    (η : ℝ) (B : ℕ) (hη0 : 0 < η) (hη1 : η < 1)
    (hdiag : ∀ k i, η ≤ a k i i) (hpos : ∀ k i j, 0 < a k i j → η ≤ a k i j)
    (ha : ∀ k i j, 0 ≤ a k i j) (hr : ∀ k i, ∑ j, a k i j = 1) (hc : ∀ k j, ∑ i, a k i j = 1)
    (hconn : ∀ j i, Relation.ReflTransGen (infEdge a) j i) (hB : 1 ≤ B)
    (hbound : ∀ j i, infEdge a j i → ∀ k, ∃ t, k ≤ t ∧ t < k + B ∧ 0 < a t i j) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ β < 1 ∧
      ∀ s k, s ≤ k → ∀ i j, |transMat a k s j i - (1 : ℝ) / (m : ℝ)| ≤ C * β ^ (k - s) := by
  let B0 : ℕ := (m - 1) * B
  have hB0pos : 0 < B0 := Nat.mul_pos (by omega) (by omega)
  have hηB0pos : 0 < η ^ B0 := pow_pos hη0 B0
  have hηB0lt : η ^ B0 < 1 := pow_lt_one₀ hη0.le hη1 (by omega)
  have h1m_pos : 0 < 1 - η ^ B0 := by linarith
  let C : ℝ := 2 * ((1 + η ^ (-(B0 : ℤ))) / (1 - η ^ B0))
  let β : ℝ := (1 - η ^ B0) ^ ((1 : ℝ) / (B0 : ℝ))
  have hCpos : 0 < C := by
    have hinv : 0 < η ^ (-(B0 : ℤ)) := by rw [zpow_neg, zpow_natCast]; exact inv_pos.2 hηB0pos
    dsimp only [C]; positivity
  have hβpos : 0 < β := Real.rpow_pos_of_pos h1m_pos _
  have hβlt : β < 1 := Real.rpow_lt_one h1m_pos.le (by linarith) (by positivity)
  refine ⟨C, β, hCpos, hβpos, hβlt, fun s k hsk i j => ?_⟩
  have h15 := prove_claim_15 m hm a η B hη0 hη1 hdiag hpos ha hr hc hconn hB hbound s k hsk i j
  have hks : ((k : ℝ) - (s : ℝ)) / (B0 : ℝ) = ((1 : ℝ) / (B0 : ℝ)) * ((k - s : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsk]; ring
  have hrpow : (1 - η ^ B0) ^ (((k : ℝ) - (s : ℝ)) / (B0 : ℝ)) = β ^ (k - s) := by
    rw [hks, Real.rpow_mul h1m_pos.le, Real.rpow_natCast]
  simpa only [C, B0, hrpow] using h15

theorem conv_zero_of_tendsto_zero {b : ℝ} {γ : ℕ → ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hγnn : ∀ k, 0 ≤ γ k) (hγ0 : Filter.Tendsto γ Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => ∑ r ∈ Finset.Icc 1 k, b ^ (k - r) * γ (r - 1))
      Filter.atTop (nhds 0) := by
  let g : ℕ → ℝ := fun l => γ l + (l + 1 : ℝ)⁻¹
  have hgpos : ∀ l, 0 < g l := fun l => by
    dsimp only [g]
    have h1 : 0 ≤ γ l := hγnn l
    have h2 : (0 : ℝ) < ((l : ℝ) + 1)⁻¹ := by positivity
    linarith
  have hg0 : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun l : ℕ => ((l : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [g] using hγ0.add hinv
  have h7 := prove_claim_7 b g hb0 hb1 hgpos hg0
  have h7' : Filter.Tendsto (fun k => ∑ l ∈ Finset.range (k + 1), b ^ (k - l) * g l)
      Filter.atTop (nhds 0) := h7
  have h7mul : Filter.Tendsto (fun k => b⁻¹ * (∑ l ∈ Finset.range (k + 1), b ^ (k - l) * g l))
      Filter.atTop (nhds 0) := by simpa using h7'.const_mul b⁻¹
  refine squeeze_zero (fun k => Finset.sum_nonneg (fun r _ => mul_nonneg (pow_nonneg hb0.le _) (hγnn _)))
    (fun k => ?_) h7mul
  cases k with
  | zero =>
    simp only [show Finset.Icc 1 0 = ∅ from Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have : 0 ≤ ∑ l ∈ Finset.range 1, b ^ (0 - l) * g l :=
      Finset.sum_nonneg (fun l _ => mul_nonneg (pow_nonneg hb0.le _) (hgpos l).le)
    positivity
  | succ k =>
    have hshift : ∑ r ∈ Finset.Icc 1 (k + 1), b ^ (k + 1 - r) * γ (r - 1)
        = ∑ l ∈ Finset.range (k + 1), b ^ (k - l) * γ l := by
      refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        simp only [Finset.mem_range]
        omega
      · intro r1 hr1 r2 hr2 heq
        simp only [Finset.mem_Icc] at hr1 hr2
        omega
      · intro l hl
        simp only [Finset.mem_range] at hl
        exact ⟨l + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        congr 2
        omega
    rw [hshift]
    have hle1 : ∑ l ∈ Finset.range (k + 1), b ^ (k - l) * γ l
        ≤ ∑ l ∈ Finset.range (k + 1), b ^ (k - l) * g l := by
      apply Finset.sum_le_sum
      intro l _
      have : γ l ≤ g l := by dsimp only [g]; linarith [show (0 : ℝ) < ((l : ℝ) + 1)⁻¹ by positivity]
      exact mul_le_mul_of_nonneg_left this (pow_nonneg hb0.le _)
    have hle2 : ∑ l ∈ Finset.range (k + 1), b ^ (k - l) * g l
        ≤ b⁻¹ * ∑ l ∈ Finset.range (k + 2), b ^ (k + 1 - l) * g l := by
      rw [Finset.mul_sum, Finset.sum_range_succ (n := k + 1)]
      have hterm_nn : 0 ≤ b⁻¹ * (b ^ (k + 1 - (k + 1)) * g (k + 1)) := by
        have := (hgpos (k + 1)).le
        positivity
      have hmatch : ∑ l ∈ Finset.range (k + 1), b ^ (k - l) * g l
          = ∑ l ∈ Finset.range (k + 1), b⁻¹ * (b ^ (k + 1 - l) * g l) := by
        apply Finset.sum_congr rfl
        intro l hl
        simp only [Finset.mem_range] at hl
        have hexp : k + 1 - l = (k - l) + 1 := by omega
        rw [hexp, pow_succ']
        field_simp [hb0.ne']
      linarith
    exact hle1.trans hle2

def claim_17 : Prop :=
  ∀ (n m : ℕ) (_hm : 0 < m) (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (X i).Nonempty) (hcl : ∀ i, IsClosed (X i)) (hcv : ∀ i, Convex ℝ (X i))
    (a : ℕ → Fin m → Fin m → ℝ) (x w : ℕ → Fin m → EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin n)),
    (⋂ i : Fin m, X i).Nonempty →
    (∀ k i, w k i = ∑ j, a k i j • x k j) →
    (∀ k, x (k + 1) = step n m X hne hcl hcv (w k)) →
    (∀ k, y k = avg n m (w k)) →
    (∃ η : ℝ, 0 < η ∧ η < 1 ∧ (∀ k i, η ≤ a k i i) ∧ (∀ k i j, 0 < a k i j → η ≤ a k i j)) →
    (∀ k i j, 0 ≤ a k i j) →
    (∀ k i, ∑ j, a k i j = 1) →
    (∀ k j, ∑ i, a k i j = 1) →
    (∀ j i, Relation.ReflTransGen (infEdge a) j i) →
    (∃ B : ℕ, 1 ≤ B ∧ ∀ j i, infEdge a j i → ∀ k, ∃ t, k ≤ t ∧ t < k + B ∧ 0 < a t i j) →
    (∀ i, Filter.Tendsto (fun k => ‖x k i - y k‖) Filter.atTop (nhds 0)) ∧
    (∀ i, Filter.Tendsto (fun k => ‖w k i - y k‖) Filter.atTop (nhds 0))

theorem prove_claim_17 : claim_17 := by
  intro n m hm X hne hcl hcv a x w y hinter hw hx hy ⟨η, hη0, hη1, hdiag, hpos⟩
    ha hr hc hconn ⟨B, hB, hbound⟩
  have hyx : ∀ k, y k = avg n m (x k) := fun k => by
    rw [hy k]
    exact avg_w_eq_avg_x (a k) (x k) (w k) (hw k) (hc k)
  have hx_tend : ∀ i, Filter.Tendsto (fun k => ‖x k i - y k‖) Filter.atTop (nhds 0) := by
    by_cases hm1 : m = 1
    · intro i
      have h0 : ∀ k, ‖x k i - y k‖ = 0 := by
        intro k
        rw [hyx k]
        have hall : ∀ j : Fin m, j = i := fun j => Fin.ext (by omega)
        have hsum : ∑ j : Fin m, x k j = x k i := by
          rw [Finset.sum_eq_single i]
          · intro j _ hji; exact absurd (hall j) hji
          · intro h; exact absurd (Finset.mem_univ i) h
        simp [avg, hsum, hm1]
      simp [h0]
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨C, β, hCpos, hβ0, hβ1, hrate⟩ :=
        transMat_geom_rate hm2 a η B hη0 hη1 hdiag hpos ha hr hc hconn hB hbound
      let e : ℕ → Fin m → EuclideanSpace ℝ (Fin n) := fun k i => x (k + 1) i - w k i
      obtain ⟨x0, hx0⟩ := hinter
      have hx0' : ∀ i, x0 ∈ X i := Set.mem_iInter.1 hx0
      have he0 : ∀ i, Filter.Tendsto (fun k => e k i) Filter.atTop (nhds 0) :=
        prove_claim_14 n m X hne hcl hcv a x w e hw hx (fun _ _ => rfl) ha hr hc x0 hx0'
      have he_norm0 : ∀ i, Filter.Tendsto (fun k => ‖e k i‖) Filter.atTop (nhds 0) := fun i =>
        tendsto_zero_iff_norm_tendsto_zero.1 (he0 i)
      have he_sum0 : Filter.Tendsto (fun k => ∑ j, ‖e k j‖) Filter.atTop (nhds 0) := by
        simpa using tendsto_finsetSum Finset.univ (fun j _ => he_norm0 j)
      have hrec : ∀ k i, x (k + 1) i = (∑ j, a k i j • x k j) + e k i := fun k i => by
        dsimp only [e]; rw [← hw k i]; abel
      intro i
      rw [← Filter.tendsto_add_atTop_iff_nat 1]
      have htop : Filter.Tendsto (fun k =>
            C * β ^ k * (∑ j, ‖x 0 j‖)
              + C * (∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * (∑ j, ‖e (r - 1) j‖))
              + ‖e k i‖ + (m : ℝ)⁻¹ * (∑ j, ‖e k j‖)) Filter.atTop (nhds 0) := by
        have ht1 : Filter.Tendsto (fun k => C * β ^ k * (∑ j, ‖x 0 j‖)) Filter.atTop (nhds 0) := by
          have := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).const_mul C
          simpa using this.mul_const (∑ j, ‖x 0 j‖)
        have ht2 : Filter.Tendsto (fun k =>
              C * (∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * (∑ j, ‖e (r - 1) j‖))) Filter.atTop (nhds 0) := by
          have := conv_zero_of_tendsto_zero hβ0 hβ1
            (fun k => Finset.sum_nonneg (fun j _ => norm_nonneg _)) he_sum0
          simpa using this.const_mul C
        have ht3 := he_norm0 i
        have ht4 : Filter.Tendsto (fun k => (m : ℝ)⁻¹ * (∑ j, ‖e k j‖)) Filter.atTop (nhds 0) := by
          simpa using he_sum0.const_mul (m : ℝ)⁻¹
        simpa using ((ht1.add ht2).add ht3).add ht4
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) htop
      rw [hyx (k + 1)]
      simpa using perturbed_avg_dist_le hm a x e C β hrec hc hrate 0 k (Nat.zero_le k) i
  refine ⟨hx_tend, ?_⟩
  have hsum_x0 : Filter.Tendsto (fun k => ∑ j, ‖x k j - y k‖) Filter.atTop (nhds 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => hx_tend j)
  have hsum_le : ∀ k, ∑ i, ‖w k i - y k‖ ≤ ∑ j, ‖x k j - y k‖ := by
    intro k
    have hper : ∀ i, ‖w k i - y k‖ ≤ ∑ j, a k i j * ‖x k j - y k‖ := by
      intro i
      have hsub : w k i - y k = ∑ j, a k i j • (x k j - y k) := by
        rw [hw k i]
        exact wsub (a k i) (x k) (y k) (hr k i)
      rw [hsub]
      calc ‖∑ j, a k i j • (x k j - y k)‖ ≤ ∑ j, ‖a k i j • (x k j - y k)‖ := norm_sum_le _ _
        _ = ∑ j, a k i j * ‖x k j - y k‖ :=
            Finset.sum_congr rfl (fun j _ => by rw [norm_smul, Real.norm_of_nonneg (ha k i j)])
    calc ∑ i, ‖w k i - y k‖ ≤ ∑ i, ∑ j, a k i j * ‖x k j - y k‖ := Finset.sum_le_sum (fun i _ => hper i)
      _ = ∑ j, ∑ i, a k i j * ‖x k j - y k‖ := Finset.sum_comm
      _ = ∑ j, (∑ i, a k i j) * ‖x k j - y k‖ := Finset.sum_congr rfl (fun j _ => by rw [Finset.sum_mul])
      _ = ∑ j, ‖x k j - y k‖ := Finset.sum_congr rfl (fun j _ => by rw [hc k j, one_mul])
  intro i
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hsum_x0
  exact (Finset.single_le_sum (f := fun l => ‖w k l - y k‖)
    (fun l _ => norm_nonneg _) (Finset.mem_univ i)).trans (hsum_le k)

def claim_18 : Prop :=
  ∀ (n m : ℕ) (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (X i).Nonempty) (hcl : ∀ i, IsClosed (X i)) (hcv : ∀ i, Convex ℝ (X i))
    (a : ℕ → Fin m → Fin m → ℝ) (x w : ℕ → Fin m → EuclideanSpace ℝ (Fin n)),
    (⋂ i : Fin m, X i).Nonempty →
    (∀ k i, w k i = ∑ j, a k i j • x k j) →
    (∀ k, x (k + 1) = step n m X hne hcl hcv (w k)) →
    (∃ η : ℝ, 0 < η ∧ η < 1 ∧ (∀ k i, η ≤ a k i i) ∧ (∀ k i j, 0 < a k i j → η ≤ a k i j)) →
    (∀ k i j, 0 ≤ a k i j) →
    (∀ k i, ∑ j, a k i j = 1) →
    (∀ k j, ∑ i, a k i j = 1) →
    (∀ j i, Relation.ReflTransGen (infEdge a) j i) →
    (∃ B : ℕ, 1 ≤ B ∧ ∀ j i, infEdge a j i → ∀ k, ∃ t, k ≤ t ∧ t < k + B ∧ 0 < a t i j) →
    ∃ xt ∈ ⋂ i : Fin m, X i,
      (∀ i, Filter.Tendsto (fun k => ‖x k i - xt‖) Filter.atTop (nhds 0)) ∧
      (∀ i, Filter.Tendsto (fun k => ‖w k i - xt‖) Filter.atTop (nhds 0))

theorem prove_claim_18 : claim_18 := by
  intro n m X hne hcl hcv a x w hinter hw hx hweights ha hr hc hconn hinterval
  by_cases hm0 : m = 0
  · subst hm0
    obtain ⟨x0, hx0⟩ := hinter
    exact ⟨x0, hx0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hm : 0 < m := by omega
  let y : ℕ → EuclideanSpace ℝ (Fin n) := fun k => avg n m (w k)
  have h17 := prove_claim_17 n m hm X hne hcl hcv a x w y hinter hw hx (fun _ => rfl)
    hweights ha hr hc hconn hinterval
  have hyx : ∀ k, y k = avg n m (x k) := fun k => avg_w_eq_avg_x (a k) (x k) (w k) (hw k) (hc k)
  obtain ⟨x0, hx0⟩ := hinter
  have hx0' : ∀ i, x0 ∈ X i := Set.mem_iInter.1 hx0
  let e : ℕ → Fin m → EuclideanSpace ℝ (Fin n) := fun k i => x (k + 1) i - w k i
  have hmono_x : Antitone (fun k => ∑ i, ‖x k i - x0‖) :=
    antitone_nat_of_succ_le (fun k =>
      (prove_claim_13 n m X hne hcl hcv a x w e hw hx (fun _ _ => rfl) ha hr hc x0 hx0' k).1)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let R : ℝ := (m : ℝ)⁻¹ * ∑ i, ‖x 0 i - x0‖
  have hy_ball : ∀ k, y k ∈ Metric.closedBall x0 R := by
    intro k
    rw [Metric.mem_closedBall, dist_eq_norm, hyx k]
    have hsum : ∑ j, (x k j - x0) = (∑ j, x k j) - (m : ℝ) • x0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      exact congrArg (fun v => (∑ j, x k j) - v) (Nat.cast_smul_eq_nsmul ℝ m x0).symm
    have havg : avg n m (x k) - x0 = (m : ℝ)⁻¹ • ∑ j, (x k j - x0) := by
      rw [hsum]
      simp only [avg, smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hmR), one_smul]
    calc ‖avg n m (x k) - x0‖
        = (m : ℝ)⁻¹ * ‖∑ j, (x k j - x0)‖ := by rw [havg, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (m : ℝ)⁻¹ * ∑ j, ‖x k j - x0‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ R := mul_le_mul_of_nonneg_left (hmono_x (Nat.zero_le k)) (by positivity)
  obtain ⟨xt, _, φ, hφmono, hφtend⟩ := (isCompact_closedBall x0 R).tendsto_subseq hy_ball
  have hxt_mem : xt ∈ ⋂ i : Fin m, X i := by
    rw [Set.mem_iInter]
    intro i
    have hsub_tend : Filter.Tendsto (fun r => x (φ (r + 1)) i) Filter.atTop (nhds xt) := by
      have hdiff0 : Filter.Tendsto (fun r => x (φ (r + 1)) i - y (φ (r + 1))) Filter.atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.2
          ((h17.1 i).comp (hφmono.tendsto_atTop.comp (Filter.tendsto_add_atTop_nat 1)))
      have hy_sub : Filter.Tendsto (fun r => y (φ (r + 1))) Filter.atTop (nhds xt) :=
        hφtend.comp (Filter.tendsto_add_atTop_nat 1)
      have hsum := hdiff0.add hy_sub
      simpa [sub_add_cancel] using hsum
    have hmem_sub : ∀ r, x (φ (r + 1)) i ∈ X i := by
      intro r
      have hge1 : 1 ≤ φ (r + 1) := by
        have hle : r + 1 ≤ φ (r + 1) := hφmono.id_le (r + 1)
        omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : φ (r + 1) ≠ 0)
      rw [hk, hx k]
      exact proj_mem n (X i) (hne i) (hcl i) (hcv i) (w k i)
    exact (hcl i).mem_of_tendsto hsub_tend (Filter.Eventually.of_forall hmem_sub)
  have hxt' : ∀ i, xt ∈ X i := Set.mem_iInter.1 hxt_mem
  have hmono_w : Antitone (fun k => ∑ i, ‖w k i - xt‖) :=
    antitone_nat_of_succ_le (fun k =>
      (prove_claim_13 n m X hne hcl hcv a x w e hw hx (fun _ _ => rfl) ha hr hc xt hxt' k).2)
  have hw_sub : ∀ i, Filter.Tendsto (fun r => ‖w (φ r) i - xt‖) Filter.atTop (nhds 0) := by
    intro i
    have hw_y : Filter.Tendsto (fun r => ‖w (φ r) i - y (φ r)‖) Filter.atTop (nhds 0) :=
      (h17.2 i).comp hφmono.tendsto_atTop
    have hy_xt : Filter.Tendsto (fun r => ‖y (φ r) - xt‖) Filter.atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hφtend
    refine squeeze_zero (fun r => norm_nonneg _) (fun r => ?_) (by simpa using hw_y.add hy_xt)
    simpa [sub_add_sub_cancel] using norm_add_le (w (φ r) i - y (φ r)) (y (φ r) - xt)
  have hsum_w_sub : Filter.Tendsto (fun r => ∑ i, ‖w (φ r) i - xt‖) Filter.atTop (nhds 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hw_sub i)
  have hsum_w_all : Filter.Tendsto (fun k => ∑ i, ‖w k i - xt‖) Filter.atTop (nhds 0) := by
    have hbdd : BddBelow (Set.range (fun k => ∑ i, ‖w k i - xt‖)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact Finset.sum_nonneg (fun i _ => norm_nonneg _)
    have hlim := tendsto_atTop_ciInf hmono_w hbdd
    have heq : (⨅ k, ∑ i, ‖w k i - xt‖) = 0 :=
      tendsto_nhds_unique (hlim.comp hφmono.tendsto_atTop) hsum_w_sub
    rwa [heq] at hlim
  have hw_all : ∀ i, Filter.Tendsto (fun k => ‖w k i - xt‖) Filter.atTop (nhds 0) := by
    intro i
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hsum_w_all
    exact Finset.single_le_sum (f := fun l => ‖w k l - xt‖) (fun l _ => norm_nonneg _) (Finset.mem_univ i)
  have hx_all : ∀ i, Filter.Tendsto (fun k => ‖x k i - xt‖) Filter.atTop (nhds 0) := by
    intro i
    have htop : Filter.Tendsto (fun k => ‖x k i - y k‖ + ‖w k i - y k‖ + ‖w k i - xt‖)
        Filter.atTop (nhds 0) := by
      simpa using ((h17.1 i).add (h17.2 i)).add (hw_all i)
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) htop
    have h1 : ‖x k i - w k i‖ ≤ ‖x k i - y k‖ + ‖w k i - y k‖ := by
      have h2 := norm_add_le (x k i - y k) (y k - w k i)
      rw [sub_add_sub_cancel, norm_sub_rev (y k) (w k i)] at h2
      exact h2
    have h3 := norm_add_le (x k i - w k i) (w k i - xt)
    rw [sub_add_sub_cancel] at h3
    linarith
  exact ⟨xt, hxt_mem, hx_all, hw_all⟩

theorem proj_eq_self_of_mem {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) (hne : X.Nonempty)
    (hcl : IsClosed X) (hcv : Convex ℝ X) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ X) :
    proj n X hne hcl hcv x = x := by
  have h1 := prove_claim_2 n X hne hcl hcv x x hx
  have h2 : ‖proj n X hne hcl hcv x - x‖ ^ 2 ≤ 0 := by
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1
    nlinarith [sq_nonneg ‖proj n X hne hcl hcv x - x‖]
  have h3 : ‖proj n X hne hcl hcv x - x‖ = 0 := by nlinarith [norm_nonneg (proj n X hne hcl hcv x - x)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h3)

def claim_19 : Prop :=
  ∀ (n m : ℕ) (_hm : 0 < m) (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (X i).Nonempty) (hcl : ∀ i, IsClosed (X i)) (hcv : ∀ i, Convex ℝ (X i))
    (xbar : EuclideanSpace ℝ (Fin n)) (d : ℝ)
    (a : ℕ → Fin m → Fin m → ℝ) (x w : ℕ → Fin m → EuclideanSpace ℝ (Fin n)),
    0 < d →
    (∀ z, ‖z - xbar‖ ≤ d → ∀ i, z ∈ X i) →
    (∀ k i j, a k i j = 1 / (m : ℝ)) →
    (∃ η : ℝ, 0 < η ∧ η < 1 ∧ (∀ k i, η ≤ a k i i) ∧ (∀ k i j, 0 < a k i j → η ≤ a k i j)) →
    (∀ k i j, 0 ≤ a k i j) →
    (∀ k i, ∑ j, a k i j = 1) →
    (∀ k j, ∑ i, a k i j = 1) →
    (∀ j i, Relation.ReflTransGen (infEdge a) j i) →
    (∃ B : ℕ, 1 ≤ B ∧ ∀ j i, infEdge a j i → ∀ k, ∃ t, k ≤ t ∧ t < k + B ∧ 0 < a t i j) →
    (∀ i, x 0 i ∈ X i) →
    (∀ k i, w k i = ∑ j, a k i j • x k j) →
    (∀ k, x (k + 1) = step n m X hne hcl hcv (w k)) →
    (1 / d) * ∑ i, ‖x 0 i - xbar‖ ≠ 0 →
    ∃ xt ∈ ⋂ i : Fin m, X i,
      (∀ i, Filter.Tendsto (fun k => x k i) Filter.atTop (nhds xt)) ∧
      ∀ k, ∑ i, ‖x k i - xt‖ ^ 2 ≤
        (1 - 1 / (4 * ((1 / d) * ∑ i, ‖x 0 i - xbar‖) ^ 2)) ^ k * ∑ i, ‖x 0 i - xt‖ ^ 2

theorem refute_claim_19 : ¬ claim_19 := by
  intro hclaim
  let X : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := fun i =>
    if i = 0 then (EuclideanSpace.proj (0 : Fin 1)) ⁻¹' Set.Icc (-10 : ℝ) 12
    else (EuclideanSpace.proj (0 : Fin 1)) ⁻¹' Set.Icc (-12 : ℝ) 10
  have hne : ∀ i, (X i).Nonempty := by
    intro i
    refine ⟨0, ?_⟩
    fin_cases i <;> simp [X]
  have hcl : ∀ i, IsClosed (X i) := by
    intro i
    fin_cases i <;> exact isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hcv : ∀ i, Convex ℝ (X i) := by
    intro i
    fin_cases i <;> exact (convex_Icc _ _).linear_preimage (EuclideanSpace.proj (0 : Fin 1)).toLinearMap
  let a : ℕ → Fin 2 → Fin 2 → ℝ := fun _ _ _ => 1 / (2 : ℝ)
  let x : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun k i =>
    match k with
    | 0 => if i = 0 then EuclideanSpace.single 0 (1 : ℝ) else EuclideanSpace.single 0 (-1 : ℝ)
    | _ + 1 => 0
  let w : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ => 0
  have hball : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z - 0‖ ≤ 10 → ∀ i, z ∈ X i := by
    intro z hz i
    rw [sub_zero] at hz
    have hcoord : |z 0| ≤ ‖z‖ := by
      simpa using PiLp.norm_apply_le z (0 : Fin 1)
    have habs : |z 0| ≤ 10 := hcoord.trans hz
    have hlo : -10 ≤ z 0 := (abs_le.1 habs).1
    have hhi : z 0 ≤ 10 := (abs_le.1 habs).2
    fin_cases i
    · show -10 ≤ z 0 ∧ z 0 ≤ 12; constructor <;> linarith
    · show -12 ≤ z 0 ∧ z 0 ≤ 10; constructor <;> linarith
  have ha_unif : ∀ k i j, a k i j = 1 / ((2 : ℕ) : ℝ) := fun _ _ _ => by norm_num [a]
  have hweights : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ (∀ k i, η ≤ a k i i) ∧
      (∀ k i j, 0 < a k i j → η ≤ a k i j) :=
    ⟨1 / 2, by norm_num, by norm_num, fun _ _ => le_rfl, fun _ _ _ _ => le_rfl⟩
  have ha : ∀ k i j, 0 ≤ a k i j := fun _ _ _ => by norm_num [a]
  have hr : ∀ k i, ∑ j, a k i j = 1 := fun _ _ => by norm_num [a, Fin.sum_univ_two]
  have hc : ∀ k j, ∑ i, a k i j = 1 := fun _ _ => by norm_num [a, Fin.sum_univ_two]
  have hinf : ∀ j i, infEdge a j i := by
    intro j i
    have : {k : ℕ | 0 < a k i j} = Set.univ := by
      ext k; simp [a]
    rw [infEdge, this]
    exact Set.infinite_univ
  have hconn : ∀ j i, Relation.ReflTransGen (infEdge a) j i :=
    fun j i => Relation.ReflTransGen.single (hinf j i)
  have hinterval : ∃ B : ℕ, 1 ≤ B ∧ ∀ j i, infEdge a j i →
      ∀ k, ∃ t, k ≤ t ∧ t < k + B ∧ 0 < a t i j :=
    ⟨1, le_rfl, fun _ _ _ k => ⟨k, le_rfl, by omega, by norm_num [a]⟩⟩
  have hx0 : ∀ i, x 0 i ∈ X i := by
    intro i
    fin_cases i
    · show -10 ≤ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 ∧
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 ≤ 12
      simp; norm_num
    · show -12 ≤ (EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) 0 ∧
          (EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) 0 ≤ 10
      simp; norm_num
  have hw : ∀ k i, w k i = ∑ j, a k i j • x k j := by
    intro k i
    cases k with
    | zero =>
      simp only [w, a, x, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one]
      ext idx
      fin_cases idx
      simp
    | succ k =>
      simp [w, x]
  have hx : ∀ k, x (k + 1) = step 1 2 X hne hcl hcv (w k) := by
    intro k
    funext i
    show (0 : EuclideanSpace ℝ (Fin 1)) = proj 1 (X i) (hne i) (hcl i) (hcv i) 0
    have h0mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X i := by
      fin_cases i <;> simp [X]
    exact (proj_eq_self_of_mem (X i) (hne i) (hcl i) (hcv i) 0 h0mem).symm
  have hnorm1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp
  have hnorm_m1 : ‖EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp
  have hRne : (1 / (10 : ℝ)) * ∑ i, ‖x 0 i - 0‖ ≠ 0 := by
    simp only [Fin.sum_univ_two, x, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      sub_zero, hnorm1, hnorm_m1]
    norm_num
  obtain ⟨xt, _, hxt_tend, hrate⟩ :=
    hclaim 1 2 (by omega) X hne hcl hcv 0 10 a x w (by norm_num) hball ha_unif
      hweights ha hr hc hconn hinterval hx0 hw hx hRne
  have hxt0 : xt = 0 := by
    have h1 : Filter.Tendsto (fun k => x (k + 1) 0) Filter.atTop (nhds xt) :=
      (hxt_tend 0).comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : (fun k => x (k + 1) 0) = fun _ => (0 : EuclideanSpace ℝ (Fin 1)) := rfl
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hstep1 := hrate 1
  rw [hxt0] at hstep1
  simp only [Fin.sum_univ_two, x, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
    sub_zero, norm_zero, pow_one, hnorm1, hnorm_m1] at hstep1
  norm_num at hstep1

def claim_20 : Prop :=
  ∀ (n m : ℕ) (_hm : 0 < m) (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (X i).Nonempty) (hcl : ∀ i, IsClosed (X i)) (hcv : ∀ i, Convex ℝ (X i))
    (xbar : EuclideanSpace ℝ (Fin n)) (d : ℝ)
    (a : ℕ → Fin m → Fin m → ℝ) (x w : ℕ → Fin m → EuclideanSpace ℝ (Fin n)),
    0 < d →
    (∀ z, ‖z - xbar‖ ≤ d → ∀ i, z ∈ X i) →
    (∀ k i j, a k i j = 1 / (m : ℝ)) →
    (∃ η : ℝ, 0 < η ∧ η < 1 ∧ (∀ k i, η ≤ a k i i) ∧ (∀ k i j, 0 < a k i j → η ≤ a k i j)) →
    (∀ k i j, 0 ≤ a k i j) →
    (∀ k i, ∑ j, a k i j = 1) →
    (∀ k j, ∑ i, a k i j = 1) →
    (∀ j i, Relation.ReflTransGen (infEdge a) j i) →
    (∃ B : ℕ, 1 ≤ B ∧ ∀ j i, infEdge a j i → ∀ k, ∃ t, k ≤ t ∧ t < k + B ∧ 0 < a t i j) →
    (∀ i, x 0 i ∈ X i) →
    (∀ k i, w k i = ∑ j, a k i j • x k j) →
    (∀ k, x (k + 1) = step n m X hne hcl hcv (w k)) →
    (1 / 2 : ℝ) ≤ (1 / d) * ∑ i, ‖x 0 i - xbar‖ →
    ∃ xt ∈ ⋂ i : Fin m, X i,
      (∀ i, Filter.Tendsto (fun k => x k i) Filter.atTop (nhds xt)) ∧
      ∀ k, ∑ i, ‖x k i - xt‖ ^ 2 ≤
        (1 - 1 / (4 * ((1 / d) * ∑ i, ‖x 0 i - xbar‖) ^ 2)) ^ k * ∑ i, ‖x 0 i - xt‖ ^ 2

theorem prove_claim_20 : claim_20 := by
  intro n m hm X hne hcl hcv xbar d a x w hd hball ha_unif hweights ha hr hc
    hconn hinterval hx0 hw hx hRge
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hxbar_inter : xbar ∈ ⋂ i : Fin m, X i := by
    rw [Set.mem_iInter]
    exact hball xbar (by simp [hd.le])
  obtain ⟨xt, hxt_mem, hxt_x, hxt_w⟩ :=
    prove_claim_18 n m X hne hcl hcv a x w ⟨xbar, hxbar_inter⟩ hw hx hweights ha hr hc
      hconn hinterval
  have hxt_tend : ∀ i, Filter.Tendsto (fun k => x k i) Filter.atTop (nhds xt) := fun i =>
    tendsto_iff_norm_sub_tendsto_zero.2 (hxt_x i)
  refine ⟨xt, hxt_mem, hxt_tend, ?_⟩
  let R : ℝ := (1 / d) * ∑ i, ‖x 0 i - xbar‖
  have hRpos : 0 < R := by linarith
  have hfactor_nn : 0 ≤ 1 - 1 / (4 * R ^ 2) := by
    have h4R : 1 ≤ 4 * R ^ 2 := by nlinarith
    have hle1 : 1 / (4 * R ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact h4R
    linarith
  let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k => avg n m (x k)
  have hwu : ∀ k i, w k i = u k := by
    intro k i
    rw [hw k i]
    simp only [u, avg, ha_unif, one_div, Finset.smul_sum]
  have hmem_k : ∀ k i, x k i ∈ X i := by
    intro k
    induction k with
    | zero => exact hx0
    | succ k _ =>
      intro i
      rw [hx k]
      exact proj_mem n (X i) (hne i) (hcl i) (hcv i) (w k i)
  let e : ℕ → Fin m → EuclideanSpace ℝ (Fin n) := fun k i => x (k + 1) i - w k i
  have hmono_xbar : Antitone (fun k => ∑ i, ‖x k i - xbar‖) :=
    antitone_nat_of_succ_le (fun k =>
      (prove_claim_13 n m X hne hcl hcv a x w e hw hx (fun _ _ => rfl) ha hr hc
        xbar (Set.mem_iInter.1 hxbar_inter) k).1)
  have hu_tend : Filter.Tendsto u Filter.atTop (nhds xt) := by
    have h0 := hxt_w ⟨0, hm⟩
    have heq : (fun k => ‖u k - xt‖) = (fun k => ‖w k ⟨0, hm⟩ - xt‖) := by
      funext k; rw [hwu k ⟨0, hm⟩]
    rw [tendsto_iff_norm_sub_tendsto_zero, heq]
    exact h0
  have hu_mono : ∀ k, ∀ y ∈ ⋂ i : Fin m, X i, ‖u (k + 1) - y‖ ≤ ‖u k - y‖ := by
    intro k y hy
    have h13 := (prove_claim_13 n m X hne hcl hcv a x w e hw hx (fun _ _ => rfl) ha hr hc
      y (Set.mem_iInter.1 hy) k).2
    have hL : ∑ i, ‖w (k + 1) i - y‖ = (m : ℝ) * ‖u (k + 1) - y‖ := by
      simp [hwu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hR' : ∑ i, ‖w k i - y‖ = (m : ℝ) * ‖u k - y‖ := by
      simp [hwu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hL, hR'] at h13
    nlinarith
  have hu_dist : ∀ k, ‖u k - xt‖ ≤ 2 * Metric.infDist (u k) (⋂ i : Fin m, X i) :=
    prove_claim_6 n (⋂ i : Fin m, X i) u xt ⟨xbar, hxbar_inter⟩ (isClosed_iInter hcl)
      (convex_iInter hcv) hxt_mem hu_tend hu_mono
  have hstep_sq : ∀ k, ∑ i, ‖x (k + 1) i - xt‖ ^ 2
      ≤ (1 - 1 / (4 * R ^ 2)) * ∑ i, ‖x k i - xt‖ ^ 2 := by
    intro k
    have h5 := prove_claim_5 n m hm X (x k) xbar d hcl hcv (hmem_k k) hd hball
    have hsum_xbar : ∑ j, ‖x k j - xbar‖ ≤ d * R := by
      have hle := hmono_xbar (Nat.zero_le k)
      have hRdef : d * R = ∑ j, ‖x 0 j - xbar‖ := by
        dsimp only [R]; field_simp [hd.ne']
      linarith
    have heps_le : eps n m X (u k) ≤ ∑ j, ‖e k j‖ := by
      apply Finset.sum_le_sum
      intro j _
      have h1 : Metric.infDist (u k) (X j) ≤ dist (u k) (x (k + 1) j) :=
        Metric.infDist_le_dist_of_mem (hmem_k (k + 1) j)
      rw [dist_eq_norm, norm_sub_rev] at h1
      simpa [e, hwu] using h1
    have hdist_le : Metric.infDist (u k) (⋂ i : Fin m, X i) ≤ (R / (m : ℝ)) * ∑ j, ‖e k j‖ := by
      have h1 : (1 / (d * (m : ℝ))) * (∑ j, ‖x k j - xbar‖) ≤ R / (m : ℝ) := by
        have : (1 / (d * (m : ℝ))) * (d * R) = R / (m : ℝ) := by field_simp [hd.ne', hmR.ne']
        rw [← this]
        exact mul_le_mul_of_nonneg_left hsum_xbar (by positivity)
      have hεnn : 0 ≤ eps n m X (u k) := Finset.sum_nonneg (fun j _ => Metric.infDist_nonneg)
      calc Metric.infDist (u k) (⋂ i : Fin m, X i)
          ≤ (1 / (d * (m : ℝ))) * (∑ j, ‖x k j - xbar‖) * eps n m X (u k) := h5
        _ ≤ (R / (m : ℝ)) * eps n m X (u k) := mul_le_mul_of_nonneg_right h1 hεnn
        _ ≤ (R / (m : ℝ)) * ∑ j, ‖e k j‖ := mul_le_mul_of_nonneg_left heps_le (by positivity)
    have hu_le : ‖u k - xt‖ ≤ (2 * R / (m : ℝ)) * ∑ j, ‖e k j‖ := by
      have h1 := hu_dist k
      have h2 := mul_le_mul_of_nonneg_left hdist_le (by norm_num : (0 : ℝ) ≤ 2)
      have h3 : 2 * (R / (m : ℝ) * ∑ j, ‖e k j‖) = (2 * R / (m : ℝ)) * ∑ j, ‖e k j‖ := by ring
      linarith
    have hu_sq : ‖u k - xt‖ ^ 2 ≤ (4 * R ^ 2 / (m : ℝ)) * ∑ j, ‖e k j‖ ^ 2 := by
      have hsq1 : ‖u k - xt‖ ^ 2 ≤ ((2 * R / (m : ℝ)) * ∑ j, ‖e k j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hu_le 2
      have hcs : (∑ j, ‖e k j‖) ^ 2 ≤ (m : ℝ) * ∑ j, ‖e k j‖ ^ 2 := by
        simpa [Finset.card_univ, Fintype.card_fin] using
          sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := fun j => ‖e k j‖)
      calc ‖u k - xt‖ ^ 2
          ≤ (2 * R / (m : ℝ)) ^ 2 * (∑ j, ‖e k j‖) ^ 2 := by linarith [mul_pow (2 * R / (m : ℝ)) (∑ j, ‖e k j‖) 2]
        _ ≤ (2 * R / (m : ℝ)) ^ 2 * ((m : ℝ) * ∑ j, ‖e k j‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (4 * R ^ 2 / (m : ℝ)) * ∑ j, ‖e k j‖ ^ 2 := by field_simp [hmR.ne']; ring
    have he_sq : ∑ i, ‖e k i‖ ^ 2 ≤ (m : ℝ) * ‖u k - xt‖ ^ 2 - ∑ i, ‖x (k + 1) i - xt‖ ^ 2 := by
      have hsum9 : ∑ i, ‖x (k + 1) i - xt‖ ^ 2 + ∑ i, ‖e k i‖ ^ 2 ≤ ∑ i, ‖w k i - xt‖ ^ 2 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        linarith [prove_claim_9 n m X hne hcl hcv a x w e hw hx (fun _ _ => rfl) ha hr hc
          xt (Set.mem_iInter.1 hxt_mem) k i]
      have hwsum : ∑ i, ‖w k i - xt‖ ^ 2 = (m : ℝ) * ‖u k - xt‖ ^ 2 := by
        simp [hwu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    have hcomb : ‖u k - xt‖ ^ 2
        ≤ (4 * R ^ 2 / (m : ℝ)) * ((m : ℝ) * ‖u k - xt‖ ^ 2 - ∑ i, ‖x (k + 1) i - xt‖ ^ 2) :=
      hu_sq.trans (mul_le_mul_of_nonneg_left he_sq (by positivity))
    have hrearr : ∑ i, ‖x (k + 1) i - xt‖ ^ 2
        ≤ (1 - 1 / (4 * R ^ 2)) * ((m : ℝ) * ‖u k - xt‖ ^ 2) := by
      have hmul : (m : ℝ) * ‖u k - xt‖ ^ 2
          ≤ (4 * R ^ 2) * ((m : ℝ) * ‖u k - xt‖ ^ 2 - ∑ i, ‖x (k + 1) i - xt‖ ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left hcomb hmR.le
        have h2 : (m : ℝ) * (4 * R ^ 2 / (m : ℝ)) = 4 * R ^ 2 := by field_simp [hmR.ne']
        rw [← mul_assoc, h2] at h1
        exact h1
      have hexp1 : (4 * R ^ 2) * ((m : ℝ) * ‖u k - xt‖ ^ 2 - ∑ i, ‖x (k + 1) i - xt‖ ^ 2)
          = (4 * R ^ 2) * ((m : ℝ) * ‖u k - xt‖ ^ 2) - (4 * R ^ 2) * ∑ i, ‖x (k + 1) i - xt‖ ^ 2 := by
        ring
      have hexp2 : (4 * R ^ 2 - 1) * ((m : ℝ) * ‖u k - xt‖ ^ 2)
          = (4 * R ^ 2) * ((m : ℝ) * ‖u k - xt‖ ^ 2) - (m : ℝ) * ‖u k - xt‖ ^ 2 := by ring
      have hdiv : (4 * R ^ 2) * ∑ i, ‖x (k + 1) i - xt‖ ^ 2
          ≤ (4 * R ^ 2 - 1) * ((m : ℝ) * ‖u k - xt‖ ^ 2) := by linarith
      have h4pos : 0 < 4 * R ^ 2 := by positivity
      have hcoef : (4 * R ^ 2 - 1) / (4 * R ^ 2) = 1 - 1 / (4 * R ^ 2) := by
        field_simp [h4pos.ne']
      rw [← hcoef, div_mul_eq_mul_div, le_div_iff₀ h4pos]
      linarith
    have h10 := prove_claim_10 n m X hne hcl hcv a x w hw ha hr hc xt (Set.mem_iInter.1 hxt_mem) k
    have hwsum : ∑ i, ‖w k i - xt‖ ^ 2 = (m : ℝ) * ‖u k - xt‖ ^ 2 := by
      simp [hwu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hwsum] at h10
    exact hrearr.trans (mul_le_mul_of_nonneg_left h10 hfactor_nn)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc ∑ i, ‖x (k + 1) i - xt‖ ^ 2
        ≤ (1 - 1 / (4 * R ^ 2)) * ∑ i, ‖x k i - xt‖ ^ 2 := hstep_sq k
      _ ≤ (1 - 1 / (4 * R ^ 2)) * ((1 - 1 / (4 * R ^ 2)) ^ k * ∑ i, ‖x 0 i - xt‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih hfactor_nn
      _ = (1 - 1 / (4 * R ^ 2)) ^ (k + 1) * ∑ i, ‖x 0 i - xt‖ ^ 2 := by
          rw [pow_succ']; ring

def IsSubgradient {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (xbar d : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x, F xbar + inner ℝ d (x - xbar) ≤ F x

def IsOpt {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) : Prop :=
  z ∈ X ∧ ∀ x ∈ X, ∑ i, f i z ≤ ∑ i, f i x

theorem exists_subgradient {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ConvexOn ℝ Set.univ F) (x0 : EuclideanSpace ℝ (Fin n)) :
    ∃ g : EuclideanSpace ℝ (Fin n), IsSubgradient F x0 g := by
  have hFcont : Continuous F :=
    continuousOn_univ.1 (hF.continuousOn isOpen_univ)
  let t : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {p | F p.1 < p.2}
  have ht_open : IsOpen t := isOpen_lt (hFcont.comp continuous_fst) continuous_snd
  have ht_conv : Convex ℝ t := by
    intro p hp q hq a b ha hb hab
    have hp' : F p.1 < p.2 := hp
    have hq' : F q.1 < q.2 := hq
    show F (a • p.1 + b • q.1) < a * p.2 + b * q.2
    have hcv : F (a • p.1 + b • q.1) ≤ a * F p.1 + b * F q.1 := by
      simpa [smul_eq_mul] using hF.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1] at hcv ⊢
      linarith
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : a * F p.1 < a * p.2 := mul_lt_mul_of_pos_left hp' hapos
      have h2 : b * F q.1 ≤ b * q.2 := mul_le_mul_of_nonneg_left (le_of_lt hq') hb
      linarith
  have hdisj : (x0, F x0) ∉ t := by simp [t]
  obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open ht_conv ht_open hdisj
  let c : ℝ := L (0, 1)
  have hcpos : 0 < c := by
    have hmem : (x0, F x0 + 1) ∈ t := by show F x0 < F x0 + 1; linarith
    have hlt := hL (x0, F x0 + 1) hmem
    have hadd : (x0, F x0 + 1) = (x0, F x0) + (0, 1) := by ext <;> simp
    rw [hadd, map_add] at hlt
    dsimp only [c]; linarith
  let φ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    (-c⁻¹) • L.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
  let g : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm φ
  refine ⟨g, fun x => ?_⟩
  have hinner : inner ℝ g (x - x0) = -c⁻¹ * L (x - x0, 0) := by
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have hkey : -L (x - x0, 0) ≤ c * (F x - F x0) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hε' : 0 < ε / c := div_pos hε hcpos
    have hmem : (x, F x + ε / c) ∈ t := by show F x < F x + ε / c; linarith
    have hlt := hL (x, F x + ε / c) hmem
    have hdecomp : (x, F x + ε / c) = (x0, F x0) + (x - x0, 0) + (F x - F x0 + ε / c) • (0, 1) := by
      ext
      · simp
      · simp; ring
    rw [hdecomp, map_add, map_add, map_smul, smul_eq_mul] at hlt
    have hmul : (F x - F x0 + ε / c) * c = c * (F x - F x0) + ε := by
      field_simp [hcpos.ne']
    dsimp only [c] at hmul ⊢
    linarith
  rw [hinner]
  have hdiv : -c⁻¹ * L (x - x0, 0) ≤ F x - F x0 := by
    have h1 : -c⁻¹ * L (x - x0, 0) = (-L (x - x0, 0)) / c := by ring
    rw [h1, div_le_iff₀ hcpos]
    linarith
  linarith

theorem exists_subgradient_bound_on_ball {n m : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (B : ℝ) (hB : 0 < B) :
    ∃ L : ℝ, 0 < L ∧ ∀ i, ∀ x, ‖x‖ ≤ B → ∀ g, IsSubgradient (f i) x g → ‖g‖ ≤ L := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (B + 1)
  have hKcomp : IsCompact K := isCompact_closedBall 0 (B + 1)
  have hKne : K.Nonempty := ⟨0, by simp [K]; linarith⟩
  have hbounds : ∀ i, ∃ M m0 : ℝ, m0 ≤ M ∧ ∀ u ∈ K, m0 ≤ f i u ∧ f i u ≤ M := by
    intro i
    have hcont : ContinuousOn (f i) K := (hf i).continuousOn isOpen_univ |>.mono (Set.subset_univ K)
    obtain ⟨uM, huM, hmax⟩ := hKcomp.exists_isMaxOn hKne hcont
    obtain ⟨um, hum, hmin⟩ := hKcomp.exists_isMinOn hKne hcont
    exact ⟨f i uM, f i um, hmin huM, fun u hu => ⟨hmin hu, hmax hu⟩⟩
  choose M m0 hle hMm using hbounds
  refine ⟨1 + ∑ i, (M i - m0 i), ?_, ?_⟩
  · have hsum_nn : 0 ≤ ∑ i, (M i - m0 i) := Finset.sum_nonneg (fun i _ => by linarith [hle i])
    linarith
  · intro i x hx g hg
    have hMi : M i - m0 i ≤ 1 + ∑ j, (M j - m0 j) := by
      have hsingle := Finset.single_le_sum (f := fun j => M j - m0 j)
        (fun j _ => by linarith [hle j]) (Finset.mem_univ i)
      linarith
    by_cases hg0 : g = 0
    · rw [hg0, norm_zero]
      have hsum_nn : 0 ≤ ∑ j, (M j - m0 j) := Finset.sum_nonneg (fun j _ => by linarith [hle j])
      linarith
    · have hgn : 0 < ‖g‖ := norm_pos_iff.2 hg0
      let u : EuclideanSpace ℝ (Fin n) := x + (‖g‖⁻¹) • g
      have huK : u ∈ K := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖x + (‖g‖⁻¹) • g‖ ≤ ‖x‖ + ‖(‖g‖⁻¹) • g‖ := norm_add_le _ _
          _ = ‖x‖ + ‖g‖⁻¹ * ‖g‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          _ = ‖x‖ + 1 := by rw [inv_mul_cancel₀ hgn.ne']
          _ ≤ B + 1 := by linarith
      have hxK : x ∈ K := by
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith
      have hsg := hg u
      have hdiff : u - x = (‖g‖⁻¹) • g := by dsimp only [u]; abel
      have hinn : inner ℝ g (u - x) = ‖g‖ := by
        rw [hdiff, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hgn.ne']
      rw [hinn] at hsg
      have hx_lo := (hMm i x hxK).1
      have hu_hi := (hMm i u huK).2
      linarith

theorem quasi_fejer_tendsto {a β : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hβ : ∀ k, 0 ≤ β k)
    (hβsum : Summable β) (hstep : ∀ k, a (k + 1) ≤ a k + β k) :
    ∃ c : ℝ, Filter.Tendsto a Filter.atTop (nhds c) := by
  let b : ℕ → ℝ := fun k => a k - ∑ j ∈ Finset.range k, β j
  have hanti : Antitone b := by
    refine antitone_nat_of_succ_le (fun k => ?_)
    dsimp only [b]
    rw [Finset.sum_range_succ]
    linarith [hstep k]
  have hbdd : BddBelow (Set.range b) := by
    refine ⟨-(∑' j, β j), ?_⟩
    rintro _ ⟨k, rfl⟩
    have hle := hβsum.sum_le_tsum (Finset.range k) (fun j _ => hβ j)
    dsimp only [b]
    linarith [ha k]
  have hb_tend : Filter.Tendsto b Filter.atTop (nhds (⨅ k, b k)) :=
    tendsto_atTop_ciInf hanti hbdd
  have hps_tend : Filter.Tendsto (fun k => ∑ j ∈ Finset.range k, β j)
      Filter.atTop (nhds (∑' j, β j)) :=
    hβsum.hasSum.tendsto_sum_nat
  refine ⟨(⨅ k, b k) + ∑' j, β j, ?_⟩
  have heq : a = fun k => b k + ∑ j ∈ Finset.range k, β j := by
    funext k; dsimp only [b]; ring
  rw [heq]
  exact hb_tend.add hps_tend

def claim_21 : Prop :=
  ∀ (n m : ℕ) (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (X i).Nonempty) (hcl : ∀ i, IsClosed (X i)) (hcv : ∀ i, Convex ℝ (X i))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (a : ℕ → Fin m → Fin m → ℝ) (α : ℕ → ℝ)
    (x v d φ : ℕ → Fin m → EuclideanSpace ℝ (Fin n)),
    (∀ i, ConvexOn ℝ Set.univ (f i)) →
    (∃ η : ℝ, 0 < η ∧ η < 1 ∧ (∀ k i, η ≤ a k i i) ∧ (∀ k i j, 0 < a k i j → η ≤ a k i j)) →
    (∀ k i j, 0 ≤ a k i j) →
    (∀ k i, ∑ j, a k i j = 1) →
    (∀ k j, ∑ i, a k i j = 1) →
    (∀ k, 0 < α k) →
    (∀ i, x 0 i ∈ X i) →
    (∀ k i, v k i = ∑ j, a k i j • x k j) →
    (∀ k i, IsSubgradient (f i) (v k i) (d k i)) →
    (∀ k i, x (k + 1) i = proj n (X i) (hne i) (hcl i) (hcv i) (v k i - α k • d k i)) →
    (∀ k i, φ k i = x (k + 1) i - (v k i - α k • d k i)) →
    ∀ z ∈ ⋂ i : Fin m, X i, ∀ k,
      ∑ i, ‖x (k + 1) i - z‖ ^ 2 ≤
        ∑ i, ‖x k i - z‖ ^ 2 + (α k) ^ 2 * ∑ i, ‖d k i‖ ^ 2
          - 2 * α k * ∑ i, (f i (v k i) - f i z) - ∑ i, ‖φ k i‖ ^ 2

theorem prove_claim_21 : claim_21 := by
  intro n m X hne hcl hcv f a α x v d φ _hf _hweights ha hr hc hα _hx0 hv hd hx hφ z hz k
  have hz' : ∀ i, z ∈ X i := Set.mem_iInter.1 hz
  have hper : ∀ i, ‖x (k + 1) i - z‖ ^ 2 ≤
      ‖v k i - z‖ ^ 2 + (α k) ^ 2 * ‖d k i‖ ^ 2
        - 2 * α k * (f i (v k i) - f i z) - ‖φ k i‖ ^ 2 := by
    intro i
    have hproj := prove_claim_2 n (X i) (hne i) (hcl i) (hcv i) (v k i - α k • d k i) z (hz' i)
    rw [← hx k i, ← hφ k i] at hproj
    have hexp : ‖v k i - α k • d k i - z‖ ^ 2
        = ‖v k i - z‖ ^ 2 + (α k) ^ 2 * ‖d k i‖ ^ 2 - 2 * α k * inner ℝ (d k i) (v k i - z) := by
      have h1 : v k i - α k • d k i - z = (v k i - z) - α k • d k i := by abel
      rw [h1, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (hα k).le,
        real_inner_smul_right, real_inner_comm (v k i - z) (d k i)]
      ring
    have hsg : f i (v k i) - f i z ≤ inner ℝ (d k i) (v k i - z) := by
      have h1 := hd k i z
      have h2 : inner ℝ (d k i) (z - v k i) = -inner ℝ (d k i) (v k i - z) := by
        rw [show z - v k i = -(v k i - z) from by abel, inner_neg_right]
      linarith
    have hmul : 2 * α k * (f i (v k i) - f i z) ≤ 2 * α k * inner ℝ (d k i) (v k i - z) :=
      mul_le_mul_of_nonneg_left hsg (by linarith [hα k])
    linarith
  have hsum_i := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ => hper i)
  have h10 := prove_claim_10 n m X hne hcl hcv a x v hv ha hr hc z hz' k
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum_i
  linarith

theorem exists_subseq_tendsto_zero_of_weighted_summable {α h : ℕ → ℝ}
    (hα : ∀ k, 0 < α k) (hα_nsum : ¬ Summable α) (hh_nn : ∀ k, 0 ≤ h k)
    (hsum : Summable (fun k => α k * h k)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Filter.Tendsto (fun r => h (ψ r)) Filter.atTop (nhds 0) := by
  have hinf : ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ k, K ≤ k ∧ h k < ε := by
    intro ε hε K
    by_contra hall
    push Not at hall
    have htail_sum : Summable (fun j => α (j + K)) := by
      have hdom : Summable (fun j => ε⁻¹ * (α (j + K) * h (j + K))) :=
        ((summable_nat_add_iff K).2 hsum).mul_left ε⁻¹
      refine Summable.of_nonneg_of_le (fun j => (hα (j + K)).le) (fun j => ?_) hdom
      have hge : ε ≤ h (j + K) := hall (j + K) (Nat.le_add_left K j)
      have h1 : ε * α (j + K) ≤ α (j + K) * h (j + K) := by
        have := mul_le_mul_of_nonneg_left hge (hα (j + K)).le
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hε.le)
      have h3 : ε⁻¹ * (ε * α (j + K)) = α (j + K) := by field_simp [hε.ne']
      linarith
    exact hα_nsum ((summable_nat_add_iff K).1 htail_sum)
  let ψ : ℕ → ℕ := Nat.rec
    (Classical.choose (hinf 1 one_pos 0))
    (fun r prev => Classical.choose (hinf ((r + 2 : ℝ)⁻¹) (by positivity) (prev + 1)))
  have hψ_mono : StrictMono ψ := by
    refine strictMono_nat_of_lt_succ (fun r => ?_)
    have hspec := Classical.choose_spec (hinf ((r + 2 : ℝ)⁻¹) (by positivity) (ψ r + 1))
    show ψ r < Classical.choose (hinf ((r + 2 : ℝ)⁻¹) (by positivity) (ψ r + 1))
    omega
  have hψ_lt : ∀ r, h (ψ r) < ((r : ℝ) + 1)⁻¹ := by
    intro r
    cases r with
    | zero =>
      have hspec := Classical.choose_spec (hinf 1 one_pos 0)
      simpa [ψ] using hspec.2
    | succ r =>
      have hspec := Classical.choose_spec (hinf ((r + 2 : ℝ)⁻¹) (by positivity) (ψ r + 1))
      have heq : ((r + 1 : ℕ) : ℝ) + 1 = (r : ℝ) + 2 := by push_cast; ring
      rw [heq]
      exact hspec.2
  have hinv0 : Filter.Tendsto (fun r : ℕ => ((r : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact ⟨ψ, hψ_mono, squeeze_zero (fun r => hh_nn (ψ r)) (fun r => (hψ_lt r).le) hinv0⟩

theorem sgd_equal_sets_dist_bound {n m : ℕ} (hm : 2 ≤ m)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hne : X.Nonempty) (hcl : IsClosed X) (hcv : Convex ℝ X)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (L : ℝ) (hL : 0 < L)
    (hsg_bd : ∀ i, ∀ u ∈ X, ∀ g, IsSubgradient (f i) u g → ‖g‖ ≤ L)
    (a : ℕ → Fin m → Fin m → ℝ) (α : ℕ → ℝ)
    (x v d : ℕ → Fin m → EuclideanSpace ℝ (Fin n))
    (η : ℝ) (B : ℕ) (hη0 : 0 < η) (hη1 : η < 1)
    (hdiag : ∀ k i, η ≤ a k i i) (hpos : ∀ k i j, 0 < a k i j → η ≤ a k i j)
    (ha : ∀ k i j, 0 ≤ a k i j) (hr : ∀ k i, ∑ j, a k i j = 1) (hc : ∀ k j, ∑ i, a k i j = 1)
    (hconn : ∀ j i, Relation.ReflTransGen (infEdge a) j i) (hB : 1 ≤ B)
    (hbound : ∀ j i, infEdge a j i → ∀ k, ∃ t, k ≤ t ∧ t < k + B ∧ 0 < a t i j)
    (hα : ∀ k, 0 < α k) (hx0 : ∀ i, x 0 i ∈ X)
    (hv : ∀ k i, v k i = ∑ j, a k i j • x k j)
    (hd : ∀ k i, IsSubgradient (f i) (v k i) (d k i))
    (hx : ∀ k i, x (k + 1) i = proj n X hne hcl hcv (v k i - α k • d k i)) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ β < 1 ∧
      ∀ k i, ‖x (k + 1) i - avg n m (x (k + 1))‖
        ≤ C * β ^ k * (∑ j, ‖x 0 j‖)
          + (2 * (m : ℝ) * C * L) * (∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * α (r - 1))
          + (4 * L) * α k := by
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  obtain ⟨C, β, hCpos, hβ0, hβ1, hrate⟩ :=
    transMat_geom_rate hm a η B hη0 hη1 hdiag hpos ha hr hc hconn hB hbound
  have hx_mem : ∀ k i, x k i ∈ X := by
    intro k
    induction k with
    | zero => exact hx0
    | succ k _ => intro i; rw [hx k i]; exact proj_mem n X hne hcl hcv _
  have hv_mem : ∀ k i, v k i ∈ X := by
    intro k i
    rw [hv k i]
    exact hcv.sum_mem (fun j _ => ha k i j) (hr k i) (fun j _ => hx_mem k j)
  have hd_le : ∀ k i, ‖d k i‖ ≤ L := fun k i => hsg_bd i (v k i) (hv_mem k i) (d k i) (hd k i)
  let φ : ℕ → Fin m → EuclideanSpace ℝ (Fin n) := fun k i => x (k + 1) i - (v k i - α k • d k i)
  have hφ_le : ∀ k i, ‖φ k i‖ ≤ α k * L := by
    intro k i
    have h2 := prove_claim_2 n X hne hcl hcv (v k i - α k • d k i) (v k i) (hv_mem k i)
    rw [← hx k i] at h2
    have hsub : v k i - α k • d k i - v k i = -(α k • d k i) := by abel
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (hα k).le] at h2
    have hsq1 : (α k * ‖d k i‖) ^ 2 ≤ (α k * L) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (hα k).le (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hd_le k i) (hα k).le) 2
    have hsq2 : ‖φ k i‖ ^ 2 ≤ (α k * L) ^ 2 := by
      dsimp only [φ]
      nlinarith [sq_nonneg ‖x (k + 1) i - v k i‖]
    nlinarith [norm_nonneg (φ k i), mul_nonneg (hα k).le hL.le]
  let p : ℕ → Fin m → EuclideanSpace ℝ (Fin n) := fun k i => -(α k • d k i) + φ k i
  have hrec : ∀ k i, x (k + 1) i = (∑ j, a k i j • x k j) + p k i := by
    intro k i
    dsimp only [p, φ]
    rw [← hv k i]
    abel
  have hp_le : ∀ k i, ‖p k i‖ ≤ 2 * L * α k := by
    intro k i
    calc ‖p k i‖ ≤ ‖-(α k • d k i)‖ + ‖φ k i‖ := norm_add_le _ _
      _ = α k * ‖d k i‖ + ‖φ k i‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg (hα k).le]
      _ ≤ α k * L + α k * L := by
          have := mul_le_mul_of_nonneg_left (hd_le k i) (hα k).le
          linarith [hφ_le k i]
      _ = 2 * L * α k := by ring
  refine ⟨C, β, hCpos, hβ0, hβ1, fun k i => ?_⟩
  have hmain := perturbed_avg_dist_le hm0 a x p C β hrec hc hrate 0 k (Nat.zero_le k) i
  have hsum_p : ∀ t, ∑ j, ‖p t j‖ ≤ (m : ℝ) * (2 * L * α t) := by
    intro t
    calc ∑ j, ‖p t j‖ ≤ ∑ _j : Fin m, (2 * L * α t) := Finset.sum_le_sum (fun j _ => hp_le t j)
      _ = (m : ℝ) * (2 * L * α t) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hconv_le : C * (∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * (∑ j, ‖p (r - 1) j‖))
      ≤ (2 * (m : ℝ) * C * L) * (∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * α (r - 1)) := by
    have h1 : ∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * (∑ j, ‖p (r - 1) j‖)
        ≤ ∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * ((m : ℝ) * (2 * L * α (r - 1))) := by
      apply Finset.sum_le_sum
      intro r _
      exact mul_le_mul_of_nonneg_left (hsum_p (r - 1)) (pow_nonneg hβ0.le _)
    have h2 : C * ∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * ((m : ℝ) * (2 * L * α (r - 1)))
        = (2 * (m : ℝ) * C * L) * ∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * α (r - 1) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _; ring
    linarith [mul_le_mul_of_nonneg_left h1 hCpos.le]
  have htail_le : ‖p k i‖ + (m : ℝ)⁻¹ * (∑ j, ‖p k j‖) ≤ (4 * L) * α k := by
    have h1 := hp_le k i
    have h2 := mul_le_mul_of_nonneg_left (hsum_p k) (inv_nonneg.2 hmR.le)
    have h3 : (m : ℝ)⁻¹ * ((m : ℝ) * (2 * L * α k)) = 2 * L * α k := by field_simp [hmR.ne']
    linarith
  simp only [Nat.sub_zero] at hmain
  linarith

def claim_22 : Prop :=
  ∀ (n m : ℕ) (_hm : 0 < m) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hne : X.Nonempty) (hcl : IsClosed X) (hcv : Convex ℝ X)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (a : ℕ → Fin m → Fin m → ℝ) (α : ℕ → ℝ)
    (x v d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin n)),
    (∀ i, ConvexOn ℝ Set.univ (f i)) →
    (∃ L : ℝ, 0 < L ∧ ∀ i, ∀ u ∈ X, ∀ g, IsSubgradient (f i) u g → ‖g‖ ≤ L) →
    (∃ η : ℝ, 0 < η ∧ η < 1 ∧ (∀ k i, η ≤ a k i i) ∧ (∀ k i j, 0 < a k i j → η ≤ a k i j)) →
    (∀ k i j, 0 ≤ a k i j) →
    (∀ k i, ∑ j, a k i j = 1) →
    (∀ k j, ∑ i, a k i j = 1) →
    (∀ j i, Relation.ReflTransGen (infEdge a) j i) →
    (∃ B : ℕ, 1 ≤ B ∧ ∀ j i, infEdge a j i → ∀ k, ∃ t, k ≤ t ∧ t < k + B ∧ 0 < a t i j) →
    (∀ k, 0 < α k) →
    (∀ i, x 0 i ∈ X) →
    (∀ k i, v k i = ∑ j, a k i j • x k j) →
    (∀ k i, IsSubgradient (f i) (v k i) (d k i)) →
    (∀ k i, x (k + 1) i = proj n X hne hcl hcv (v k i - α k • d k i)) →
    (∀ k, y k = avg n m (x k)) →
    Filter.Tendsto α Filter.atTop (nhds 0) →
    ∀ i, Filter.Tendsto (fun k => ‖x k i - y k‖) Filter.atTop (nhds 0)

theorem prove_claim_22 : claim_22 := by
  intro n m hm X hne hcl hcv f a α x v d y _hf ⟨L, hL, hsg_bd⟩
    ⟨η, hη0, hη1, hdiag, hpos⟩ ha hr hc hconn ⟨B, hB, hbound⟩
    hα hx0 hv hd hx hy hα0 i
  by_cases hm1 : m = 1
  · have h0 : ∀ k, ‖x k i - y k‖ = 0 := by
      intro k
      rw [hy k]
      have hall : ∀ j : Fin m, j = i := fun j => Fin.ext (by omega)
      have hsum : ∑ j : Fin m, x k j = x k i := by
        rw [Finset.sum_eq_single i]
        · intro j _ hji; exact absurd (hall j) hji
        · intro h; exact absurd (Finset.mem_univ i) h
      simp [avg, hsum, hm1]
    simp [h0]
  · have hm2 : 2 ≤ m := by omega
    obtain ⟨C, β, _hCpos, hβ0, hβ1, hdist⟩ :=
      sgd_equal_sets_dist_bound hm2 X hne hcl hcv f L hL hsg_bd a α x v d η B
        hη0 hη1 hdiag hpos ha hr hc hconn hB hbound hα hx0 hv hd hx
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have htop : Filter.Tendsto (fun k =>
          C * β ^ k * (∑ j, ‖x 0 j‖)
            + (2 * (m : ℝ) * C * L) * (∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * α (r - 1))
            + (4 * L) * α k) Filter.atTop (nhds 0) := by
      have ht1 : Filter.Tendsto (fun k => C * β ^ k * (∑ j, ‖x 0 j‖)) Filter.atTop (nhds 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).const_mul C
        simpa using this.mul_const (∑ j, ‖x 0 j‖)
      have ht2 : Filter.Tendsto (fun k =>
            (2 * (m : ℝ) * C * L) * (∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * α (r - 1)))
          Filter.atTop (nhds 0) := by
        have := conv_zero_of_tendsto_zero hβ0 hβ1 (fun k => (hα k).le) hα0
        simpa using this.const_mul (2 * (m : ℝ) * C * L)
      have ht3 : Filter.Tendsto (fun k => (4 * L) * α k) Filter.atTop (nhds 0) := by
        simpa using hα0.const_mul (4 * L)
      simpa using (ht1.add ht2).add ht3
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) htop
    rw [hy (k + 1)]
    exact hdist k i

def claim_23 : Prop :=
  ∀ (n m : ℕ) (_hm : 0 < m) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hne : X.Nonempty) (hcl : IsClosed X) (hcv : Convex ℝ X)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (a : ℕ → Fin m → Fin m → ℝ) (α : ℕ → ℝ)
    (x v d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin n)),
    (∀ i, ConvexOn ℝ Set.univ (f i)) →
    (∃ L : ℝ, 0 < L ∧ ∀ i, ∀ u ∈ X, ∀ g, IsSubgradient (f i) u g → ‖g‖ ≤ L) →
    (∃ η : ℝ, 0 < η ∧ η < 1 ∧ (∀ k i, η ≤ a k i i) ∧ (∀ k i j, 0 < a k i j → η ≤ a k i j)) →
    (∀ k i j, 0 ≤ a k i j) →
    (∀ k i, ∑ j, a k i j = 1) →
    (∀ k j, ∑ i, a k i j = 1) →
    (∀ j i, Relation.ReflTransGen (infEdge a) j i) →
    (∃ B : ℕ, 1 ≤ B ∧ ∀ j i, infEdge a j i → ∀ k, ∃ t, k ≤ t ∧ t < k + B ∧ 0 < a t i j) →
    (∀ k, 0 < α k) →
    (∀ i, x 0 i ∈ X) →
    (∀ k i, v k i = ∑ j, a k i j • x k j) →
    (∀ k i, IsSubgradient (f i) (v k i) (d k i)) →
    (∀ k i, x (k + 1) i = proj n X hne hcl hcv (v k i - α k • d k i)) →
    (∀ k, y k = avg n m (x k)) →
    Summable (fun k => (α k) ^ 2) →
    ∀ i, Summable (fun k => α (k + 1) * ‖x (k + 1) i - y (k + 1)‖)

theorem prove_claim_23 : claim_23 := by
  intro n m hm X hne hcl hcv f a α x v d y _hf ⟨L, hL, hsg_bd⟩
    ⟨η, hη0, hη1, hdiag, hpos⟩ ha hr hc hconn ⟨B, hB, hbound⟩
    hα hx0 hv hd hx hy hα2 i
  by_cases hm1 : m = 1
  · have h0 : (fun k => α (k + 1) * ‖x (k + 1) i - y (k + 1)‖) = fun _ => (0 : ℝ) := by
      funext k
      rw [hy (k + 1)]
      have hall : ∀ j : Fin m, j = i := fun j => Fin.ext (by omega)
      have hsum : ∑ j : Fin m, x (k + 1) j = x (k + 1) i := by
        rw [Finset.sum_eq_single i]
        · intro j _ hji; exact absurd (hall j) hji
        · intro h; exact absurd (Finset.mem_univ i) h
      simp [avg, hsum, hm1]
    rw [h0]
    exact summable_zero
  · have hm2 : 2 ≤ m := by omega
    obtain ⟨C, β, hCpos, hβ0, hβ1, hdist⟩ :=
      sgd_equal_sets_dist_bound hm2 X hne hcl hcv f L hL hsg_bd a α x v d η B
        hη0 hη1 hdiag hpos ha hr hc hconn hB hbound hα hx0 hv hd hx
    have hα2_shift : Summable (fun k => (α (k + 1)) ^ 2) := (summable_nat_add_iff 1).2 hα2
    have hβ2_sum : Summable (fun k : ℕ => (β ^ 2) ^ k) :=
      summable_geometric_of_lt_one (by positivity) (by nlinarith)
    have hconv_sum : Summable (fun k => ∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * (α (r - 1)) ^ 2) := by
      have h8 := prove_claim_8 β (fun l => (α l) ^ 2) hβ0 hβ1 (fun l => sq_pos_of_pos (hα l)) hα2
      rw [← summable_nat_add_iff 1]
      have heq : (fun k => ∑ r ∈ Finset.Icc 1 (k + 1), β ^ (k + 1 - r) * (α (r - 1)) ^ 2)
          = (fun k => ∑ l ∈ Finset.range (k + 1), β ^ (k - l) * (α l) ^ 2) := by
        funext k
        refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
        · intro r1 hr1 r2 hr2 heq; simp only [Finset.mem_Icc] at hr1 hr2; omega
        · intro l hl; simp only [Finset.mem_range] at hl
          exact ⟨l + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
        · intro r hr; simp only [Finset.mem_Icc] at hr; congr 2; omega
      rw [heq]
      exact h8
    let S0 : ℝ := ∑ j, ‖x 0 j‖
    have hS0nn : 0 ≤ S0 := Finset.sum_nonneg (fun j _ => norm_nonneg _)
    let dom : ℕ → ℝ := fun k =>
      (C * S0) * ((α (k + 1)) ^ 2 + (β ^ 2) ^ k)
        + ((m : ℝ) * C * L * (1 - β)⁻¹) * (α (k + 1)) ^ 2
        + ((m : ℝ) * C * L) * (∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * (α (r - 1)) ^ 2)
        + (2 * L) * ((α (k + 1)) ^ 2 + (α k) ^ 2)
    have hdom_sum : Summable dom := by
      dsimp only [dom]
      exact (((hα2_shift.add hβ2_sum).mul_left (C * S0)).add
        (hα2_shift.mul_left ((m : ℝ) * C * L * (1 - β)⁻¹))).add
        (hconv_sum.mul_left ((m : ℝ) * C * L)) |>.add
        ((hα2_shift.add hα2).mul_left (2 * L))
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hα (k + 1)).le (norm_nonneg _))
      (fun k => ?_) hdom_sum
    have h1 := mul_le_mul_of_nonneg_left (hdist k i) (hα (k + 1)).le
    rw [hy (k + 1)]
    have hpart1 : α (k + 1) * (C * β ^ k * S0) ≤ (C * S0) * ((α (k + 1)) ^ 2 + (β ^ 2) ^ k) := by
      have hsq : α (k + 1) * β ^ k ≤ (α (k + 1)) ^ 2 + (β ^ 2) ^ k := by
        have hpow : (β ^ 2) ^ k = (β ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
        rw [hpow]
        nlinarith [sq_nonneg (α (k + 1) - β ^ k), sq_nonneg (α (k + 1)), sq_nonneg (β ^ k)]
      have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hCpos.le hS0nn)
      linarith
    have hpart2 : α (k + 1) * ((2 * (m : ℝ) * C * L) *
          (∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * α (r - 1)))
        ≤ ((m : ℝ) * C * L * (1 - β)⁻¹) * (α (k + 1)) ^ 2
          + ((m : ℝ) * C * L) * (∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * (α (r - 1)) ^ 2) := by
      have hsum_geom : ∑ r ∈ Finset.Icc 1 k, β ^ (k - r) ≤ (1 - β)⁻¹ := by
        cases k with
        | zero =>
          simp only [show Finset.Icc 1 0 = ∅ from Finset.Icc_eq_empty (by omega), Finset.sum_empty]
          have : 0 < 1 - β := by linarith
          positivity
        | succ k =>
          have hbij : ∑ r ∈ Finset.Icc 1 (k + 1), β ^ (k + 1 - r)
              = ∑ t ∈ Finset.range (k + 1), β ^ t := by
            refine Finset.sum_bij (fun r _ => k + 1 - r) ?_ ?_ ?_ ?_
            · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
            · intro r1 hr1 r2 hr2 heq; simp only [Finset.mem_Icc] at hr1 hr2; omega
            · intro t ht; simp only [Finset.mem_range] at ht
              exact ⟨k + 1 - t, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
            · intro r hr; rfl
          rw [hbij]
          exact geom_partial_le β hβ0.le hβ1 (k + 1)
      have h2sum : 2 * α (k + 1) * (∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * α (r - 1))
          ≤ (1 - β)⁻¹ * (α (k + 1)) ^ 2 + ∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * (α (r - 1)) ^ 2 := by
        have hstep : ∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * (2 * α (k + 1) * α (r - 1))
            ≤ ∑ r ∈ Finset.Icc 1 k, (β ^ (k - r) * (α (k + 1)) ^ 2 + β ^ (k - r) * (α (r - 1)) ^ 2) := by
          apply Finset.sum_le_sum
          intro r _
          have ham : 2 * α (k + 1) * α (r - 1) ≤ (α (k + 1)) ^ 2 + (α (r - 1)) ^ 2 := by
            nlinarith [sq_nonneg (α (k + 1) - α (r - 1))]
          have hmul := mul_le_mul_of_nonneg_left ham (pow_nonneg hβ0.le (k - r))
          linarith
        have hL_eq : 2 * α (k + 1) * (∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * α (r - 1))
            = ∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * (2 * α (k + 1) * α (r - 1)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
        rw [← hL_eq, Finset.sum_add_distrib, ← Finset.sum_mul] at hstep
        have hg := mul_le_mul_of_nonneg_right hsum_geom (sq_nonneg (α (k + 1)))
        linarith
      have hmCL_nn : 0 ≤ (m : ℝ) * C * L := by positivity
      have hmul := mul_le_mul_of_nonneg_left h2sum hmCL_nn
      linarith
    have hpart3 : α (k + 1) * ((4 * L) * α k) ≤ (2 * L) * ((α (k + 1)) ^ 2 + (α k) ^ 2) := by
      have ham : 2 * α (k + 1) * α k ≤ (α (k + 1)) ^ 2 + (α k) ^ 2 := by
        nlinarith [sq_nonneg (α (k + 1) - α k)]
      have hmul := mul_le_mul_of_nonneg_left ham (by linarith : (0 : ℝ) ≤ 2 * L)
      linarith
    dsimp only [dom]
    have hdist_expand : α (k + 1) * (C * β ^ k * S0
          + (2 * (m : ℝ) * C * L) * (∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * α (r - 1))
          + (4 * L) * α k)
        = α (k + 1) * (C * β ^ k * S0)
          + α (k + 1) * ((2 * (m : ℝ) * C * L) * (∑ r ∈ Finset.Icc 1 k, β ^ (k - r) * α (r - 1)))
          + α (k + 1) * ((4 * L) * α k) := by ring
    dsimp only [S0] at hpart1 hdist_expand
    linarith

theorem tendsto_zero_of_sq_summable {α : ℕ → ℝ} (hα : ∀ k, 0 < α k)
    (hα2 : Summable (fun k => (α k) ^ 2)) : Filter.Tendsto α Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun k => (α k) ^ 2) Filter.atTop (nhds 0) := hα2.tendsto_atTop_zero
  have h1 : Filter.Tendsto (fun k => Real.sqrt ((α k) ^ 2)) Filter.atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h0
  rw [Real.sqrt_zero] at h1
  simpa [Real.sqrt_sq (hα _).le] using h1

theorem tendsto_zero_of_sum_sq_tendsto_zero {n m : ℕ}
    {x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)} {xs : EuclideanSpace ℝ (Fin n)}
    (hsum : Filter.Tendsto (fun k => ∑ i, ‖x k i - xs‖ ^ 2) Filter.atTop (nhds 0)) (i : Fin m) :
    Filter.Tendsto (fun k => ‖x k i - xs‖) Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun k => ‖x k i - xs‖ ^ 2) Filter.atTop (nhds 0) :=
    squeeze_zero (fun k => sq_nonneg _)
      (fun k => Finset.single_le_sum (f := fun l => ‖x k l - xs‖ ^ 2)
        (fun l _ => sq_nonneg _) (Finset.mem_univ i)) hsum
  have h1 : Filter.Tendsto (fun k => Real.sqrt (‖x k i - xs‖ ^ 2)) Filter.atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at h1
  simpa [Real.sqrt_sq (norm_nonneg _)] using h1

def claim_24 : Prop :=
  ∀ (n m : ℕ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hne : X.Nonempty) (hcl : IsClosed X) (hcv : Convex ℝ X)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (a : ℕ → Fin m → Fin m → ℝ) (α : ℕ → ℝ)
    (x v d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)),
    (∀ i, ConvexOn ℝ Set.univ (f i)) →
    (∃ L : ℝ, 0 < L ∧ ∀ i, ∀ u ∈ X, ∀ g, IsSubgradient (f i) u g → ‖g‖ ≤ L) →
    (∃ η : ℝ, 0 < η ∧ η < 1 ∧ (∀ k i, η ≤ a k i i) ∧ (∀ k i j, 0 < a k i j → η ≤ a k i j)) →
    (∀ k i j, 0 ≤ a k i j) →
    (∀ k i, ∑ j, a k i j = 1) →
    (∀ k j, ∑ i, a k i j = 1) →
    (∀ j i, Relation.ReflTransGen (infEdge a) j i) →
    (∃ B : ℕ, 1 ≤ B ∧ ∀ j i, infEdge a j i → ∀ k, ∃ t, k ≤ t ∧ t < k + B ∧ 0 < a t i j) →
    (∀ k, 0 < α k) →
    (∀ i, x 0 i ∈ X) →
    (∀ k i, v k i = ∑ j, a k i j • x k j) →
    (∀ k i, IsSubgradient (f i) (v k i) (d k i)) →
    (∀ k i, x (k + 1) i = proj n X hne hcl hcv (v k i - α k • d k i)) →
    ¬ Summable α →
    Summable (fun k => (α k) ^ 2) →
    (∃ z, IsOpt X f z) →
    ∃ xs, IsOpt X f xs ∧ ∀ i, Filter.Tendsto (fun k => ‖x k i - xs‖) Filter.atTop (nhds 0)

theorem prove_claim_24 : claim_24 := by
  intro n m X hne hcl hcv f a α x v d hf ⟨L, hL, hsg_bd⟩
    hweights ha hr hc hconn hinterval hα hx0 hv hd hx hα_nsum hα2 ⟨z0, hz0⟩
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨z0, hz0, fun i => Fin.elim0 i⟩
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let y : ℕ → EuclideanSpace ℝ (Fin n) := fun k => avg n m (x k)
  let φ : ℕ → Fin m → EuclideanSpace ℝ (Fin n) := fun k i => x (k + 1) i - (v k i - α k • d k i)
  have hα0 : Filter.Tendsto α Filter.atTop (nhds 0) := tendsto_zero_of_sq_summable hα hα2
  have h22 : ∀ i, Filter.Tendsto (fun k => ‖x k i - y k‖) Filter.atTop (nhds 0) :=
    prove_claim_22 n m hm X hne hcl hcv f a α x v d y hf ⟨L, hL, hsg_bd⟩
      hweights ha hr hc hconn hinterval hα hx0 hv hd hx (fun _ => rfl) hα0
  have h23 : ∀ i, Summable (fun k => α k * ‖x k i - y k‖) := fun i =>
    (summable_nat_add_iff 1).1
      (prove_claim_23 n m hm X hne hcl hcv f a α x v d y hf ⟨L, hL, hsg_bd⟩
        hweights ha hr hc hconn hinterval hα hx0 hv hd hx (fun _ => rfl) hα2 i)
  have hx_mem : ∀ k i, x k i ∈ X := by
    intro k
    induction k with
    | zero => exact hx0
    | succ k _ => intro i; rw [hx k i]; exact proj_mem n X hne hcl hcv _
  have hv_mem : ∀ k i, v k i ∈ X := fun k i => by
    rw [hv k i]
    exact hcv.sum_mem (fun j _ => ha k i j) (hr k i) (fun j _ => hx_mem k j)
  have hy_mem : ∀ k, y k ∈ X := fun k => by
    have hsum1 : ∑ _j : Fin m, (m : ℝ)⁻¹ = 1 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hmR.ne']
    have hy_eq : y k = ∑ j : Fin m, (m : ℝ)⁻¹ • x k j := by
      simp [y, avg, Finset.smul_sum]
    rw [hy_eq]
    exact hcv.sum_mem (fun _ _ => by positivity) hsum1 (fun j _ => hx_mem k j)
  have hd_le : ∀ k i, ‖d k i‖ ≤ L := fun k i => hsg_bd i (v k i) (hv_mem k i) (d k i) (hd k i)
  have hlip : ∀ k i, f i (y k) - f i (v k i) ≤ L * ‖v k i - y k‖ := by
    intro k i
    obtain ⟨g, hg⟩ := exists_subgradient (f i) (hf i) (y k)
    have hgL : ‖g‖ ≤ L := hsg_bd i (y k) (hy_mem k) g hg
    have h1 := hg (v k i)
    have h2 : inner ℝ g (y k - v k i) ≤ ‖g‖ * ‖y k - v k i‖ := real_inner_le_norm g (y k - v k i)
    have h3 : inner ℝ g (y k - v k i) = -inner ℝ g (v k i - y k) := by
      rw [show y k - v k i = -(v k i - y k) from by abel, inner_neg_right]
    rw [norm_sub_rev (y k) (v k i)] at h2
    have h4 : ‖g‖ * ‖v k i - y k‖ ≤ L * ‖v k i - y k‖ :=
      mul_le_mul_of_nonneg_right hgL (norm_nonneg _)
    linarith
  have hv_y_sum : ∀ k, ∑ i, ‖v k i - y k‖ ≤ ∑ j, ‖x k j - y k‖ := by
    intro k
    have hper : ∀ i, ‖v k i - y k‖ ≤ ∑ j, a k i j * ‖x k j - y k‖ := by
      intro i
      have hsub : v k i - y k = ∑ j, a k i j • (x k j - y k) := by
        rw [hv k i]; exact wsub (a k i) (x k) (y k) (hr k i)
      rw [hsub]
      calc ‖∑ j, a k i j • (x k j - y k)‖ ≤ ∑ j, ‖a k i j • (x k j - y k)‖ := norm_sum_le _ _
        _ = ∑ j, a k i j * ‖x k j - y k‖ :=
            Finset.sum_congr rfl (fun j _ => by rw [norm_smul, Real.norm_of_nonneg (ha k i j)])
    calc ∑ i, ‖v k i - y k‖ ≤ ∑ i, ∑ j, a k i j * ‖x k j - y k‖ := Finset.sum_le_sum (fun i _ => hper i)
      _ = ∑ j, ∑ i, a k i j * ‖x k j - y k‖ := Finset.sum_comm
      _ = ∑ j, (∑ i, a k i j) * ‖x k j - y k‖ := Finset.sum_congr rfl (fun j _ => by rw [Finset.sum_mul])
      _ = ∑ j, ‖x k j - y k‖ := Finset.sum_congr rfl (fun j _ => by rw [hc k j, one_mul])
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun u => ∑ i, f i u
  let β : ℕ → ℝ := fun k => (m : ℝ) * L ^ 2 * (α k) ^ 2 + 2 * L * (α k * ∑ j, ‖x k j - y k‖)
  have hβ_nn : ∀ k, 0 ≤ β k := fun k => by
    dsimp only [β]
    have hsum_nn : 0 ≤ ∑ j, ‖x k j - y k‖ := Finset.sum_nonneg (fun j _ => norm_nonneg _)
    have h1 : 0 ≤ (m : ℝ) * L ^ 2 * (α k) ^ 2 := by positivity
    have h2 : 0 ≤ 2 * L * (α k * ∑ j, ‖x k j - y k‖) :=
      mul_nonneg (by linarith) (mul_nonneg (hα k).le hsum_nn)
    linarith
  have hβ_sum : Summable β := by
    dsimp only [β]
    have hsum23 : Summable (fun k => ∑ j, α k * ‖x k j - y k‖) :=
      summable_sum (fun j _ => h23 j)
    have hsum23' : Summable (fun k => α k * ∑ j, ‖x k j - y k‖) := by
      simpa [Finset.mul_sum] using hsum23
    exact (hα2.mul_left ((m : ℝ) * L ^ 2)).add (hsum23'.mul_left (2 * L))
  have hmain_step : ∀ z ∈ X, ∀ k,
      ∑ i, ‖x (k + 1) i - z‖ ^ 2 + 2 * α k * (F (y k) - F z)
        ≤ ∑ i, ‖x k i - z‖ ^ 2 + β k := by
    intro z hz k
    have h21 := prove_claim_21 n m (fun _ => X) (fun _ => hne) (fun _ => hcl) (fun _ => hcv)
      f a α x v d φ hf hweights ha hr hc hα hx0 hv hd hx (fun _ _ => rfl)
      z (Set.mem_iInter.2 (fun _ => hz)) k
    have hdsum : ∑ i, ‖d k i‖ ^ 2 ≤ (m : ℝ) * L ^ 2 := by
      calc ∑ i, ‖d k i‖ ^ 2 ≤ ∑ _i : Fin m, L ^ 2 :=
            Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hd_le k i) 2)
        _ = (m : ℝ) * L ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hφnn : 0 ≤ ∑ i, ‖φ k i‖ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hsplit_f : ∑ i, (f i (v k i) - f i z)
        = (F (y k) - F z) - ∑ i, (f i (y k) - f i (v k i)) := by
      dsimp only [F]
      simp only [Finset.sum_sub_distrib]
      ring
    have hlip_sum : ∑ i, (f i (y k) - f i (v k i)) ≤ L * ∑ j, ‖x k j - y k‖ := by
      calc ∑ i, (f i (y k) - f i (v k i))
          ≤ ∑ i, L * ‖v k i - y k‖ := Finset.sum_le_sum (fun i _ => hlip k i)
        _ = L * ∑ i, ‖v k i - y k‖ := by rw [← Finset.mul_sum]
        _ ≤ L * ∑ j, ‖x k j - y k‖ := mul_le_mul_of_nonneg_left (hv_y_sum k) hL.le
    have h1 := mul_le_mul_of_nonneg_left hdsum (sq_nonneg (α k))
    have h2 := mul_le_mul_of_nonneg_left hlip_sum (by linarith [hα k] : 0 ≤ 2 * α k)
    rw [hsplit_f] at h21
    dsimp only [β]
    linarith
  have hconv_opt : ∀ z, IsOpt X f z → ∃ c : ℝ,
      Filter.Tendsto (fun k => ∑ i, ‖x k i - z‖ ^ 2) Filter.atTop (nhds c) := by
    intro z hz
    refine quasi_fejer_tendsto (fun k => Finset.sum_nonneg (fun i _ => sq_nonneg _)) hβ_nn hβ_sum
      (fun k => ?_)
    have hfz : 0 ≤ F (y k) - F z := by linarith [hz.2 (y k) (hy_mem k)]
    have hterm : 0 ≤ 2 * α k * (F (y k) - F z) := mul_nonneg (by linarith [hα k]) hfz
    linarith [hmain_step z hz.1 k]
  have hf_sum : Summable (fun k => α k * (F (y k) - F z0)) := by
    have htel : ∀ N, 2 * ∑ k ∈ Finset.range N, α k * (F (y k) - F z0)
        ≤ (∑ i, ‖x 0 i - z0‖ ^ 2) + ∑ k ∈ Finset.range N, β k := by
      intro N
      have haux : ∀ N, ∑ i, ‖x N i - z0‖ ^ 2 + 2 * ∑ k ∈ Finset.range N, α k * (F (y k) - F z0)
          ≤ (∑ i, ‖x 0 i - z0‖ ^ 2) + ∑ k ∈ Finset.range N, β k := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hs := hmain_step z0 hz0.1 N
          linarith
      have hnn : 0 ≤ ∑ i, ‖x N i - z0‖ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      linarith [haux N]
    refine summable_of_sum_range_le (c := ((∑ i, ‖x 0 i - z0‖ ^ 2) + ∑' k, β k) / 2)
      (fun k => mul_nonneg (hα k).le (by linarith [hz0.2 (y k) (hy_mem k)])) (fun N => ?_)
    have h1 := htel N
    have h2 := hβ_sum.sum_le_tsum (Finset.range N) (fun k _ => hβ_nn k)
    linarith
  obtain ⟨ψ, hψ_mono, hψ_f⟩ := exists_subseq_tendsto_zero_of_weighted_summable hα hα_nsum
    (fun k => by linarith [hz0.2 (y k) (hy_mem k)]) hf_sum
  have hbdd_M : ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ∑ i, ‖x k i - z0‖ ^ 2 ≤ M := by
    refine ⟨(∑ i, ‖x 0 i - z0‖ ^ 2) + ∑' k, β k,
      add_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (tsum_nonneg hβ_nn), fun k => ?_⟩
    have haux : ∀ N, ∑ i, ‖x N i - z0‖ ^ 2 ≤ (∑ i, ‖x 0 i - z0‖ ^ 2) + ∑ j ∈ Finset.range N, β j := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have hfz : 0 ≤ F (y N) - F z0 := by linarith [hz0.2 (y N) (hy_mem N)]
        have hterm : 0 ≤ 2 * α N * (F (y N) - F z0) := mul_nonneg (by linarith [hα N]) hfz
        linarith [hmain_step z0 hz0.1 N]
    have h2 := hβ_sum.sum_le_tsum (Finset.range k) (fun j _ => hβ_nn j)
    linarith [haux k]
  obtain ⟨M, hMnn, hM⟩ := hbdd_M
  have hy_ball : ∀ k, y k ∈ Metric.closedBall z0 (M + 1) := by
    intro k
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsum : ∑ j, (x k j - z0) = (∑ j, x k j) - (m : ℝ) • z0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      exact congrArg (fun v => (∑ j, x k j) - v) (Nat.cast_smul_eq_nsmul ℝ m z0).symm
    have havg : y k - z0 = (m : ℝ)⁻¹ • ∑ j, (x k j - z0) := by
      rw [hsum]; simp only [y, avg, smul_sub, smul_smul, inv_mul_cancel₀ hmR.ne', one_smul]
    have hnorm_j : ∀ j, ‖x k j - z0‖ ≤ M + 1 := by
      intro j
      have hsq : ‖x k j - z0‖ ^ 2 ≤ M :=
        (Finset.single_le_sum (f := fun l => ‖x k l - z0‖ ^ 2)
          (fun l _ => sq_nonneg _) (Finset.mem_univ j)).trans (hM k)
      nlinarith [sq_nonneg (‖x k j - z0‖ - 1), norm_nonneg (x k j - z0)]
    calc ‖y k - z0‖
        = (m : ℝ)⁻¹ * ‖∑ j, (x k j - z0)‖ := by rw [havg, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (m : ℝ)⁻¹ * ∑ j, ‖x k j - z0‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, (M + 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hnorm_j j)) (by positivity)
      _ = M + 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hmR.ne']
  obtain ⟨xs, _, ρ, hρ_mono, hρ_tend⟩ :=
    (isCompact_closedBall z0 (M + 1)).tendsto_subseq (fun r => hy_ball (ψ r))
  have hxs_mem : xs ∈ X :=
    hcl.mem_of_tendsto hρ_tend (Filter.Eventually.of_forall (fun t => hy_mem (ψ (ρ t))))
  have hF_cont : Continuous F :=
    continuous_finsetSum Finset.univ (fun i _ => continuousOn_univ.1 ((hf i).continuousOn isOpen_univ))
  have hF_eq : F xs = F z0 := by
    have h1 : Filter.Tendsto (fun t => F (y (ψ (ρ t)))) Filter.atTop (nhds (F xs)) :=
      (hF_cont.tendsto xs).comp hρ_tend
    have h2 : Filter.Tendsto (fun t => F (y (ψ (ρ t))) - F z0) Filter.atTop (nhds 0) :=
      hψ_f.comp hρ_mono.tendsto_atTop
    have h3 : Filter.Tendsto (fun t => F (y (ψ (ρ t)))) Filter.atTop (nhds (F z0)) := by
      simpa [sub_add_cancel] using h2.add (tendsto_const_nhds (x := F z0))
    exact tendsto_nhds_unique h1 h3
  have hxs_opt : IsOpt X f xs := ⟨hxs_mem, fun u hu => by
    show F xs ≤ F u; rw [hF_eq]; exact hz0.2 u hu⟩
  obtain ⟨c, hc_tend⟩ := hconv_opt xs hxs_opt
  have hsub_x : ∀ i, Filter.Tendsto (fun t => ‖x (ψ (ρ t)) i - xs‖ ^ 2) Filter.atTop (nhds 0) := by
    intro i
    have hxy : Filter.Tendsto (fun t => ‖x (ψ (ρ t)) i - y (ψ (ρ t))‖) Filter.atTop (nhds 0) :=
      (h22 i).comp (hψ_mono.comp hρ_mono).tendsto_atTop
    have hyxs : Filter.Tendsto (fun t => ‖y (ψ (ρ t)) - xs‖) Filter.atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hρ_tend
    have hnorm0 : Filter.Tendsto (fun t => ‖x (ψ (ρ t)) i - xs‖) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) (by simpa using hxy.add hyxs)
      simpa [sub_add_sub_cancel] using norm_add_le (x (ψ (ρ t)) i - y (ψ (ρ t))) (y (ψ (ρ t)) - xs)
    simpa using hnorm0.pow 2
  have hsub_sum : Filter.Tendsto (fun t => ∑ i, ‖x (ψ (ρ t)) i - xs‖ ^ 2) Filter.atTop (nhds 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hsub_x i)
  have hc0 : c = 0 :=
    tendsto_nhds_unique (hc_tend.comp (hψ_mono.comp hρ_mono).tendsto_atTop) hsub_sum
  rw [hc0] at hc_tend
  exact ⟨xs, hxs_opt, fun i => tendsto_zero_of_sum_sq_tendsto_zero hc_tend i⟩

def claim_25 : Prop :=
  ∀ (n m : ℕ) (_hm : 0 < m) (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (X i).Nonempty) (hcl : ∀ i, IsClosed (X i)) (hcv : ∀ i, Convex ℝ (X i))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (a : ℕ → Fin m → Fin m → ℝ) (α : ℕ → ℝ)
    (x v d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)),
    (∀ i, ConvexOn ℝ Set.univ (f i)) →
    (∃ xbar : EuclideanSpace ℝ (Fin n), ∃ δ : ℝ, 0 < δ ∧ ∀ z, ‖z - xbar‖ ≤ δ → ∀ i, z ∈ X i) →
    (∃ B : ℝ, 0 < B ∧ ∀ i, ∀ u ∈ X i, ‖u‖ ≤ B) →
    (∀ k i j, a k i j = 1 / (m : ℝ)) →
    (∀ k, 0 < α k) →
    (∀ i, x 0 i ∈ X i) →
    (∀ k i, v k i = ∑ j, a k i j • x k j) →
    (∀ k i, IsSubgradient (f i) (v k i) (d k i)) →
    (∀ k i, x (k + 1) i = proj n (X i) (hne i) (hcl i) (hcv i) (v k i - α k • d k i)) →
    ¬ Summable α →
    Summable (fun k => (α k) ^ 2) →
    ∃ xs, IsOpt (⋂ i : Fin m, X i) f xs ∧
      ∀ i, Filter.Tendsto (fun k => x k i) Filter.atTop (nhds xs)

theorem prove_claim_25 : claim_25 := by
  intro n m hm X hne hcl hcv f a α x v d hf
    ⟨xbar, δ, hδ, hball⟩ ⟨B, hB, hcompact⟩ ha_unif hα hx0 hv hd hx hα_nsum hα2
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let Xint : Set (EuclideanSpace ℝ (Fin n)) := ⋂ i : Fin m, X i
  have hxbar_mem : xbar ∈ Xint := Set.mem_iInter.2 (hball xbar (by simp [hδ.le]))
  have hXint_cl : IsClosed Xint := isClosed_iInter hcl
  have hXint_sub : Xint ⊆ Metric.closedBall 0 B := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hcompact ⟨0, hm⟩ u (Set.mem_iInter.1 hu ⟨0, hm⟩)
  have hXint_comp : IsCompact Xint := (isCompact_closedBall 0 B).of_isClosed_subset hXint_cl hXint_sub
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun u => ∑ i, f i u
  have hF_cont : Continuous F :=
    continuous_finsetSum Finset.univ (fun i _ => continuousOn_univ.1 ((hf i).continuousOn isOpen_univ))
  obtain ⟨z0, hz0_mem, hz0_min⟩ := hXint_comp.exists_isMinOn ⟨xbar, hxbar_mem⟩ hF_cont.continuousOn
  have hz0_opt : IsOpt Xint f z0 := ⟨hz0_mem, fun u hu => hz0_min hu⟩
  obtain ⟨L, hL, hsg_bd⟩ := exists_subgradient_bound_on_ball f hf B hB
  have hweights : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ (∀ k i, η ≤ a k i i) ∧
      (∀ k i j, 0 < a k i j → η ≤ a k i j) := by
    refine ⟨1 / ((m : ℝ) + 1), by positivity, ?_, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]; linarith
    · intro k i; rw [ha_unif]; exact one_div_le_one_div_of_le hmR (by linarith)
    · intro k i j _; rw [ha_unif]; exact one_div_le_one_div_of_le hmR (by linarith)
  have ha : ∀ k i j, 0 ≤ a k i j := fun k i j => by rw [ha_unif]; positivity
  have hr : ∀ k i, ∑ j, a k i j = 1 := fun k i => by
    simp only [ha_unif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hmR.ne']
  have hc : ∀ k j, ∑ i, a k i j = 1 := fun k j => by
    simp only [ha_unif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hmR.ne']
  have hx_mem : ∀ k i, x k i ∈ X i := by
    intro k
    induction k with
    | zero => exact hx0
    | succ k _ => intro i; rw [hx k i]; exact proj_mem n (X i) (hne i) (hcl i) (hcv i) _
  let xhat : ℕ → EuclideanSpace ℝ (Fin n) := fun k => avg n m (x k)
  let s : ℕ → EuclideanSpace ℝ (Fin n) := fun k => svec n m X xbar (xhat k) δ
  let φ : ℕ → Fin m → EuclideanSpace ℝ (Fin n) := fun k i => x (k + 1) i - (v k i - α k • d k i)
  have hv_eq : ∀ k i, v k i = xhat k := fun k i => by
    rw [hv k i]; simp [xhat, avg, ha_unif, one_div, Finset.smul_sum]
  have hs_mem : ∀ k, s k ∈ Xint := fun k =>
    prove_claim_3 n m hm X (x k) xbar δ hcl hcv (hx_mem k) hδ hball
  have hx_norm : ∀ k i, ‖x k i‖ ≤ B := fun k i => hcompact i (x k i) (hx_mem k i)
  have hxbar_norm : ‖xbar‖ ≤ B := hcompact ⟨0, hm⟩ xbar (Set.mem_iInter.1 hxbar_mem ⟨0, hm⟩)
  have hv_norm : ∀ k i, ‖v k i‖ ≤ B := by
    intro k i
    rw [hv_eq k i]
    calc ‖xhat k‖ = (m : ℝ)⁻¹ * ‖∑ j, x k j‖ := by
          simp only [xhat, avg, norm_smul]
          rw [Real.norm_of_nonneg (by positivity)]
      _ ≤ (m : ℝ)⁻¹ * ∑ j, ‖x k j‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hx_norm k j)) (by positivity)
      _ = B := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hmR.ne']
  have hs_norm : ∀ k, ‖s k‖ ≤ B := fun k => hcompact ⟨0, hm⟩ (s k) (Set.mem_iInter.1 (hs_mem k) ⟨0, hm⟩)
  have hd_le : ∀ k i, ‖d k i‖ ≤ L := fun k i => hsg_bd i (v k i) (hv_norm k i) (d k i) (hd k i)
  have hlip_s : ∀ k i, f i (s k) - f i (v k i) ≤ L * ‖v k i - s k‖ := by
    intro k i
    obtain ⟨g, hg⟩ := exists_subgradient (f i) (hf i) (s k)
    have hgL : ‖g‖ ≤ L := hsg_bd i (s k) (hs_norm k) g hg
    have h1 := hg (v k i)
    have h2 : inner ℝ g (s k - v k i) ≤ ‖g‖ * ‖s k - v k i‖ := real_inner_le_norm g (s k - v k i)
    have h3 : inner ℝ g (s k - v k i) = -inner ℝ g (v k i - s k) := by
      rw [show s k - v k i = -(v k i - s k) from by abel, inner_neg_right]
    rw [norm_sub_rev (s k) (v k i)] at h2
    have h4 : ‖g‖ * ‖v k i - s k‖ ≤ L * ‖v k i - s k‖ :=
      mul_le_mul_of_nonneg_right hgL (norm_nonneg _)
    linarith
  have hv_s_bd : ∀ k i, ‖v k i - s k‖ ≤ (2 * B / δ) * (α k * (m : ℝ) * L + ∑ j, ‖φ k j‖) := by
    intro k i
    rw [hv_eq k i]
    have h4 := prove_claim_4 n m hm X (x k) xbar δ hcl hcv (hx_mem k) hδ hball
    have hsum_xbar : ∑ j, ‖x k j - xbar‖ ≤ (m : ℝ) * (2 * B) := by
      calc ∑ j, ‖x k j - xbar‖
          ≤ ∑ _j : Fin m, (2 * B) := Finset.sum_le_sum (fun j _ => by
              have := norm_sub_le (x k j) xbar
              linarith [hx_norm k j, hxbar_norm])
        _ = (m : ℝ) * (2 * B) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have heps_le : eps n m X (xhat k) ≤ α k * (m : ℝ) * L + ∑ j, ‖φ k j‖ := by
      have hper : ∀ j, Metric.infDist (xhat k) (X j) ≤ α k * L + ‖φ k j‖ := by
        intro j
        have h1 : Metric.infDist (xhat k) (X j) ≤ ‖x (k + 1) j - v k j‖ := by
          have := Metric.infDist_le_dist_of_mem (hx_mem (k + 1) j) (x := xhat k)
          rw [dist_eq_norm, norm_sub_rev] at this
          rw [hv_eq k j]
          exact this
        have hdecomp : x (k + 1) j - v k j = φ k j - α k • d k j := by dsimp only [φ]; abel
        have h2 : ‖x (k + 1) j - v k j‖ ≤ ‖φ k j‖ + α k * L := by
          rw [hdecomp]
          calc ‖φ k j - α k • d k j‖ ≤ ‖φ k j‖ + ‖α k • d k j‖ := norm_sub_le _ _
            _ = ‖φ k j‖ + α k * ‖d k j‖ := by rw [norm_smul, Real.norm_of_nonneg (hα k).le]
            _ ≤ ‖φ k j‖ + α k * L := by
                have := mul_le_mul_of_nonneg_left (hd_le k j) (hα k).le
                linarith
        linarith
      calc eps n m X (xhat k)
          ≤ ∑ j, (α k * L + ‖φ k j‖) := Finset.sum_le_sum (fun j _ => hper j)
        _ = (∑ _j : Fin m, (α k * L)) + ∑ j, ‖φ k j‖ := Finset.sum_add_distrib
        _ = α k * (m : ℝ) * L + ∑ j, ‖φ k j‖ := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hcoef : (1 / (δ * (m : ℝ))) * (∑ j, ‖x k j - xbar‖) ≤ 2 * B / δ := by
      have h1 := mul_le_mul_of_nonneg_left hsum_xbar (by positivity : 0 ≤ 1 / (δ * (m : ℝ)))
      have h2 : (1 / (δ * (m : ℝ))) * ((m : ℝ) * (2 * B)) = 2 * B / δ := by field_simp [hδ.ne', hmR.ne']
      linarith
    have hεnn : 0 ≤ eps n m X (xhat k) := Finset.sum_nonneg (fun j _ => Metric.infDist_nonneg)
    calc ‖xhat k - s k‖
        ≤ (1 / (δ * (m : ℝ))) * (∑ j, ‖x k j - xbar‖) * eps n m X (xhat k) := h4
      _ ≤ (2 * B / δ) * eps n m X (xhat k) := mul_le_mul_of_nonneg_right hcoef hεnn
      _ ≤ (2 * B / δ) * (α k * (m : ℝ) * L + ∑ j, ‖φ k j‖) :=
          mul_le_mul_of_nonneg_left heps_le (by positivity)
  let C : ℝ := (m : ℝ) * L ^ 2 + 4 * (m : ℝ) ^ 2 * B * L ^ 2 / δ
    + 8 * (m : ℝ) ^ 3 * B ^ 2 * L ^ 2 / δ ^ 2
  have hCnn : 0 ≤ C := by dsimp only [C]; positivity
  have hmain_step : ∀ z ∈ Xint, ∀ k,
      ∑ i, ‖x (k + 1) i - z‖ ^ 2 + (1 / 2) * ∑ i, ‖φ k i‖ ^ 2 + 2 * α k * (F (s k) - F z)
        ≤ ∑ i, ‖x k i - z‖ ^ 2 + C * (α k) ^ 2 := by
    intro z hz k
    have h21 := prove_claim_21 n m X hne hcl hcv f a α x v d φ hf hweights ha hr hc hα hx0
      hv hd hx (fun _ _ => rfl) z hz k
    have hdsum : ∑ i, ‖d k i‖ ^ 2 ≤ (m : ℝ) * L ^ 2 := by
      calc ∑ i, ‖d k i‖ ^ 2 ≤ ∑ _i : Fin m, L ^ 2 :=
            Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hd_le k i) 2)
        _ = (m : ℝ) * L ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsplit_f : ∑ i, (f i (v k i) - f i z)
        = (F (s k) - F z) - ∑ i, (f i (s k) - f i (v k i)) := by
      dsimp only [F]
      simp only [Finset.sum_sub_distrib]
      ring
    have hlip_sum : ∑ i, (f i (s k) - f i (v k i))
        ≤ (m : ℝ) * L * ((2 * B / δ) * (α k * (m : ℝ) * L + ∑ j, ‖φ k j‖)) := by
      calc ∑ i, (f i (s k) - f i (v k i))
          ≤ ∑ i, L * ‖v k i - s k‖ := Finset.sum_le_sum (fun i _ => hlip_s k i)
        _ ≤ ∑ _i : Fin m, L * ((2 * B / δ) * (α k * (m : ℝ) * L + ∑ j, ‖φ k j‖)) :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hv_s_bd k i) hL.le)
        _ = (m : ℝ) * (L * ((2 * B / δ) * (α k * (m : ℝ) * L + ∑ j, ‖φ k j‖))) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (m : ℝ) * L * ((2 * B / δ) * (α k * (m : ℝ) * L + ∑ j, ‖φ k j‖)) := by ring
    have hyoung : (4 * α k * (m : ℝ) * B * L / δ) * ∑ j, ‖φ k j‖
        ≤ (8 * (m : ℝ) ^ 3 * B ^ 2 * L ^ 2 / δ ^ 2) * (α k) ^ 2 + (1 / 2) * ∑ j, ‖φ k j‖ ^ 2 := by
      have hper : ∀ j, (4 * α k * (m : ℝ) * B * L / δ) * ‖φ k j‖
          ≤ (8 * (m : ℝ) ^ 2 * B ^ 2 * L ^ 2 / δ ^ 2) * (α k) ^ 2 + (1 / 2) * ‖φ k j‖ ^ 2 := by
        intro j
        have hsq : 0 ≤ (4 * α k * (m : ℝ) * B * L / δ - ‖φ k j‖) ^ 2 := sq_nonneg _
        have hident : (4 * α k * (m : ℝ) * B * L / δ - ‖φ k j‖) ^ 2 / 2
            = (8 * (m : ℝ) ^ 2 * B ^ 2 * L ^ 2 / δ ^ 2) * (α k) ^ 2
              + (1 / 2) * ‖φ k j‖ ^ 2 - (4 * α k * (m : ℝ) * B * L / δ) * ‖φ k j‖ := by ring
        linarith [hsq]
      calc (4 * α k * (m : ℝ) * B * L / δ) * ∑ j, ‖φ k j‖
          = ∑ j, (4 * α k * (m : ℝ) * B * L / δ) * ‖φ k j‖ := by rw [Finset.mul_sum]
        _ ≤ ∑ j, ((8 * (m : ℝ) ^ 2 * B ^ 2 * L ^ 2 / δ ^ 2) * (α k) ^ 2 + (1 / 2) * ‖φ k j‖ ^ 2) :=
            Finset.sum_le_sum (fun j _ => hper j)
        _ = (∑ _j : Fin m, (8 * (m : ℝ) ^ 2 * B ^ 2 * L ^ 2 / δ ^ 2) * (α k) ^ 2)
              + (1 / 2) * ∑ j, ‖φ k j‖ ^ 2 := by
            rw [Finset.sum_add_distrib]
            congr 1
            rw [← Finset.mul_sum]
        _ = (8 * (m : ℝ) ^ 3 * B ^ 2 * L ^ 2 / δ ^ 2) * (α k) ^ 2 + (1 / 2) * ∑ j, ‖φ k j‖ ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h1 := mul_le_mul_of_nonneg_left hdsum (sq_nonneg (α k))
    have h2 := mul_le_mul_of_nonneg_left hlip_sum (by linarith [hα k] : 0 ≤ 2 * α k)
    have h2_eq : 2 * α k * ((m : ℝ) * L * ((2 * B / δ) * (α k * (m : ℝ) * L + ∑ j, ‖φ k j‖)))
        = (4 * (m : ℝ) ^ 2 * B * L ^ 2 / δ) * (α k) ^ 2
          + (4 * α k * (m : ℝ) * B * L / δ) * ∑ j, ‖φ k j‖ := by ring
    have hC_eq : C * (α k) ^ 2
        = (α k) ^ 2 * ((m : ℝ) * L ^ 2)
          + (4 * (m : ℝ) ^ 2 * B * L ^ 2 / δ) * (α k) ^ 2
          + (8 * (m : ℝ) ^ 3 * B ^ 2 * L ^ 2 / δ ^ 2) * (α k) ^ 2 := by dsimp only [C]; ring
    rw [hsplit_f] at h21
    linarith
  have htel : ∀ N, (1 / 2) * (∑ k ∈ Finset.range N, ∑ i, ‖φ k i‖ ^ 2)
        + 2 * (∑ k ∈ Finset.range N, α k * (F (s k) - F z0))
      ≤ (∑ i, ‖x 0 i - z0‖ ^ 2) + C * (∑ k ∈ Finset.range N, (α k) ^ 2) := by
    have haux : ∀ N, ∑ i, ‖x N i - z0‖ ^ 2
          + (1 / 2) * (∑ k ∈ Finset.range N, ∑ i, ‖φ k i‖ ^ 2)
          + 2 * (∑ k ∈ Finset.range N, α k * (F (s k) - F z0))
        ≤ (∑ i, ‖x 0 i - z0‖ ^ 2) + C * (∑ k ∈ Finset.range N, (α k) ^ 2) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        have hs := hmain_step z0 hz0_mem N
        linarith
    intro N
    have hnn : 0 ≤ ∑ i, ‖x N i - z0‖ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    linarith [haux N]
  have hφ_sum : Summable (fun k => ∑ i, ‖φ k i‖ ^ 2) := by
    refine summable_of_sum_range_le (c := 2 * ((∑ i, ‖x 0 i - z0‖ ^ 2) + C * ∑' k, (α k) ^ 2))
      (fun k => Finset.sum_nonneg (fun i _ => sq_nonneg _)) (fun N => ?_)
    have h1 := htel N
    have h2 : 0 ≤ ∑ k ∈ Finset.range N, α k * (F (s k) - F z0) :=
      Finset.sum_nonneg (fun k _ => mul_nonneg (hα k).le (by linarith [hz0_opt.2 (s k) (hs_mem k)]))
    have h3 := hα2.sum_le_tsum (Finset.range N) (fun k _ => sq_nonneg (α k))
    have h4 := mul_le_mul_of_nonneg_left h3 hCnn
    linarith
  have hf_sum : Summable (fun k => α k * (F (s k) - F z0)) := by
    refine summable_of_sum_range_le (c := ((∑ i, ‖x 0 i - z0‖ ^ 2) + C * ∑' k, (α k) ^ 2) / 2)
      (fun k => mul_nonneg (hα k).le (by linarith [hz0_opt.2 (s k) (hs_mem k)])) (fun N => ?_)
    have h1 := htel N
    have h2 : 0 ≤ ∑ k ∈ Finset.range N, ∑ i, ‖φ k i‖ ^ 2 :=
      Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun i _ => sq_nonneg _))
    have h3 := hα2.sum_le_tsum (Finset.range N) (fun k _ => sq_nonneg (α k))
    have h4 := mul_le_mul_of_nonneg_left h3 hCnn
    linarith
  have hα0 : Filter.Tendsto α Filter.atTop (nhds 0) := tendsto_zero_of_sq_summable hα hα2
  have hφ0 : ∀ i, Filter.Tendsto (fun k => ‖φ k i‖) Filter.atTop (nhds 0) := by
    have hsum0 : Filter.Tendsto (fun k => ∑ i, ‖φ k i‖ ^ 2) Filter.atTop (nhds 0) :=
      hφ_sum.tendsto_atTop_zero
    intro i
    have hsq0 : Filter.Tendsto (fun k => ‖φ k i‖ ^ 2) Filter.atTop (nhds 0) :=
      squeeze_zero (fun k => sq_nonneg _)
        (fun k => Finset.single_le_sum (f := fun l => ‖φ k l‖ ^ 2)
          (fun l _ => sq_nonneg _) (Finset.mem_univ i)) hsum0
    have h1 : Filter.Tendsto (fun k => Real.sqrt (‖φ k i‖ ^ 2)) Filter.atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at h1
    simpa [Real.sqrt_sq (norm_nonneg _)] using h1
  have hx_s0 : ∀ i, Filter.Tendsto (fun k => ‖x (k + 1) i - s k‖) Filter.atTop (nhds 0) := by
    intro i
    have hsum_φ0 : Filter.Tendsto (fun k => ∑ j, ‖φ k j‖) Filter.atTop (nhds 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun j _ => hφ0 j)
    have hvs0 : Filter.Tendsto (fun k => ‖v k i - s k‖) Filter.atTop (nhds 0) := by
      have htop : Filter.Tendsto (fun k => (2 * B / δ) * (α k * (m : ℝ) * L + ∑ j, ‖φ k j‖))
          Filter.atTop (nhds 0) := by
        have ht1 : Filter.Tendsto (fun k => α k * (m : ℝ) * L) Filter.atTop (nhds 0) := by
          simpa using (hα0.mul_const (m : ℝ)).mul_const L
        simpa using (ht1.add hsum_φ0).const_mul (2 * B / δ)
      exact squeeze_zero (fun k => norm_nonneg _) (fun k => hv_s_bd k i) htop
    have hxv0 : Filter.Tendsto (fun k => ‖x (k + 1) i - v k i‖) Filter.atTop (nhds 0) := by
      have htop : Filter.Tendsto (fun k => ‖φ k i‖ + α k * L) Filter.atTop (nhds 0) := by
        simpa using (hφ0 i).add (hα0.mul_const L)
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) htop
      have hdecomp : x (k + 1) i - v k i = φ k i - α k • d k i := by dsimp only [φ]; abel
      rw [hdecomp]
      calc ‖φ k i - α k • d k i‖ ≤ ‖φ k i‖ + ‖α k • d k i‖ := norm_sub_le _ _
        _ = ‖φ k i‖ + α k * ‖d k i‖ := by rw [norm_smul, Real.norm_of_nonneg (hα k).le]
        _ ≤ ‖φ k i‖ + α k * L := by
            have := mul_le_mul_of_nonneg_left (hd_le k i) (hα k).le
            linarith
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) (by simpa using hxv0.add hvs0)
    simpa [sub_add_sub_cancel] using norm_add_le (x (k + 1) i - v k i) (v k i - s k)
  obtain ⟨ψ, hψ_mono, hψ_f⟩ := exists_subseq_tendsto_zero_of_weighted_summable hα hα_nsum
    (fun k => by linarith [hz0_opt.2 (s k) (hs_mem k)]) hf_sum
  obtain ⟨xs, hxs_mem, ρ, hρ_mono, hρ_tend⟩ :=
    hXint_comp.tendsto_subseq (fun r => hs_mem (ψ r))
  have hF_eq : F xs = F z0 := by
    have h1 : Filter.Tendsto (fun t => F (s (ψ (ρ t)))) Filter.atTop (nhds (F xs)) :=
      (hF_cont.tendsto xs).comp hρ_tend
    have h2 : Filter.Tendsto (fun t => F (s (ψ (ρ t))) - F z0) Filter.atTop (nhds 0) :=
      hψ_f.comp hρ_mono.tendsto_atTop
    have h3 : Filter.Tendsto (fun t => F (s (ψ (ρ t)))) Filter.atTop (nhds (F z0)) := by
      simpa [sub_add_cancel] using h2.add (tendsto_const_nhds (x := F z0))
    exact tendsto_nhds_unique h1 h3
  have hxs_opt : IsOpt Xint f xs := ⟨hxs_mem, fun u hu => by
    show F xs ≤ F u; rw [hF_eq]; exact hz0_opt.2 u hu⟩
  obtain ⟨c, hc_tend⟩ := quasi_fejer_tendsto
    (a := fun k => ∑ i, ‖x k i - xs‖ ^ 2) (β := fun k => C * (α k) ^ 2)
    (fun k => Finset.sum_nonneg (fun i _ => sq_nonneg _))
    (fun k => mul_nonneg hCnn (sq_nonneg _)) (hα2.mul_left C)
    (fun k => by
      have hφnn : 0 ≤ (1 / 2 : ℝ) * ∑ i, ‖φ k i‖ ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
      have hfnn : 0 ≤ 2 * α k * (F (s k) - F xs) :=
        mul_nonneg (by linarith [hα k]) (by linarith [hxs_opt.2 (s k) (hs_mem k)])
      linarith [hmain_step xs hxs_mem k])
  let τ : ℕ → ℕ := fun t => ψ (ρ t) + 1
  have hτ_mono : StrictMono τ := fun a b hab => Nat.add_lt_add_right ((hψ_mono.comp hρ_mono) hab) 1
  have hsub_x : ∀ i, Filter.Tendsto (fun t => ‖x (τ t) i - xs‖ ^ 2) Filter.atTop (nhds 0) := by
    intro i
    have hxs_diff : Filter.Tendsto (fun t => ‖x (ψ (ρ t) + 1) i - s (ψ (ρ t))‖)
        Filter.atTop (nhds 0) :=
      (hx_s0 i).comp (hψ_mono.comp hρ_mono).tendsto_atTop
    have hs_xs : Filter.Tendsto (fun t => ‖s (ψ (ρ t)) - xs‖) Filter.atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hρ_tend
    have hnorm0 : Filter.Tendsto (fun t => ‖x (τ t) i - xs‖) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) (by simpa using hxs_diff.add hs_xs)
      simpa [τ, sub_add_sub_cancel] using
        norm_add_le (x (ψ (ρ t) + 1) i - s (ψ (ρ t))) (s (ψ (ρ t)) - xs)
    simpa using hnorm0.pow 2
  have hsub_sum : Filter.Tendsto (fun t => ∑ i, ‖x (τ t) i - xs‖ ^ 2) Filter.atTop (nhds 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hsub_x i)
  have hc0 : c = 0 := tendsto_nhds_unique (hc_tend.comp hτ_mono.tendsto_atTop) hsub_sum
  rw [hc0] at hc_tend
  exact ⟨xs, hxs_opt, fun i => tendsto_iff_norm_sub_tendsto_zero.2
    (tendsto_zero_of_sum_sq_tendsto_zero hc_tend i)⟩

end Audit.A3619
