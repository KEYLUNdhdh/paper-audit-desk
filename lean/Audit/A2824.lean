import Mathlib

set_option autoImplicit false

namespace Audit.A2824

open Set Filter Topology

/-!
Core definitions for U. Lang, Injective hulls of certain discrete metric spaces and groups.
-/

/-- A metric space X is injective if every 1-Lipschitz map from a subset A of any metric space B
into X extends to a 1-Lipschitz map from B into X. -/
def IsInjectiveMetric (X : Type) [MetricSpace X] : Prop :=
  ∀ (B : Type) [MetricSpace B] (A : Set B) (f : A → X),
    LipschitzWith 1 f → ∃ g : B → X, LipschitzWith 1 g ∧ ∀ a : A, g a = f a

/-- A metric space X is an absolute 1-Lipschitz retract if for every isometric embedding i : X → Y
there exists a 1-Lipschitz retraction of Y onto i(X). -/
def IsAbsOneLipRetract (X : Type) [MetricSpace X] : Prop :=
  ∀ (Y : Type) [MetricSpace Y] (i : X → Y),
    Isometry i → ∃ r : Y → Set.range i, LipschitzWith 1 r ∧ ∀ x : X, (r (i x) : Y) = i x

/-- A metric space X is hyperconvex if every family of closed balls with r_i + r_j >= d(x_i, x_j)
has non-empty intersection (with empty intersection equal to X). -/
def IsHyperconvex (X : Type) [MetricSpace X] : Prop :=
  ∀ (I : Type) (x : I → X) (r : I → ℝ),
    (∀ i j : I, dist (x i) (x j) ≤ r i + r j) →
    ∃ y : X, ∀ i : I, y ∈ Metric.closedBall (x i) (r i)

/-- Delta(X): functions f : X → ℝ satisfying f(x) + f(y) >= d(x, y) for all x, y. -/
def DeltaSet (X : Type) [MetricSpace X] : Set (X → ℝ) :=
  {f | ∀ x y : X, dist x y ≤ f x + f y}

/-- Delta_1(X): Delta(X) intersected with 1-Lipschitz functions X → ℝ. -/
def Delta1Set (X : Type) [MetricSpace X] : Set (X → ℝ) :=
  {f | f ∈ DeltaSet X ∧ LipschitzWith 1 f}

/-- E(X): extremal functions, minimal elements of (Delta(X), <=). -/
def ExtremalSet (X : Type) [MetricSpace X] : Set (X → ℝ) :=
  {f | f ∈ DeltaSet X ∧ ∀ g ∈ DeltaSet X, (∀ x, g x ≤ f x) → g = f}

/-- The star operator f*(x) = sup_{z in X} (d(x, z) - f(z)) for f in Delta(X). -/
noncomputable def starOp {X : Type} [MetricSpace X] (f : X → ℝ) : X → ℝ :=
  fun x => ⨆ z : X, (dist x z - f z)

/-- The averaging operator q(f) = (f + f*) / 2. -/
noncomputable def dressQ {X : Type} [MetricSpace X] (f : X → ℝ) : X → ℝ :=
  fun x => (f x + starOp f x) / 2

/-- Dress's canonical retraction p(f)(x) = inf_{n >= 1} q^n(f)(x). -/
noncomputable def dressPFun {X : Type} [MetricSpace X] (f : X → ℝ) : X → ℝ :=
  fun x => ⨅ n : ℕ, (dressQ^[n + 1] f) x

lemma real_edist_eq (a b : ℝ) : edist a b = ENNReal.ofReal |a - b| := by
  rw [edist_dist, Real.dist_eq]

noncomputable def isomEquivOfBijective {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (hf : Isometry f) (hbij : Function.Bijective f) : X ≃ᵢ Y :=
  { Equiv.ofBijective f hbij with isometry_toFun := hf }

lemma isomEquivOfBijective_apply {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (hf : Isometry f) (hbij : Function.Bijective f) (x : X) :
    isomEquivOfBijective f hf hbij x = f x := rfl

lemma real_iSup_neg {ι : Type} [Nonempty ι] (f : ι → ℝ) (hbdd : BddBelow (Set.range f)) :
    (⨆ i : ι, -f i) = -(⨅ i : ι, f i) := by
  have hbdd' : BddAbove (Set.range (fun i : ι => -f i)) := by
    obtain ⟨c, hc⟩ := hbdd
    refine ⟨-c, ?_⟩
    rintro _ ⟨i, rfl⟩
    have : c ≤ f i := hc ⟨i, rfl⟩
    linarith
  apply le_antisymm
  · apply ciSup_le
    intro i
    have : (⨅ j : ι, f j) ≤ f i := ciInf_le hbdd i
    linarith
  · have : -(⨆ i : ι, -f i) ≤ ⨅ i : ι, f i := by
      apply le_ciInf
      intro i
      have : -f i ≤ ⨆ j : ι, -f j := le_ciSup hbdd' i
      linarith
    linarith

lemma real_iInf_neg {ι : Type} [Nonempty ι] (f : ι → ℝ) (hbdd : BddAbove (Set.range f)) :
    (⨅ i : ι, -f i) = -(⨆ i : ι, f i) := by
  have hbdd' : BddBelow (Set.range (fun i : ι => -f i)) := by
    obtain ⟨c, hc⟩ := hbdd
    refine ⟨-c, ?_⟩
    rintro _ ⟨i, rfl⟩
    have : f i ≤ c := hc ⟨i, rfl⟩
    linarith
  have h := real_iSup_neg (fun i => -f i) hbdd'
  simp only [neg_neg] at h
  linarith

lemma neg_min_eq (a b : ℝ) : -min a b = max (-a) (-b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith)]

lemma neg_max_eq (a b : ℝ) : -max a b = min (-a) (-b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
  · rw [max_eq_left h, min_eq_left (by linarith)]

/-- Pointwise nonnegativity of functions in Delta(X). -/
lemma delta_nonneg {X : Type} [MetricSpace X] {f : X → ℝ} (hf : f ∈ DeltaSet X) (x : X) :
    0 ≤ f x := by
  have h := hf x x
  rw [dist_self] at h
  linarith

lemma starOp_bddAbove {X : Type} [MetricSpace X] {f : X → ℝ} (hf : f ∈ DeltaSet X) (x : X) :
    BddAbove (Set.range (fun z : X => dist x z - f z)) := by
  refine ⟨f x, ?_⟩
  rintro _ ⟨z, rfl⟩
  linarith [hf x z]

lemma starOp_le {X : Type} [MetricSpace X] [Nonempty X] {f : X → ℝ} (hf : f ∈ DeltaSet X) (x : X) :
    starOp f x ≤ f x := by
  apply ciSup_le
  intro z
  linarith [hf x z]

lemma starOp_add_ge {X : Type} [MetricSpace X] {f : X → ℝ} (hf : f ∈ DeltaSet X) (x y : X) :
    dist x y ≤ starOp f x + f y := by
  have h : dist x y - f y ≤ starOp f x := le_ciSup (starOp_bddAbove hf x) y
  linarith

lemma extremal_eq_star {X : Type} [MetricSpace X] [Nonempty X] {f : X → ℝ}
    (hf : f ∈ ExtremalSet X) : ∀ x, f x = starOp f x := by
  classical
  intro x
  have hle : starOp f x ≤ f x := starOp_le hf.1 x
  have hnonneg : 0 ≤ f x := delta_nonneg hf.1 x
  let v : ℝ := max 0 (starOp f x)
  let g : X → ℝ := Function.update f x v
  have hg_delta : g ∈ DeltaSet X := by
    intro a b
    by_cases ha : a = x <;> by_cases hb : b = x
    · rw [ha, hb]
      simp only [g, Function.update_self, dist_self, v]
      have : 0 ≤ max 0 (starOp f x) := le_max_left _ _
      linarith
    · rw [ha]
      simp only [g, Function.update_self, Function.update_of_ne hb, v]
      have h1 : dist x b ≤ starOp f x + f b := starOp_add_ge hf.1 x b
      have h2 : starOp f x ≤ max 0 (starOp f x) := le_max_right _ _
      linarith
    · rw [hb]
      simp only [g, Function.update_self, Function.update_of_ne ha, v]
      have h1 : dist x a ≤ starOp f x + f a := starOp_add_ge hf.1 x a
      rw [dist_comm] at h1
      have h2 : starOp f x ≤ max 0 (starOp f x) := le_max_right _ _
      linarith
    · simp only [g, Function.update_of_ne ha, Function.update_of_ne hb]
      exact hf.1 a b
  have hg_le : ∀ z, g z ≤ f z := by
    intro z
    by_cases hz : z = x
    · subst hz
      simp only [g, Function.update_self, v]
      exact max_le hnonneg hle
    · simp only [g, Function.update_of_ne hz, le_rfl]
  have hge := congrFun (hf.2 g hg_delta hg_le) x
  simp only [g, Function.update_self, v] at hge
  by_cases h0 : f x = 0
  · have hge0 : dist x x - f x ≤ starOp f x := le_ciSup (starOp_bddAbove hf.1 x) x
    rw [dist_self, h0, sub_zero] at hge0
    linarith
  · have hpos : 0 < f x := lt_of_le_of_ne hnonneg (Ne.symm h0)
    rcases max_choice 0 (starOp f x) with h1 | h2
    · rw [h1] at hge; linarith
    · rw [h2] at hge; exact hge.symm

lemma extremal_of_eq_star {X : Type} [MetricSpace X] [Nonempty X] {f : X → ℝ}
    (hf : f ∈ DeltaSet X) (hstar : ∀ x, f x = starOp f x) : f ∈ ExtremalSet X := by
  refine ⟨hf, ?_⟩
  intro g hg hle
  funext x
  apply le_antisymm (hle x)
  rw [hstar x]
  apply ciSup_le
  intro z
  have h1 := hg x z
  have h2 := hle z
  linarith

lemma extremal_lipschitz {X : Type} [MetricSpace X] [Nonempty X] {f : X → ℝ}
    (hf : f ∈ ExtremalSet X) : LipschitzWith 1 f := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  have haux : ∀ a b : X, f a - f b ≤ dist a b := by
    intro a b
    have h1 : f a = starOp f a := extremal_eq_star hf a
    have h2 : f b = starOp f b := extremal_eq_star hf b
    rw [h1]
    have hle : starOp f a ≤ dist a b + f b := by
      apply ciSup_le
      intro z
      have htri := dist_triangle a b z
      have hzb : dist b z - f z ≤ starOp f b := le_ciSup (starOp_bddAbove hf.1 b) z
      rw [← h2] at hzb
      linarith
    linarith
  constructor
  · have := haux y x
    rw [dist_comm] at this
    linarith
  · exact haux x y

lemma extremal_subset_delta1 {X : Type} [MetricSpace X] [Nonempty X] {f : X → ℝ}
    (hf : f ∈ ExtremalSet X) : f ∈ Delta1Set X :=
  ⟨hf.1, extremal_lipschitz hf⟩

lemma delta1_abs_sub_dist_le {X : Type} [MetricSpace X] {f : X → ℝ} (hf : f ∈ Delta1Set X)
    (x y : X) : |f x - dist x y| ≤ f y := by
  rw [abs_le]
  constructor
  · linarith [hf.1 x y]
  · have h2 := hf.2.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h2
    linarith [(abs_le.mp h2).2]

lemma delta1_diff_bddAbove {X : Type} [MetricSpace X] [Nonempty X] {f g : X → ℝ}
    (hf : f ∈ Delta1Set X) (hg : g ∈ Delta1Set X) :
    BddAbove (Set.range (fun x : X => |f x - g x|)) := by
  obtain ⟨x0⟩ := ‹Nonempty X›
  refine ⟨f x0 + g x0, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h1 := delta1_abs_sub_dist_le hf x x0
  have h2 := delta1_abs_sub_dist_le hg x x0
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- The metric space Delta_1(X) with the supremum metric. -/
def Delta1Space (X : Type) [MetricSpace X] := {f : X → ℝ // f ∈ Delta1Set X}

/-- The metric space E(X) of extremal functions with the supremum metric. -/
def ExtremalSpace (X : Type) [MetricSpace X] := {f : X → ℝ // f ∈ ExtremalSet X}

noncomputable instance instMetricSpaceDelta1Space {X : Type} [MetricSpace X] [Nonempty X] :
    MetricSpace (Delta1Space X) where
  dist f g := ⨆ x : X, |f.1 x - g.1 x|
  dist_self f := by simp [ciSup_const]
  dist_comm f g := by
    congr 1
    funext x
    exact abs_sub_comm (f.1 x) (g.1 x)
  dist_triangle f g h := by
    apply ciSup_le
    intro x
    have h1 : |f.1 x - g.1 x| ≤ ⨆ z : X, |f.1 z - g.1 z| :=
      le_ciSup (delta1_diff_bddAbove f.2 g.2) x
    have h2 : |g.1 x - h.1 x| ≤ ⨆ z : X, |g.1 z - h.1 z| :=
      le_ciSup (delta1_diff_bddAbove g.2 h.2) x
    calc |f.1 x - h.1 x| = |(f.1 x - g.1 x) + (g.1 x - h.1 x)| := by ring_nf
      _ ≤ |f.1 x - g.1 x| + |g.1 x - h.1 x| := abs_add_le _ _
      _ ≤ _ := add_le_add h1 h2
  eq_of_dist_eq_zero {f g} hfg := by
    apply Subtype.ext
    funext x
    have h1 : |f.1 x - g.1 x| ≤ 0 := by
      rw [← hfg]
      exact le_ciSup (delta1_diff_bddAbove f.2 g.2) x
    have h2 : |f.1 x - g.1 x| = 0 := le_antisymm h1 (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp h2)

noncomputable instance instMetricSpaceExtremalSpace {X : Type} [MetricSpace X] [Nonempty X] :
    MetricSpace (ExtremalSpace X) where
  dist f g := ⨆ x : X, |f.1 x - g.1 x|
  dist_self f := by simp [ciSup_const]
  dist_comm f g := by
    congr 1
    funext x
    exact abs_sub_comm (f.1 x) (g.1 x)
  dist_triangle f g h := by
    apply ciSup_le
    intro x
    have h1 : |f.1 x - g.1 x| ≤ ⨆ z : X, |f.1 z - g.1 z| :=
      le_ciSup (delta1_diff_bddAbove (extremal_subset_delta1 f.2) (extremal_subset_delta1 g.2)) x
    have h2 : |g.1 x - h.1 x| ≤ ⨆ z : X, |g.1 z - h.1 z| :=
      le_ciSup (delta1_diff_bddAbove (extremal_subset_delta1 g.2) (extremal_subset_delta1 h.2)) x
    calc |f.1 x - h.1 x| = |(f.1 x - g.1 x) + (g.1 x - h.1 x)| := by ring_nf
      _ ≤ |f.1 x - g.1 x| + |g.1 x - h.1 x| := abs_add_le _ _
      _ ≤ _ := add_le_add h1 h2
  eq_of_dist_eq_zero {f g} hfg := by
    apply Subtype.ext
    funext x
    have h1 : |f.1 x - g.1 x| ≤ 0 := by
      rw [← hfg]
      exact le_ciSup (delta1_diff_bddAbove (extremal_subset_delta1 f.2) (extremal_subset_delta1 g.2)) x
    have h2 : |f.1 x - g.1 x| = 0 := le_antisymm h1 (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp h2)

lemma dist_delta1_def {X : Type} [MetricSpace X] [Nonempty X] (f g : Delta1Space X) :
    dist f g = ⨆ x : X, |f.1 x - g.1 x| := rfl

lemma dist_extremal_def {X : Type} [MetricSpace X] [Nonempty X] (f g : ExtremalSpace X) :
    dist f g = ⨆ x : X, |f.1 x - g.1 x| := rfl

lemma abs_sub_le_dist_delta1 {X : Type} [MetricSpace X] [Nonempty X]
    (f g : Delta1Space X) (x : X) : |f.1 x - g.1 x| ≤ dist f g :=
  le_ciSup (delta1_diff_bddAbove f.2 g.2) x

lemma abs_sub_le_dist_extremal {X : Type} [MetricSpace X] [Nonempty X]
    (f g : ExtremalSpace X) (x : X) : |f.1 x - g.1 x| ≤ dist f g :=
  le_ciSup (delta1_diff_bddAbove (extremal_subset_delta1 f.2) (extremal_subset_delta1 g.2)) x

/-- Distance function d_y : x ↦ d(x, y) is extremal. -/
lemma dist_fun_mem_extremal {X : Type} [MetricSpace X] (y : X) :
    (fun x : X => dist x y) ∈ ExtremalSet X := by
  refine ⟨fun a b => ?_, ?_⟩
  · calc dist a b ≤ dist a y + dist y b := dist_triangle a y b
      _ = dist a y + dist b y := by rw [dist_comm y b]
  · intro g hg hle
    funext x
    apply le_antisymm (hle x)
    have hgy : g y ≤ 0 := by simpa [dist_self] using hle y
    have hgy0 : 0 ≤ g y := delta_nonneg hg y
    have h1 := hg x y
    linarith

/-- The canonical isometric embedding e : X → E(X), y ↦ d_y. -/
def embedX (X : Type) [MetricSpace X] : X → ExtremalSpace X :=
  fun y => ⟨fun x => dist x y, dist_fun_mem_extremal y⟩

/-- Equation (3.2): ||f - d_y||_infty = f(y) for all f in Delta_1(X) and y in X. -/
lemma dist_extremal_embedX {X : Type} [MetricSpace X] [Nonempty X]
    (f : ExtremalSpace X) (y : X) : dist f (embedX X y) = f.1 y := by
  rw [dist_extremal_def]
  apply le_antisymm
  · apply ciSup_le
    intro x
    exact delta1_abs_sub_dist_le (extremal_subset_delta1 f.2) x y
  · have h := le_ciSup (delta1_diff_bddAbove (extremal_subset_delta1 f.2)
      (extremal_subset_delta1 (embedX X y).2)) y
    simpa [embedX, dist_self, abs_of_nonneg (delta_nonneg f.2.1 y)] using h

lemma embedX_isometry {X : Type} [MetricSpace X] [Nonempty X] : Isometry (embedX X) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_extremal_embedX]
  exact dist_comm y x

/-- Essential isometric embedding and injective hull definitions (Section 3). -/
def IsEssentialEmbedding {X Y : Type} [MetricSpace X] [MetricSpace Y] (i : X → Y) : Prop :=
  Isometry i ∧
  ∀ (Z : Type) [MetricSpace Z] (h : Y → Z),
    LipschitzWith 1 h → Isometry (h ∘ i) → Isometry h

def IsInjectiveHull {X Y : Type} [MetricSpace X] [MetricSpace Y] (i : X → Y) : Prop :=
  IsEssentialEmbedding i ∧ IsInjectiveMetric Y

/-- Delta-hyperbolicity, geodesic, discretely geodesic, geodesic bicombing definitions. -/
def IsDeltaHyperbolic (X : Type) [MetricSpace X] (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ w x y z : X,
    dist w x + dist y z ≤ max (dist w y + dist x z) (dist x y + dist w z) + δ

def IsGeodesicSpace (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : Set.Icc (0 : ℝ) (dist x y) → X,
    Isometry γ ∧
    γ ⟨0, ⟨le_rfl, dist_nonneg⟩⟩ = x ∧
    γ ⟨dist x y, ⟨dist_nonneg, le_rfl⟩⟩ = y

def IsDiscretelyGeodesic (X : Type) [MetricSpace X] : Prop :=
  (∀ x y : X, ∃ n : ℤ, dist x y = n) ∧
  ∀ x y : X, ∃ (n : ℕ) (γ : Fin (n + 1) → X),
    dist x y = n ∧
    γ ⟨0, Nat.zero_lt_succ n⟩ = x ∧
    γ ⟨n, Nat.lt_succ_self n⟩ = y ∧
    ∀ i j : Fin (n + 1), dist (γ i) (γ j) = |(i : ℝ) - (j : ℝ)|

def IsGeodesicBicombing {X : Type} [MetricSpace X] (γ : X → X → Set.Icc (0 : ℝ) 1 → X) : Prop :=
  ∀ x y : X,
    γ x y ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = x ∧
    γ x y ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = y ∧
    ∀ s t : Set.Icc (0 : ℝ) 1, (s : ℝ) ≤ (t : ℝ) →
      dist (γ x y s) (γ x y t) = ((t : ℝ) - (s : ℝ)) * dist x y

/-!
Core properties of Dress's canonical retraction dressPFun.
-/

lemma dressQ_mem_delta {X : Type} [MetricSpace X] {f : X → ℝ} (hf : f ∈ DeltaSet X) :
    dressQ f ∈ DeltaSet X := by
  intro x y
  have h1 : dist x y ≤ starOp f x + f y := starOp_add_ge hf x y
  have h2 : dist y x ≤ starOp f y + f x := starOp_add_ge hf y x
  rw [dist_comm] at h2
  simp only [dressQ]
  linarith

lemma dressQ_le {X : Type} [MetricSpace X] [Nonempty X] {f : X → ℝ} (hf : f ∈ DeltaSet X) (x : X) :
    dressQ f x ≤ f x := by
  simp only [dressQ]
  linarith [starOp_le hf x]

lemma starOp_edist_le {X : Type} [MetricSpace X] [Nonempty X] {f g : X → ℝ}
    (hf : f ∈ DeltaSet X) (hg : g ∈ DeltaSet X) :
    (⨆ x : X, edist (starOp f x) (starOp g x)) ≤ ⨆ x : X, edist (f x) (g x) := by
  set M := ⨆ x : X, edist (f x) (g x)
  by_cases hM : M = ⊤
  · rw [hM]; exact le_top
  · have hM_lt : M < ⊤ := lt_top_iff_ne_top.mpr hM
    set R := M.toReal
    have hR : ∀ x : X, |f x - g x| ≤ R := by
      intro x
      have hx : edist (f x) (g x) ≤ M := le_iSup (fun z => edist (f z) (g z)) x
      have h1 : ENNReal.ofReal |f x - g x| ≤ M := by
        simpa [real_edist_eq] using hx
      exact (ENNReal.ofReal_le_iff_le_toReal hM).mp h1
    have hstar : ∀ x : X, |starOp f x - starOp g x| ≤ R := by
      intro x
      rw [abs_le]
      constructor
      · have hle : starOp g x ≤ starOp f x + R := by
          apply ciSup_le
          intro z
          have hz1 : dist x z - f z ≤ starOp f x := le_ciSup (starOp_bddAbove hf x) z
          have hz2 : |f z - g z| ≤ R := hR z
          have hz3 := (abs_le.mp hz2).2
          linarith
        linarith
      · have hle : starOp f x ≤ starOp g x + R := by
          apply ciSup_le
          intro z
          have hz1 : dist x z - g z ≤ starOp g x := le_ciSup (starOp_bddAbove hg x) z
          have hz2 : |f z - g z| ≤ R := hR z
          have hz3 := (abs_le.mp hz2).1
          linarith
        linarith
    apply iSup_le
    intro x
    rw [real_edist_eq, ← ENNReal.ofReal_toReal hM]
    exact ENNReal.ofReal_le_ofReal (hstar x)

lemma dressQ_edist_le {X : Type} [MetricSpace X] [Nonempty X] {f g : X → ℝ}
    (hf : f ∈ DeltaSet X) (hg : g ∈ DeltaSet X) :
    (⨆ x : X, edist (dressQ f x) (dressQ g x)) ≤ ⨆ x : X, edist (f x) (g x) := by
  set M := ⨆ x : X, edist (f x) (g x)
  by_cases hM : M = ⊤
  · rw [hM]; exact le_top
  · set R := M.toReal
    have hfg : ∀ x : X, |f x - g x| ≤ R := by
      intro x
      have hx : edist (f x) (g x) ≤ M := le_iSup (fun z => edist (f z) (g z)) x
      rw [real_edist_eq] at hx
      exact (ENNReal.ofReal_le_iff_le_toReal hM).mp hx
    have hstarM : (⨆ x : X, edist (starOp f x) (starOp g x)) ≤ M := starOp_edist_le hf hg
    have hstar : ∀ x : X, |starOp f x - starOp g x| ≤ R := by
      intro x
      have hx : edist (starOp f x) (starOp g x) ≤ M :=
        le_trans (le_iSup (fun z => edist (starOp f z) (starOp g z)) x) hstarM
      rw [real_edist_eq] at hx
      exact (ENNReal.ofReal_le_iff_le_toReal hM).mp hx
    apply iSup_le
    intro x
    rw [real_edist_eq, ← ENNReal.ofReal_toReal hM]
    apply ENNReal.ofReal_le_ofReal
    simp only [dressQ]
    have h1 := hfg x
    have h2 := hstar x
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith

lemma dressQ_iter_mem_delta {X : Type} [MetricSpace X] {f : X → ℝ} (hf : f ∈ DeltaSet X) :
    ∀ n : ℕ, (dressQ^[n] f) ∈ DeltaSet X
  | 0 => hf
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact dressQ_mem_delta (dressQ_iter_mem_delta hf n)

lemma dressQ_iter_antitone {X : Type} [MetricSpace X] [Nonempty X] {f : X → ℝ}
    (hf : f ∈ DeltaSet X) (x : X) : Antitone (fun n : ℕ => (dressQ^[n] f) x) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [Function.iterate_succ_apply']
  exact dressQ_le (dressQ_iter_mem_delta hf n) x

lemma dressQ_iter_bddBelow {X : Type} [MetricSpace X] {f : X → ℝ}
    (hf : f ∈ DeltaSet X) (x : X) :
    BddBelow (Set.range (fun n : ℕ => (dressQ^[n + 1] f) x)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact delta_nonneg (dressQ_iter_mem_delta hf (n + 1)) x

lemma dressPFun_le_iter {X : Type} [MetricSpace X] {f : X → ℝ} (hf : f ∈ DeltaSet X)
    (n : ℕ) (x : X) : dressPFun f x ≤ (dressQ^[n + 1] f) x :=
  ciInf_le (dressQ_iter_bddBelow hf x) n

lemma dressPFun_le {X : Type} [MetricSpace X] [Nonempty X] {f : X → ℝ} (hf : f ∈ DeltaSet X)
    (x : X) : dressPFun f x ≤ f x := by
  calc dressPFun f x ≤ (dressQ^[1] f) x := dressPFun_le_iter hf 0 x
    _ = dressQ f x := rfl
    _ ≤ f x := dressQ_le hf x

lemma dressPFun_tendsto {X : Type} [MetricSpace X] [Nonempty X] {f : X → ℝ}
    (hf : f ∈ DeltaSet X) (x : X) :
    Tendsto (fun n : ℕ => (dressQ^[n + 1] f) x) atTop (𝓝 (dressPFun f x)) := by
  have hanti : Antitone (fun n : ℕ => (dressQ^[n + 1] f) x) := by
    intro a b hab
    exact dressQ_iter_antitone hf x (Nat.succ_le_succ hab)
  exact tendsto_atTop_ciInf hanti (dressQ_iter_bddBelow hf x)

lemma dressPFun_mem_delta {X : Type} [MetricSpace X] [Nonempty X] {f : X → ℝ}
    (hf : f ∈ DeltaSet X) : dressPFun f ∈ DeltaSet X := by
  intro x y
  have hlim : Tendsto (fun n : ℕ => (dressQ^[n + 1] f) x + (dressQ^[n + 1] f) y)
      atTop (𝓝 (dressPFun f x + dressPFun f y)) :=
    (dressPFun_tendsto hf x).add (dressPFun_tendsto hf y)
  exact ge_of_tendsto' hlim (fun n => dressQ_iter_mem_delta hf (n + 1) x y)

lemma dressPFun_mem_extremal {X : Type} [MetricSpace X] [Nonempty X] {f : X → ℝ}
    (hf : f ∈ DeltaSet X) : dressPFun f ∈ ExtremalSet X := by
  have hpD : dressPFun f ∈ DeltaSet X := dressPFun_mem_delta hf
  apply extremal_of_eq_star hpD
  intro x
  apply le_antisymm _ (starOp_le hpD x)
  have hstar_le : ∀ n : ℕ, starOp (dressQ^[n + 1] f) x ≤ starOp (dressPFun f) x := by
    intro n
    apply ciSup_le
    intro z
    have h1 : dressPFun f z ≤ (dressQ^[n + 1] f) z := dressPFun_le_iter hf n z
    have h2 : dist x z - dressPFun f z ≤ starOp (dressPFun f) x :=
      le_ciSup (starOp_bddAbove hpD x) z
    linarith
  have hdiff : ∀ n : ℕ, dressPFun f x - starOp (dressPFun f) x ≤
      2 * ((dressQ^[n + 1] f) x - (dressQ^[n + 2] f) x) := by
    intro n
    have h1 := dressPFun_le_iter hf n x
    have h2 := hstar_le n
    have h3 : (dressQ^[n + 2] f) x = ((dressQ^[n + 1] f) x + starOp (dressQ^[n + 1] f) x) / 2 := by
      rw [Function.iterate_succ_apply']
      rfl
    linarith
  have hlim : Tendsto (fun n : ℕ => 2 * ((dressQ^[n + 1] f) x - (dressQ^[n + 2] f) x))
      atTop (𝓝 (2 * (dressPFun f x - dressPFun f x))) := by
    have h1 := dressPFun_tendsto hf x
    have h2 : Tendsto (fun n : ℕ => (dressQ^[n + 2] f) x) atTop (𝓝 (dressPFun f x)) :=
      (dressPFun_tendsto hf x).comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.mul (h1.sub h2)
  rw [sub_self, mul_zero] at hlim
  have hle0 : dressPFun f x - starOp (dressPFun f) x ≤ 0 :=
    ge_of_tendsto' hlim hdiff
  linarith

lemma dressPFun_edist_le {X : Type} [MetricSpace X] [Nonempty X] {f g : X → ℝ}
    (hf : f ∈ DeltaSet X) (hg : g ∈ DeltaSet X) :
    (⨆ x : X, edist (dressPFun f x) (dressPFun g x)) ≤ ⨆ x : X, edist (f x) (g x) := by
  have hiter : ∀ n : ℕ,
      (⨆ x : X, edist ((dressQ^[n] f) x) ((dressQ^[n] g) x)) ≤ ⨆ x : X, edist (f x) (g x) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ k ih =>
      calc (⨆ x : X, edist ((dressQ^[k + 1] f) x) ((dressQ^[k + 1] g) x))
          = (⨆ x : X, edist (dressQ (dressQ^[k] f) x) (dressQ (dressQ^[k] g) x)) := by
              simp only [Function.iterate_succ_apply']
        _ ≤ ⨆ x : X, edist ((dressQ^[k] f) x) ((dressQ^[k] g) x) :=
              dressQ_edist_le (dressQ_iter_mem_delta hf k) (dressQ_iter_mem_delta hg k)
        _ ≤ ⨆ x : X, edist (f x) (g x) := ih
  set M := ⨆ x : X, edist (f x) (g x)
  by_cases hM : M = ⊤
  · rw [hM]; exact le_top
  · set R := M.toReal
    apply iSup_le
    intro x
    rw [real_edist_eq, ← ENNReal.ofReal_toReal hM]
    apply ENNReal.ofReal_le_ofReal
    have hlim : Tendsto (fun n : ℕ => |(dressQ^[n + 1] f) x - (dressQ^[n + 1] g) x|)
        atTop (𝓝 |dressPFun f x - dressPFun g x|) :=
      ((dressPFun_tendsto hf x).sub (dressPFun_tendsto hg x)).abs
    refine le_of_tendsto' hlim (fun n => ?_)
    have hn : ENNReal.ofReal |(dressQ^[n + 1] f) x - (dressQ^[n + 1] g) x| ≤ M := by
      simpa [real_edist_eq] using
        le_trans (le_iSup (fun z => edist ((dressQ^[n + 1] f) z) ((dressQ^[n + 1] g) z)) x) (hiter (n + 1))
    exact (ENNReal.ofReal_le_iff_le_toReal hM).mp hn

noncomputable def dressP {X : Type} [MetricSpace X] [Nonempty X] :
    DeltaSet X → ExtremalSpace X :=
  fun f => ⟨dressPFun f.1, dressPFun_mem_extremal f.2⟩

/-!
Claim 6 (Proposition 3.1)
-/
def claim_6 : Prop :=
  ∀ (X : Type) [MetricSpace X] [Nonempty X],
    ∃ p : DeltaSet X → ExtremalSpace X,
      (∀ f : DeltaSet X, ∀ x : X, (p f).1 x ≤ f.1 x) ∧
      (∀ f : ExtremalSpace X, p ⟨f.1, f.2.1⟩ = f) ∧
      (∀ f g : DeltaSet X,
        (⨆ x : X, edist ((p f).1 x) ((p g).1 x)) ≤ ⨆ x : X, edist (f.1 x) (g.1 x))

theorem prove_claim_6 : claim_6 := by
  intro X _ _
  refine ⟨dressP, ?_, ?_, ?_⟩
  · intro f x
    exact dressPFun_le f.2 x
  · intro f
    apply Subtype.ext
    exact f.2.2 (dressPFun f.1) (dressPFun_mem_delta f.2.1) (dressPFun_le f.2.1)
  · intro f g
    exact dressPFun_edist_le f.2 g.2

/-!
Claim 7 (Proposition 3.2)
-/
def claim_7 : Prop :=
  ∀ (X : Type) [MetricSpace X] [Nonempty X],
    IsInjectiveMetric (Delta1Space X) ∧ IsInjectiveMetric (ExtremalSpace X)

lemma delta1_isInjective {X : Type} [MetricSpace X] [Nonempty X] :
    IsInjectiveMetric (Delta1Space X) := by
  intro B _ A F hF
  by_cases hA : A.Nonempty
  · haveI : Nonempty A := hA.to_subtype
    have hbdd : ∀ b : B, ∀ x : X, BddBelow (Set.range (fun a : A => (F a).1 x + dist a.1 b)) := by
      intro b x
      refine ⟨0, ?_⟩
      rintro _ ⟨a, rfl⟩
      linarith [delta_nonneg (F a).2.1 x, dist_nonneg (x := a.1) (y := b)]
    let barF : B → X → ℝ := fun b x => ⨅ a : A, ((F a).1 x + dist a.1 b)
    have hmem : ∀ b : B, barF b ∈ Delta1Set X := by
      intro b
      refine ⟨?_, ?_⟩
      · intro x y
        have hle : ∀ a a' : A, dist x y ≤ (F a).1 x + dist a.1 b + ((F a').1 y + dist a'.1 b) := by
          intro a a'
          have h1 : (F a).1 y - (F a').1 y ≤ dist (F a) (F a') := by
            have := abs_sub_le_dist_delta1 (F a) (F a') y
            exact (abs_le.mp this).2
          have h2 : dist (F a) (F a') ≤ dist a.1 a'.1 := by
            have := hF.dist_le_mul a a'
            rw [NNReal.coe_one, one_mul, Subtype.dist_eq] at this
            exact this
          have h3 : dist a.1 a'.1 ≤ dist a.1 b + dist a'.1 b := by
            calc dist a.1 a'.1 ≤ dist a.1 b + dist b a'.1 := dist_triangle a.1 b a'.1
              _ = dist a.1 b + dist a'.1 b := by rw [dist_comm b a'.1]
          have h4 := (F a).2.1 x y
          linarith
        have hstep1 : ∀ a : A, dist x y - ((F a).1 x + dist a.1 b) ≤ barF b y := by
          intro a
          apply le_ciInf
          intro a'
          linarith [hle a a']
        have hstep2 : dist x y - barF b y ≤ barF b x := by
          apply le_ciInf
          intro a
          linarith [hstep1 a]
        linarith
      · rw [lipschitzWith_iff_dist_le_mul]
        intro x y
        rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
        have haux : ∀ u v : X, barF b u - barF b v ≤ dist u v := by
          intro u v
          have hle : barF b u - dist u v ≤ barF b v := by
            apply le_ciInf
            intro a
            have h1 : barF b u ≤ (F a).1 u + dist a.1 b := ciInf_le (hbdd b u) a
            have h2 := (F a).2.2.dist_le_mul u v
            rw [NNReal.coe_one, one_mul, Real.dist_eq] at h2
            have h3 := (abs_le.mp h2).2
            linarith
          linarith
        constructor
        · have := haux y x
          rw [dist_comm] at this
          linarith
        · exact haux x y
    let G : B → Delta1Space X := fun b => ⟨barF b, hmem b⟩
    refine ⟨G, ?_, ?_⟩
    · rw [lipschitzWith_iff_dist_le_mul]
      intro b b'
      rw [NNReal.coe_one, one_mul]
      rw [dist_delta1_def]
      apply ciSup_le
      intro x
      rw [abs_le]
      have haux : ∀ u v : B, barF u x - barF v x ≤ dist u v := by
        intro u v
        have hle : barF u x - dist u v ≤ barF v x := by
          apply le_ciInf
          intro a
          have h1 : barF u x ≤ (F a).1 x + dist a.1 u := ciInf_le (hbdd u x) a
          have h2 : dist a.1 u ≤ dist a.1 v + dist v u := dist_triangle a.1 v u
          rw [dist_comm v u] at h2
          linarith
        linarith
      constructor
      · have := haux b' b
        rw [dist_comm] at this
        linarith
      · exact haux b b'
    · intro a
      apply Subtype.ext
      funext x
      apply le_antisymm
      · have h := ciInf_le (hbdd a.1 x) a
        simpa [dist_self] using h
      · apply le_ciInf
        intro a'
        have h1 : (F a).1 x - (F a').1 x ≤ dist (F a) (F a') :=
          (abs_le.mp (abs_sub_le_dist_delta1 (F a) (F a') x)).2
        have h2 : dist (F a) (F a') ≤ dist a.1 a'.1 := by
          have := hF.dist_le_mul a a'
          rw [NNReal.coe_one, one_mul, Subtype.dist_eq] at this
          exact this
        rw [dist_comm a.1 a'.1] at h2
        linarith
  · obtain ⟨x0⟩ := ‹Nonempty X›
    let c : Delta1Space X := ⟨fun x => dist x x0, extremal_subset_delta1 (dist_fun_mem_extremal x0)⟩
    refine ⟨fun _ => c, (LipschitzWith.const c).weaken zero_le_one, ?_⟩
    intro a
    exact (hA ⟨a.1, a.2⟩).elim

lemma dressP_delta1_lipschitz {X : Type} [MetricSpace X] [Nonempty X] :
    LipschitzWith 1 (fun f : Delta1Space X => dressP ⟨f.1, f.2.1⟩) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  rw [NNReal.coe_one, one_mul]
  have hed := dressPFun_edist_le f.2.1 g.2.1
  have hle : (⨆ x : X, edist (f.1 x) (g.1 x)) ≤ ENNReal.ofReal (dist f g) := by
    apply iSup_le
    intro x
    rw [real_edist_eq]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le_dist_delta1 f g x)
  have htot := le_trans hed hle
  rw [dist_extremal_def]
  apply ciSup_le
  intro x
  have hx : ENNReal.ofReal |(dressPFun f.1) x - (dressPFun g.1) x| ≤ ENNReal.ofReal (dist f g) := by
    simpa [real_edist_eq] using le_trans (le_iSup (fun z => edist (dressPFun f.1 z) (dressPFun g.1 z)) x) htot
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hx

lemma extremal_isInjective {X : Type} [MetricSpace X] [Nonempty X] :
    IsInjectiveMetric (ExtremalSpace X) := by
  intro B _ A f hf
  let f' : A → Delta1Space X := fun a => ⟨(f a).1, extremal_subset_delta1 (f a).2⟩
  have hf' : LipschitzWith 1 f' := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    exact hf.dist_le_mul a b
  obtain ⟨g', hg'Lip, hg'Ext⟩ := delta1_isInjective B A f' hf'
  let g : B → ExtremalSpace X := fun b => dressP ⟨(g' b).1, (g' b).2.1⟩
  refine ⟨g, ?_, ?_⟩
  · have hcomp : LipschitzWith (1 * 1) g := dressP_delta1_lipschitz.comp hg'Lip
    simpa only [mul_one] using hcomp
  · intro a
    simp only [g, hg'Ext a, f']
    apply Subtype.ext
    exact (f a).2.2 (dressPFun (f a).1) (dressPFun_mem_delta (f a).2.1) (dressPFun_le (f a).2.1)

theorem prove_claim_7 : claim_7 := fun X _ _ => ⟨delta1_isInjective, extremal_isInjective⟩

/-!
Claim 8 (Theorem 3.3 - Isbell's Theorem)
-/
def claim_8 : Prop :=
  ∀ (X : Type) [MetricSpace X] [Nonempty X],
    (∀ L : ExtremalSpace X → ExtremalSpace X,
      LipschitzWith 1 L → (∀ x : X, L (embedX X x) = embedX X x) → L = id) ∧
    IsInjectiveHull (embedX X) ∧
    (∀ (Y : Type) [MetricSpace Y] (i : X → Y),
      IsInjectiveHull i → ∃! I : ExtremalSpace X ≃ᵢ Y, ∀ x : X, I (embedX X x) = i x)

lemma isbell_part1 {X : Type} [MetricSpace X] [Nonempty X]
    (L : ExtremalSpace X → ExtremalSpace X) (hLip : LipschitzWith 1 L)
    (hfix : ∀ x : X, L (embedX X x) = embedX X x) : L = id := by
  funext f
  apply Subtype.ext
  apply f.2.2 (L f).1 (L f).2.1
  intro x
  calc (L f).1 x = dist (L f) (embedX X x) := (dist_extremal_embedX (L f) x).symm
    _ = dist (L f) (L (embedX X x)) := by rw [hfix x]
    _ ≤ dist f (embedX X x) := by simpa using hLip.dist_le_mul f (embedX X x)
    _ = f.1 x := dist_extremal_embedX f x

lemma isbell_part2 {X : Type} [MetricSpace X] [Nonempty X] :
    IsInjectiveHull (embedX X) := by
  refine ⟨⟨embedX_isometry, ?_⟩, extremal_isInjective⟩
  intro Z _ h hLip hhi
  let A : Set Z := Set.range (h ∘ embedX X)
  have hinv_exists : ∀ a : A, ∃ x : X, h (embedX X x) = a.1 := fun a => a.2
  choose invA hinvA using hinv_exists
  let f0 : A → ExtremalSpace X := fun a => embedX X (invA a)
  have hf0 : LipschitzWith 1 f0 := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    rw [NNReal.coe_one, one_mul]
    apply le_of_eq
    calc dist (embedX X (invA a)) (embedX X (invA b))
        = dist (invA a) (invA b) := embedX_isometry.dist_eq _ _
      _ = dist (h (embedX X (invA a))) (h (embedX X (invA b))) := (hhi.dist_eq _ _).symm
      _ = dist a b := by rw [hinvA a, hinvA b]; rfl
  obtain ⟨eBar, heBarLip, heBarExt⟩ := extremal_isInjective Z A f0 hf0
  have hLfix : ∀ x : X, (eBar ∘ h) (embedX X x) = embedX X x := by
    intro x
    have hxA : h (embedX X x) ∈ A := ⟨x, rfl⟩
    have h1 := heBarExt ⟨h (embedX X x), hxA⟩
    have h2 : invA ⟨h (embedX X x), hxA⟩ = x := hhi.injective (hinvA ⟨h (embedX X x), hxA⟩)
    simpa [f0, h2] using h1
  have hL : eBar ∘ h = id := isbell_part1 (eBar ∘ h) (by simpa using heBarLip.comp hLip) hLfix
  rw [isometry_iff_dist_eq]
  intro f g
  apply le_antisymm
  · simpa using hLip.dist_le_mul f g
  · calc dist f g = dist (eBar (h f)) (eBar (h g)) := by
          have hf1 := congrFun hL f
          have hg1 := congrFun hL g
          simp only [Function.comp_apply, id_eq] at hf1 hg1
          rw [hf1, hg1]
      _ ≤ dist (h f) (h g) := by simpa using heBarLip.dist_le_mul (h f) (h g)

lemma isbell_extend_isometry {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (i : X → Y) (hi : Isometry i) (Z : Type) [MetricSpace Z] (hZ : IsInjectiveMetric Z)
    (j : X → Z) (hj : LipschitzWith 1 j) :
    ∃ g : Y → Z, LipschitzWith 1 g ∧ ∀ x : X, g (i x) = j x := by
  let A : Set Y := Set.range i
  choose invA hinvA using (fun a : A => a.2)
  let f0 : A → Z := fun a => j (invA a)
  have hf0 : LipschitzWith 1 f0 := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    rw [NNReal.coe_one, one_mul]
    calc dist (j (invA a)) (j (invA b))
        ≤ dist (invA a) (invA b) := by simpa using hj.dist_le_mul _ _
      _ = dist (i (invA a)) (i (invA b)) := (hi.dist_eq _ _).symm
      _ = dist a b := by rw [hinvA a, hinvA b]; rfl
  obtain ⟨g, hgLip, hgExt⟩ := hZ Y A f0 hf0
  refine ⟨g, hgLip, ?_⟩
  intro x
  have hxA : i x ∈ A := ⟨x, rfl⟩
  have h1 := hgExt ⟨i x, hxA⟩
  have h2 : invA ⟨i x, hxA⟩ = x := hi.injective (hinvA ⟨i x, hxA⟩)
  simpa [f0, h2] using h1

theorem prove_claim_8 : claim_8 := by
  intro X _ _
  refine ⟨isbell_part1, isbell_part2, ?_⟩
  intro Y _ i hi
  obtain ⟨I, hILip, hIext⟩ :=
    isbell_extend_isometry (embedX X) embedX_isometry Y hi.2 i hi.1.1.lipschitzWith
  obtain ⟨eBar, heBarLip, heBarExt⟩ :=
    isbell_extend_isometry i hi.1.1 (ExtremalSpace X) extremal_isInjective (embedX X) embedX_isometry.lipschitzWith
  have hI_iso : Isometry I := isbell_part2.1.2 Y I hILip (by
    have hcomp : I ∘ embedX X = i := funext hIext
    rw [hcomp]
    exact hi.1.1)
  have heBar_iso : Isometry eBar := hi.1.2 (ExtremalSpace X) eBar heBarLip (by
    have hcomp : eBar ∘ i = embedX X := funext heBarExt
    rw [hcomp]
    exact embedX_isometry)
  have hleft : eBar ∘ I = id := isbell_part1 (eBar ∘ I) (by simpa using heBarLip.comp hILip) (fun x => by
    simp [hIext x, heBarExt x])
  have hright : ∀ y : Y, I (eBar y) = y := by
    intro y
    apply heBar_iso.injective
    have := congrFun hleft (eBar y)
    simpa using this
  let eqv : ExtremalSpace X ≃ᵢ Y :=
    { toFun := I
      invFun := eBar
      left_inv := fun f => congrFun hleft f
      right_inv := hright
      isometry_toFun := hI_iso }
  refine ⟨eqv, hIext, ?_⟩
  intro J hJ
  apply IsometryEquiv.ext
  intro f
  have hcomp : ((eqv.symm : Y → ExtremalSpace X) ∘ (J : ExtremalSpace X → Y)) = id := by
    apply isbell_part1 _ (by simpa using eqv.symm.isometry.lipschitzWith.comp J.isometry.lipschitzWith)
    intro x
    change eqv.symm (J (embedX X x)) = embedX X x
    rw [hJ x]
    exact heBarExt x
  have h1 : eqv.symm (J f) = f := congrFun hcomp f
  calc J f = eqv (eqv.symm (J f)) := (eqv.apply_symm_apply (J f)).symm
    _ = eqv f := congrArg eqv h1

/-!
Claim 9 (Proposition 3.4)
-/
def claim_9 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (i : X → Y),
    Isometry i →
    let c1 : Prop := IsInjectiveHull i
    let c2 : Prop := IsEssentialEmbedding i ∧
      ∀ (Z : Type) [MetricSpace Z] (j : Y → Z), IsEssentialEmbedding j → Function.Surjective j
    let c3 : Prop := IsInjectiveMetric Y ∧
      ∀ S : Set Y, Set.range i ⊆ S → IsInjectiveMetric S → S = Set.univ
    let c4 : Prop := IsInjectiveMetric Y ∧
      ∀ (Z : Type) [MetricSpace Z] (j : X → Z),
        IsInjectiveMetric Z → Isometry j → ∃ h : Y → Z, Isometry h ∧ h ∘ i = j
    (c1 ↔ c2) ∧ (c2 ↔ c3) ∧ (c3 ↔ c4)

lemma punit_isInjective : IsInjectiveMetric PUnit := by
  intro B _ A f _
  refine ⟨fun _ => PUnit.unit, (LipschitzWith.const PUnit.unit).weaken zero_le_one, ?_⟩
  intro a
  rfl

lemma injective_nonempty {X : Type} [MetricSpace X] (hX : IsInjectiveMetric X) : Nonempty X := by
  obtain ⟨g, _, _⟩ := hX PUnit ∅ (fun a => a.2.elim) (by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a; exact a.2.elim)
  exact ⟨g PUnit.unit⟩

lemma exists_injective_hull (X : Type) [MetricSpace X] :
    ∃ (E : Type) (_ : MetricSpace E) (e : X → E), IsInjectiveHull e := by
  by_cases hne : Nonempty X
  · exact ⟨ExtremalSpace X, instMetricSpaceExtremalSpace, embedX X, isbell_part2⟩
  · haveI : IsEmpty X := not_nonempty_iff.mp hne
    refine ⟨PUnit, inferInstance, fun x => isEmptyElim x, ?_, punit_isInjective⟩
    refine ⟨isometry_iff_dist_eq.mpr (fun x => isEmptyElim x), ?_⟩
    intro Z _ h _ _
    rw [isometry_iff_dist_eq]
    intro a b
    cases a; cases b; simp

theorem prove_claim_9 : claim_9 := by
  intro X Y _ _ i hi
  have h12 : IsInjectiveHull i →
      (IsEssentialEmbedding i ∧
        ∀ (Z : Type) [MetricSpace Z] (j : Y → Z), IsEssentialEmbedding j → Function.Surjective j) := by
    intro ⟨hess, hinj⟩
    refine ⟨hess, ?_⟩
    intro Z _ j hj
    obtain ⟨r, hrLip, hrExt⟩ := isbell_extend_isometry j hj.1 Y hinj id LipschitzWith.id
    have hrIso : Isometry r := hj.2 Y r hrLip (by
      have : r ∘ j = id := funext hrExt
      rw [this]; exact isometry_id)
    intro z
    refine ⟨r z, ?_⟩
    apply hrIso.injective
    exact hrExt (r z)
  have h21 : (IsEssentialEmbedding i ∧
      ∀ (Z : Type) [MetricSpace Z] (j : Y → Z), IsEssentialEmbedding j → Function.Surjective j) →
      IsInjectiveHull i := by
    intro ⟨hess, hmax⟩
    refine ⟨hess, ?_⟩
    obtain ⟨E, _, e, he⟩ := exists_injective_hull Y
    have hsurj : Function.Surjective e := hmax E e he.1
    let eqv : Y ≃ᵢ E := isomEquivOfBijective e he.1.1 ⟨he.1.1.injective, hsurj⟩
    intro B _ A f hf
    obtain ⟨g, hgLip, hgExt⟩ := he.2 B A (eqv ∘ f) (by simpa using eqv.isometry.lipschitzWith.comp hf)
    refine ⟨eqv.symm ∘ g, by simpa using eqv.symm.isometry.lipschitzWith.comp hgLip, ?_⟩
    intro a
    simp [hgExt a]
  have h13 : IsInjectiveHull i →
      (IsInjectiveMetric Y ∧
        ∀ S : Set Y, Set.range i ⊆ S → IsInjectiveMetric S → S = Set.univ) := by
    intro ⟨hess, hinj⟩
    refine ⟨hinj, ?_⟩
    intro S hsub hSinj
    obtain ⟨r, hrLip, hrExt⟩ := hSinj Y S id LipschitzWith.id
    let r' : Y → Y := fun y => (r y).1
    have hr'Lip : LipschitzWith 1 r' := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      exact hrLip.dist_le_mul a b
    have hr'i : r' ∘ i = i := by
      funext x
      have hx : i x ∈ S := hsub ⟨x, rfl⟩
      have := hrExt ⟨i x, hx⟩
      exact congrArg Subtype.val this
    have hr'Iso : Isometry r' := hess.2 Y r' hr'Lip (by rw [hr'i]; exact hi)
    ext y
    simp only [Set.mem_univ, iff_true]
    have hrr : r' (r' y) = r' y := congrArg Subtype.val (hrExt (r y))
    have hy : r' y = y := hr'Iso.injective hrr
    rw [← hy]
    exact (r y).2
  have h34 : (IsInjectiveMetric Y ∧
      ∀ S : Set Y, Set.range i ⊆ S → IsInjectiveMetric S → S = Set.univ) →
      (IsInjectiveMetric Y ∧
        ∀ (Z : Type) [MetricSpace Z] (j : X → Z),
          IsInjectiveMetric Z → Isometry j → ∃ h : Y → Z, Isometry h ∧ h ∘ i = j) := by
    intro ⟨hYinj, hmin⟩
    refine ⟨hYinj, ?_⟩
    obtain ⟨E, _, e, he⟩ := exists_injective_hull X
    obtain ⟨u, huLip, huExt⟩ := isbell_extend_isometry e he.1.1 Y hYinj i hi.lipschitzWith
    have huIso : Isometry u := he.1.2 Y u huLip (by
      have : u ∘ e = i := funext huExt
      rw [this]; exact hi)
    have hrangeInj : IsInjectiveMetric (Set.range u) := by
      let eqv : E ≃ᵢ Set.range u := huIso.isometryEquivOnRange
      intro B _ A f hf
      obtain ⟨g, hgLip, hgExt⟩ := he.2 B A (eqv.symm ∘ f) (by simpa using eqv.symm.isometry.lipschitzWith.comp hf)
      refine ⟨eqv ∘ g, by simpa using eqv.isometry.lipschitzWith.comp hgLip, ?_⟩
      intro a
      simp [hgExt a]
    have hrangeSub : Set.range i ⊆ Set.range u := by
      rintro _ ⟨x, rfl⟩
      exact ⟨e x, huExt x⟩
    have hrangeUniv : Set.range u = Set.univ := hmin (Set.range u) hrangeSub hrangeInj
    have huSurj : Function.Surjective u := Set.range_eq_univ.mp hrangeUniv
    let eqvU : E ≃ᵢ Y := isomEquivOfBijective u huIso ⟨huIso.injective, huSurj⟩
    intro Z _ j hZinj hj
    obtain ⟨v, hvLip, hvExt⟩ := isbell_extend_isometry e he.1.1 Z hZinj j hj.lipschitzWith
    have hvIso : Isometry v := he.1.2 Z v hvLip (by
      have : v ∘ e = j := funext hvExt
      rw [this]; exact hj)
    refine ⟨v ∘ eqvU.symm, hvIso.comp eqvU.symm.isometry, ?_⟩
    funext x
    have : eqvU.symm (i x) = e x := by
      apply eqvU.injective
      rw [eqvU.apply_symm_apply]
      exact (huExt x).symm
    simp [this, hvExt x]
  have h41 : (IsInjectiveMetric Y ∧
      ∀ (Z : Type) [MetricSpace Z] (j : X → Z),
        IsInjectiveMetric Z → Isometry j → ∃ h : Y → Z, Isometry h ∧ h ∘ i = j) →
      IsInjectiveHull i := by
    intro ⟨hYinj, hsmall⟩
    refine ⟨⟨hi, ?_⟩, hYinj⟩
    by_cases hne : Nonempty X
    · obtain ⟨h, hhIso, hhi⟩ := hsmall (ExtremalSpace X) (embedX X) extremal_isInjective embedX_isometry
      obtain ⟨u, huLip, huExt⟩ := isbell_extend_isometry (embedX X) embedX_isometry Y hYinj i hi.lipschitzWith
      have hcomp : h ∘ u = id := isbell_part1 (h ∘ u) (by simpa using hhIso.lipschitzWith.comp huLip) (fun x => by
        have h1 := congrFun hhi x
        simp only [Function.comp_apply] at h1
        simp [huExt x, h1])
      have hsurj : Function.Surjective h := fun f => ⟨u f, congrFun hcomp f⟩
      let eqv : Y ≃ᵢ ExtremalSpace X := isomEquivOfBijective h hhIso ⟨hhIso.injective, hsurj⟩
      intro Z _ g hgLip hgi
      have hge : Isometry (g ∘ eqv.symm) := isbell_part2.1.2 Z (g ∘ eqv.symm)
        (by simpa using hgLip.comp eqv.symm.isometry.lipschitzWith) (by
          have : (g ∘ eqv.symm) ∘ embedX X = g ∘ i := by
            funext x
            have h1 : eqv (i x) = embedX X x := congrFun hhi x
            have h2 : eqv.symm (embedX X x) = i x := by rw [← h1, eqv.symm_apply_apply]
            simp [h2]
          rw [this]; exact hgi)
      have hEq : g = (g ∘ eqv.symm) ∘ eqv := by funext y; simp
      rw [hEq]
      exact hge.comp eqv.isometry
    · haveI : IsEmpty X := not_nonempty_iff.mp hne
      obtain ⟨h, hhIso, _⟩ := hsmall PUnit (fun x => isEmptyElim x) punit_isInjective
        (isometry_iff_dist_eq.mpr (fun x => isEmptyElim x))
      intro Z _ g _ _
      rw [isometry_iff_dist_eq]
      intro a b
      have hab : a = b := hhIso.injective (Subsingleton.elim (h a) (h b))
      subst hab
      simp
  exact ⟨⟨h12, h21⟩, ⟨fun h2 => h13 (h21 h2), fun h3 => h12 (h41 (h34 h3))⟩,
         ⟨h34, fun h4 => h13 (h41 h4)⟩⟩

/-!
Claim 10 (Proposition 3.5)
-/
def claim_10 : Prop :=
  ∀ (X' : Type) [MetricSpace X'] [Nonempty X'] (X : Set X') [Nonempty X],
    (∃ h : ExtremalSpace X → ExtremalSpace X',
      Isometry h ∧ ∀ (f : ExtremalSpace X) (x : X), (h f).1 x.1 = f.1 x) ∧
    (∀ (g : ExtremalSpace X) (f' : ExtremalSpace X'),
      ∃ g' : ExtremalSpace X',
        (∀ x : X, g'.1 x.1 = g.1 x) ∧
        dist g' f' = ⨆ x : X, |g.1 x - f'.1 x.1|)

theorem prove_claim_10 : claim_10 := by
  intro X' _ _ X _
  constructor
  · have hbdd : ∀ (f : ExtremalSpace X) (y : X'),
        BddBelow (Set.range (fun x : X => f.1 x + dist x.1 y)) := by
      intro f y
      refine ⟨0, ?_⟩
      rintro _ ⟨x, rfl⟩
      linarith [delta_nonneg f.2.1 x, dist_nonneg (x := x.1) (y := y)]
    let fBar : ExtremalSpace X → X' → ℝ := fun f y => ⨅ x : X, (f.1 x + dist x.1 y)
    have hfBar_delta : ∀ f : ExtremalSpace X, fBar f ∈ DeltaSet X' := by
      intro f y z
      have h1 : ∀ x1 x2 : X, dist y z ≤ f.1 x1 + dist x1.1 y + (f.1 x2 + dist x2.1 z) := by
        intro x1 x2
        have hd : dist x1.1 x2.1 ≤ f.1 x1 + f.1 x2 := f.2.1 x1 x2
        have ht1 : dist y z ≤ dist y x1.1 + dist x1.1 z := dist_triangle y x1.1 z
        have ht2 : dist x1.1 z ≤ dist x1.1 x2.1 + dist x2.1 z := dist_triangle x1.1 x2.1 z
        rw [dist_comm y x1.1] at ht1
        linarith
      have hstep1 : ∀ x1 : X, dist y z - (f.1 x1 + dist x1.1 y) ≤ fBar f z := by
        intro x1
        apply le_ciInf
        intro x2
        linarith [h1 x1 x2]
      have hstep2 : dist y z - fBar f z ≤ fBar f y := by
        apply le_ciInf
        intro x1
        linarith [hstep1 x1]
      linarith
    have hfBar_rest : ∀ (f : ExtremalSpace X) (x : X), fBar f x.1 = f.1 x := by
      intro f x
      apply le_antisymm
      · simpa [dist_self] using ciInf_le (hbdd f x.1) x
      · apply le_ciInf
        intro x'
        have hlip := (extremal_lipschitz f.2).dist_le_mul x x'
        rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
        have h1 := (abs_le.mp hlip).2
        have hdist : dist x x' = dist x'.1 x.1 := dist_comm x.1 x'.1
        linarith
    let h : ExtremalSpace X → ExtremalSpace X' := fun f => dressP ⟨fBar f, hfBar_delta f⟩
    have hh_rest : ∀ (f : ExtremalSpace X) (x : X), (h f).1 x.1 = f.1 x := by
      intro f
      have hle : ∀ x : X, (h f).1 x.1 ≤ f.1 x := fun x =>
        le_trans (dressPFun_le (hfBar_delta f) x.1) (le_of_eq (hfBar_rest f x))
      have hD : (fun x : X => (h f).1 x.1) ∈ DeltaSet X := fun a b => (h f).2.1 a.1 b.1
      have heq := f.2.2 (fun x : X => (h f).1 x.1) hD hle
      intro x
      exact congrFun heq x
    refine ⟨h, ?_, hh_rest⟩
    rw [isometry_iff_dist_eq]
    intro f g
    apply le_antisymm
    · have hed := dressPFun_edist_le (hfBar_delta f) (hfBar_delta g)
      have hbar_le : ∀ y : X', |fBar f y - fBar g y| ≤ dist f g := by
        intro y
        rw [abs_le]
        have haux : ∀ u v : ExtremalSpace X, fBar u y - fBar v y ≤ dist u v := by
          intro u v
          have hle : fBar u y - dist u v ≤ fBar v y := by
            apply le_ciInf
            intro x
            have h1 : fBar u y ≤ u.1 x + dist x.1 y := ciInf_le (hbdd u y) x
            have h2 := (abs_le.mp (abs_sub_le_dist_extremal u v x)).2
            linarith
          linarith
        constructor
        · have := haux g f; rw [dist_comm] at this; linarith
        · exact haux f g
      have hle : (⨆ y : X', edist (fBar f y) (fBar g y)) ≤ ENNReal.ofReal (dist f g) := by
        apply iSup_le
        intro y
        rw [real_edist_eq]
        exact ENNReal.ofReal_le_ofReal (hbar_le y)
      rw [dist_extremal_def]
      apply ciSup_le
      intro y
      have hy : ENNReal.ofReal |(h f).1 y - (h g).1 y| ≤ ENNReal.ofReal (dist f g) := by
        simpa [h, dressP, real_edist_eq] using
          le_trans (le_iSup (fun z => edist ((h f).1 z) ((h g).1 z)) y) (le_trans hed hle)
      exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hy
    · rw [dist_extremal_def]
      apply ciSup_le
      intro x
      rw [← hh_rest f x, ← hh_rest g x]
      exact abs_sub_le_dist_extremal (h f) (h g) x.1
  · classical
    intro g f'
    have hrest_d1 : (fun x : X => f'.1 x.1) ∈ Delta1Set X := by
      refine ⟨fun a b => f'.2.1 a.1 b.1, ?_⟩
      rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      exact (extremal_lipschitz f'.2).dist_le_mul a.1 b.1
    have hbdd_nu : BddAbove (Set.range (fun x : X => |g.1 x - f'.1 x.1|)) :=
      delta1_diff_bddAbove (extremal_subset_delta1 g.2) hrest_d1
    let ν : ℝ := ⨆ x : X, |g.1 x - f'.1 x.1|
    have hnu_nonneg : 0 ≤ ν := by
      obtain ⟨x0⟩ := ‹Nonempty X›
      exact le_trans (abs_nonneg _) (le_ciSup hbdd_nu x0)
    have hnu_ge : ∀ x : X, |g.1 x - f'.1 x.1| ≤ ν := fun x => le_ciSup hbdd_nu x
    let gTilde : X' → ℝ := fun y => if hy : y ∈ X then g.1 ⟨y, hy⟩ else f'.1 y + ν
    have hgTilde_delta : gTilde ∈ DeltaSet X' := by
      intro y z
      by_cases hy : y ∈ X <;> by_cases hz : z ∈ X
      · simp only [gTilde, dite_eq_left, hy, hz, ↓reduceDIte]
        exact g.2.1 ⟨y, hy⟩ ⟨z, hz⟩
      · simp only [gTilde, hy, hz, ↓reduceDIte]
        have h1 := (abs_le.mp (hnu_ge ⟨y, hy⟩)).1
        have h2 := f'.2.1 y z
        linarith
      · simp only [gTilde, hy, hz, ↓reduceDIte]
        have h1 := (abs_le.mp (hnu_ge ⟨z, hz⟩)).1
        have h2 := f'.2.1 y z
        linarith
      · simp only [gTilde, hy, hz, ↓reduceDIte]
        have h2 := f'.2.1 y z
        linarith
    let g' : ExtremalSpace X' := dressP ⟨gTilde, hgTilde_delta⟩
    have hg'_rest : ∀ x : X, g'.1 x.1 = g.1 x := by
      have hle : ∀ x : X, g'.1 x.1 ≤ g.1 x := by
        intro x
        have h1 := dressPFun_le hgTilde_delta x.1
        simpa [g', dressP, gTilde, x.2] using h1
      have hD : (fun x : X => g'.1 x.1) ∈ DeltaSet X := fun a b => g'.2.1 a.1 b.1
      have heq := g.2.2 (fun x : X => g'.1 x.1) hD hle
      intro x
      exact congrFun heq x
    have hg'_le : ∀ y : X', g'.1 y ≤ f'.1 y + ν := by
      intro y
      have h1 := dressPFun_le hgTilde_delta y
      by_cases hy : y ∈ X
      · simp only [g', dressP, gTilde, hy, ↓reduceDIte] at h1 ⊢
        have h2 := (abs_le.mp (hnu_ge ⟨y, hy⟩)).2
        linarith
      · simpa [g', dressP, gTilde, hy] using h1
    have hg'_ge : ∀ y : X', f'.1 y - ν ≤ g'.1 y := by
      intro y
      have h1 := extremal_eq_star f'.2 y
      have h2 := extremal_eq_star g'.2 y
      rw [h1, h2]
      have hle : starOp f'.1 y - ν ≤ starOp g'.1 y := by
        have hle' : starOp f'.1 y ≤ starOp g'.1 y + ν := by
          apply ciSup_le
          intro z
          have hz1 : dist y z - g'.1 z ≤ starOp g'.1 y := le_ciSup (starOp_bddAbove g'.2.1 y) z
          have hz2 := hg'_le z
          linarith
        linarith
      exact hle
    refine ⟨g', hg'_rest, ?_⟩
    apply le_antisymm
    · rw [dist_extremal_def]
      apply ciSup_le
      intro y
      rw [abs_le]
      constructor
      · linarith [hg'_ge y]
      · linarith [hg'_le y]
    · apply ciSup_le
      intro x
      rw [← hg'_rest x]
      exact abs_sub_le_dist_extremal g' f' x.1

/-!
Claim 11 (Proposition 3.7)
-/
def claim_11 : Prop :=
  ∀ (X : Type) [MetricSpace X] [Nonempty X],
    (∃ act : (X ≃ᵢ X) → (ExtremalSpace X ≃ᵢ ExtremalSpace X),
      (∀ L : X ≃ᵢ X, (∀ x : X, act L (embedX X x) = embedX X (L x)) ∧
        ∀ M : ExtremalSpace X ≃ᵢ ExtremalSpace X,
          (∀ x : X, M (embedX X x) = embedX X (L x)) → M = act L) ∧
      (∀ (L : X ≃ᵢ X) (f : ExtremalSpace X) (x : X), (act L f).1 x = f.1 (L.symm x)) ∧
      (∀ f : ExtremalSpace X, act 1 f = f) ∧
      (∀ (L₁ L₂ : X ≃ᵢ X) (f : ExtremalSpace X), act (L₁ * L₂) f = act L₁ (act L₂ f))) ∧
    (∀ L : X ≃ᵢ X,
      (∀ f : X → ℝ, f ∈ DeltaSet X ↔ (fun x => f (L.symm x)) ∈ DeltaSet X) ∧
      (∀ (f : X → ℝ) (x : X), f ∈ DeltaSet X →
        dressPFun f (L.symm x) = dressPFun (fun y => f (L.symm y)) x))

lemma delta_comp_isom {X : Type} [MetricSpace X] (L : X ≃ᵢ X) (f : X → ℝ) :
    f ∈ DeltaSet X ↔ (fun x => f (L.symm x)) ∈ DeltaSet X := by
  constructor
  · intro hf x y
    have := hf (L.symm x) (L.symm y)
    simpa [L.symm.dist_eq] using this
  · intro hf x y
    have := hf (L x) (L y)
    simpa [L.dist_eq] using this

lemma extremal_comp_isom {X : Type} [MetricSpace X] (L : X ≃ᵢ X) {f : X → ℝ}
    (hf : f ∈ ExtremalSet X) : (fun x => f (L.symm x)) ∈ ExtremalSet X := by
  refine ⟨(delta_comp_isom L f).mp hf.1, ?_⟩
  intro g hg hle
  have hg' : (fun x => g (L x)) ∈ DeltaSet X := by
    have := (delta_comp_isom L.symm g).mp hg
    simpa using this
  have hle' : ∀ x, g (L x) ≤ f x := fun x => by simpa using hle (L x)
  have heq := hf.2 (fun x => g (L x)) hg' hle'
  funext x
  have := congrFun heq (L.symm x)
  simpa using this

noncomputable def liftIsom {X : Type} [MetricSpace X] [Nonempty X] (L : X ≃ᵢ X) :
    ExtremalSpace X ≃ᵢ ExtremalSpace X :=
  { toFun := fun f => ⟨fun x => f.1 (L.symm x), extremal_comp_isom L f.2⟩
    invFun := fun f => ⟨fun x => f.1 (L x), by
      have := extremal_comp_isom L.symm f.2
      simpa using this⟩
    left_inv := fun f => by apply Subtype.ext; funext x; simp
    right_inv := fun f => by apply Subtype.ext; funext x; simp
    isometry_toFun := by
      refine isometry_iff_dist_eq.mpr ?_
      intro f g
      change (⨆ x : X, |f.1 (L.symm x) - g.1 (L.symm x)|) = ⨆ x : X, |f.1 x - g.1 x|
      exact Equiv.iSup_comp (g := fun z => |f.1 z - g.1 z|) L.symm.toEquiv }

lemma starOp_comp_isom {X : Type} [MetricSpace X] (L : X ≃ᵢ X) (f : X → ℝ) (x : X) :
    starOp f (L.symm x) = starOp (fun y => f (L.symm y)) x := by
  simp only [starOp]
  rw [← Equiv.iSup_comp (g := fun z => dist (L.symm x) z - f z) L.symm.toEquiv]
  congr 1
  funext z
  simp [L.symm.dist_eq]

lemma dressQ_comp_isom {X : Type} [MetricSpace X] (L : X ≃ᵢ X) (f : X → ℝ) :
    (fun x => dressQ f (L.symm x)) = dressQ (fun y => f (L.symm y)) := by
  funext x
  simp only [dressQ, starOp_comp_isom]

lemma dressQ_iter_comp_isom {X : Type} [MetricSpace X] (L : X ≃ᵢ X) (f : X → ℝ) :
    ∀ n : ℕ, (fun x => (dressQ^[n] f) (L.symm x)) = dressQ^[n] (fun y => f (L.symm y))
  | 0 => rfl
  | n + 1 => by
      simp only [Function.iterate_succ_apply']
      rw [dressQ_comp_isom, dressQ_iter_comp_isom L f n]

theorem prove_claim_11 : claim_11 := by
  intro X _ _
  refine ⟨⟨liftIsom, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro L
    have hL : ∀ x : X, liftIsom L (embedX X x) = embedX X (L x) := by
      intro x
      apply Subtype.ext
      funext y
      simp only [liftIsom, embedX, IsometryEquiv.coe_mk, Equiv.coe_fn_mk]
      calc dist (L.symm y) x = dist (L (L.symm y)) (L x) := (L.dist_eq _ _).symm
        _ = dist y (L x) := by rw [L.apply_symm_apply]
    refine ⟨hL, ?_⟩
    intro M hM
    apply IsometryEquiv.ext
    intro f
    have hcomp : (((liftIsom L).symm : ExtremalSpace X → ExtremalSpace X) ∘ (M : ExtremalSpace X → ExtremalSpace X)) = id := by
      apply isbell_part1 _ (by simpa using (liftIsom L).symm.isometry.lipschitzWith.comp M.isometry.lipschitzWith)
      intro x
      change (liftIsom L).symm (M (embedX X x)) = embedX X x
      rw [hM x, ← hL x, (liftIsom L).symm_apply_apply]
    have h1 : (liftIsom L).symm (M f) = f := congrFun hcomp f
    calc M f = liftIsom L ((liftIsom L).symm (M f)) := ((liftIsom L).apply_symm_apply _).symm
      _ = liftIsom L f := congrArg (liftIsom L) h1
  · intro L f x; rfl
  · intro f; apply Subtype.ext; funext x; rfl
  · intro L₁ L₂ f; apply Subtype.ext; funext x; rfl
  · intro L
    refine ⟨delta_comp_isom L, ?_⟩
    intro f x _
    simp only [dressPFun]
    congr 1
    funext n
    exact congrFun (dressQ_iter_comp_isom L f (n + 1)) x

/-!
Claim 12 (Proposition 3.8)
-/
def claim_12 : Prop :=
  ∀ (X : Type) [MetricSpace X], IsInjectiveMetric X →
    ∃ γ : X → X → Set.Icc (0 : ℝ) 1 → X,
      IsGeodesicBicombing γ ∧
      (∀ (x y x' y' : X) (t : Set.Icc (0 : ℝ) 1),
        dist (γ x y t) (γ x' y' t) ≤ (1 - (t : ℝ)) * dist x x' + (t : ℝ) * dist y y') ∧
      (∀ (x y : X) (t : Set.Icc (0 : ℝ) 1),
        γ x y t = γ y x ⟨1 - (t : ℝ), ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩) ∧
      (∀ (L : X ≃ᵢ X) (x y : X) (t : Set.Icc (0 : ℝ) 1),
        L (γ x y t) = γ (L x) (L y) t)

lemma injective_embedX_surjective {X : Type} [MetricSpace X] [Nonempty X]
    (hX : IsInjectiveMetric X) : Function.Surjective (embedX X) := by
  have h12 := (prove_claim_9 X X id isometry_id).1.1
  have hId : IsInjectiveHull (id : X → X) := ⟨⟨isometry_id, fun Z _ h _ hh => hh⟩, hX⟩
  exact (h12 hId).2 (ExtremalSpace X) (embedX X) isbell_part2.1

theorem prove_claim_12 : claim_12 := by
  intro X _ hX
  haveI : Nonempty X := injective_nonempty hX
  let eqvE : X ≃ᵢ ExtremalSpace X :=
    isomEquivOfBijective (embedX X) embedX_isometry ⟨embedX_isometry.injective, injective_embedX_surjective hX⟩
  have hcomb_mem : ∀ (x y : X) (t : Set.Icc (0 : ℝ) 1),
      (fun w : X => (1 - (t : ℝ)) * dist w x + (t : ℝ) * dist w y) ∈ Delta1Set X := by
    intro x y t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
    refine ⟨?_, ?_⟩
    · intro a b
      have hx := dist_fun_mem_extremal x |>.1 a b
      have hy := dist_fun_mem_extremal y |>.1 a b
      nlinarith
    · rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
      have hx := abs_dist_sub_le a b x
      have hy := abs_dist_sub_le a b y
      rw [abs_le] at hx hy
      constructor <;> nlinarith
  let comb : X → X → Set.Icc (0 : ℝ) 1 → Delta1Space X :=
    fun x y t => ⟨fun w => (1 - (t : ℝ)) * dist w x + (t : ℝ) * dist w y, hcomb_mem x y t⟩
  let γ : X → X → Set.Icc (0 : ℝ) 1 → X :=
    fun x y t => eqvE.symm (dressP ⟨(comb x y t).1, (comb x y t).2.1⟩)
  have hγ_conv : ∀ (x y x' y' : X) (t : Set.Icc (0 : ℝ) 1),
      dist (γ x y t) (γ x' y' t) ≤ (1 - (t : ℝ)) * dist x x' + (t : ℝ) * dist y y' := by
    intro x y x' y' t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
    calc dist (γ x y t) (γ x' y' t)
        = dist (dressP ⟨(comb x y t).1, (comb x y t).2.1⟩)
               (dressP ⟨(comb x' y' t).1, (comb x' y' t).2.1⟩) := eqvE.symm.dist_eq _ _
      _ ≤ dist (comb x y t) (comb x' y' t) := by
          simpa using dressP_delta1_lipschitz.dist_le_mul (comb x y t) (comb x' y' t)
      _ ≤ (1 - (t : ℝ)) * dist x x' + (t : ℝ) * dist y y' := by
          rw [dist_delta1_def]
          apply ciSup_le
          intro w
          simp only [comb]
          have h1 : |dist w x - dist w x'| ≤ dist x x' := by
            rw [dist_comm w x, dist_comm w x']
            exact abs_dist_sub_le x x' w
          have h2 : |dist w y - dist w y'| ≤ dist y y' := by
            rw [dist_comm w y, dist_comm w y']
            exact abs_dist_sub_le y y' w
          rw [abs_le] at h1 h2 ⊢
          constructor <;> nlinarith
  have hγ0 : ∀ x y : X, γ x y ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = x := by
    intro x y
    apply eqvE.injective
    simp only [γ, eqvE.apply_symm_apply]
    have heqv_x : eqvE x = embedX X x := rfl
    rw [heqv_x]
    have hcomb0 : (comb x y ⟨0, ⟨le_rfl, zero_le_one⟩⟩).1 = (embedX X x).1 := by
      funext w; simp [comb, embedX]
    apply Subtype.ext
    exact (embedX X x).2.2 (dressPFun (comb x y ⟨0, ⟨le_rfl, zero_le_one⟩⟩).1)
      (dressPFun_mem_delta (comb x y ⟨0, ⟨le_rfl, zero_le_one⟩⟩).2.1)
      (fun w => by rw [← hcomb0]; exact dressPFun_le (comb x y ⟨0, ⟨le_rfl, zero_le_one⟩⟩).2.1 w)
  have hγ1 : ∀ x y : X, γ x y ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = y := by
    intro x y
    apply eqvE.injective
    simp only [γ, eqvE.apply_symm_apply]
    have heqv_y : eqvE y = embedX X y := rfl
    rw [heqv_y]
    have hcomb1 : (comb x y ⟨1, ⟨zero_le_one, le_rfl⟩⟩).1 = (embedX X y).1 := by
      funext w; simp [comb, embedX]
    apply Subtype.ext
    exact (embedX X y).2.2 (dressPFun (comb x y ⟨1, ⟨zero_le_one, le_rfl⟩⟩).1)
      (dressPFun_mem_delta (comb x y ⟨1, ⟨zero_le_one, le_rfl⟩⟩).2.1)
      (fun w => by rw [← hcomb1]; exact dressPFun_le (comb x y ⟨1, ⟨zero_le_one, le_rfl⟩⟩).2.1 w)
  have hγ_speed_le : ∀ (x y : X) (s t : Set.Icc (0 : ℝ) 1), (s : ℝ) ≤ (t : ℝ) →
      dist (γ x y s) (γ x y t) ≤ ((t : ℝ) - (s : ℝ)) * dist x y := by
    intro x y s t hst
    calc dist (γ x y s) (γ x y t)
        = dist (dressP ⟨(comb x y s).1, (comb x y s).2.1⟩)
               (dressP ⟨(comb x y t).1, (comb x y t).2.1⟩) := eqvE.symm.dist_eq _ _
      _ ≤ dist (comb x y s) (comb x y t) := by
          simpa using dressP_delta1_lipschitz.dist_le_mul (comb x y s) (comb x y t)
      _ ≤ ((t : ℝ) - (s : ℝ)) * dist x y := by
          rw [dist_delta1_def]
          apply ciSup_le
          intro w
          simp only [comb]
          have h1 : |dist w x - dist w y| ≤ dist x y := by
            rw [dist_comm w x, dist_comm w y]
            exact abs_dist_sub_le x y w
          have heq : (1 - (s : ℝ)) * dist w x + (s : ℝ) * dist w y -
              ((1 - (t : ℝ)) * dist w x + (t : ℝ) * dist w y) =
              ((t : ℝ) - (s : ℝ)) * (dist w x - dist w y) := by ring
          rw [heq, abs_mul, abs_of_nonneg (by linarith)]
          exact mul_le_mul_of_nonneg_left h1 (by linarith)
  refine ⟨γ, ?_, hγ_conv, ?_, ?_⟩
  · intro x y
    refine ⟨hγ0 x y, hγ1 x y, ?_⟩
    intro s t hst
    apply le_antisymm (hγ_speed_le x y s t hst)
    have h0s := hγ_speed_le x y ⟨0, ⟨le_rfl, zero_le_one⟩⟩ s s.2.1
    have ht1 := hγ_speed_le x y t ⟨1, ⟨zero_le_one, le_rfl⟩⟩ t.2.2
    rw [hγ0 x y] at h0s
    rw [hγ1 x y] at ht1
    have htri1 := dist_triangle x (γ x y s) y
    have htri2 := dist_triangle (γ x y s) (γ x y t) y
    linarith
  · intro x y t
    simp only [γ]
    congr 1
    apply Subtype.ext
    change dressPFun (comb x y t).1 =
      dressPFun (comb y x ⟨1 - (t : ℝ), ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩).1
    congr 1
    funext w
    simp only [comb]
    ring
  · intro L x y t
    apply eqvE.injective
    have hLeqv : eqvE (L (γ x y t)) = liftIsom L (eqvE (γ x y t)) := by
      apply Subtype.ext
      funext w
      change dist w (L (γ x y t)) = dist (L.symm w) (γ x y t)
      calc dist w (L (γ x y t)) = dist (L.symm w) (L.symm (L (γ x y t))) := (L.symm.dist_eq _ _).symm
        _ = dist (L.symm w) (γ x y t) := by rw [L.symm_apply_apply]
    rw [hLeqv, eqvE.apply_symm_apply, eqvE.apply_symm_apply]
    apply Subtype.ext
    funext w
    change dressPFun (comb x y t).1 (L.symm w) = dressPFun (comb (L x) (L y) t).1 w
    have heq := (prove_claim_11 X).2 L |>.2 (comb x y t).1 w (comb x y t).2.1
    rw [heq]
    congr 1
    funext z
    simp only [comb]
    have hdx : dist (L.symm z) x = dist z (L x) := by
      calc dist (L.symm z) x = dist (L (L.symm z)) (L x) := (L.dist_eq _ _).symm
        _ = dist z (L x) := by rw [L.apply_symm_apply]
    have hdy : dist (L.symm z) y = dist z (L y) := by
      calc dist (L.symm z) y = dist (L (L.symm z)) (L y) := (L.dist_eq _ _).symm
        _ = dist z (L y) := by rw [L.apply_symm_apply]
    rw [hdx, hdy]

/-!
Claim 3 (Proposition 2.2)
-/
def claim_3 : Prop :=
  ∀ (X : Type) [MetricSpace X], IsInjectiveMetric X ↔ IsAbsOneLipRetract X

lemma lpTop_isInjective {I : Type} : IsInjectiveMetric (lp (fun _ : I => ℝ) ⊤) := by
  intro B _ A f hf
  by_cases hA : A.Nonempty
  · haveI : Nonempty A := hA.to_subtype
    obtain ⟨a0⟩ := ‹Nonempty A›
    have hbdd : ∀ b : B, ∀ i : I, BddAbove (Set.range (fun a : A => (f a) i - dist a.1 b)) := by
      intro b i
      refine ⟨(f a0) i + dist a0.1 b, ?_⟩
      rintro _ ⟨a, rfl⟩
      have h1 : |(f a) i - (f a0) i| ≤ dist (f a) (f a0) := by
        simpa [Real.norm_eq_abs, dist_eq_norm] using lp.norm_apply_le_norm ENNReal.top_ne_zero (f a - f a0) i
      have h2 : dist (f a) (f a0) ≤ dist a.1 a0.1 := by
        have := hf.dist_le_mul a a0
        rw [NNReal.coe_one, one_mul, Subtype.dist_eq] at this
        exact this
      have h3 : dist a.1 a0.1 ≤ dist a.1 b + dist b a0.1 := dist_triangle a.1 b a0.1
      rw [dist_comm b a0.1] at h3
      have h4 := (abs_le.mp h1).2
      linarith
    let rawG : B → I → ℝ := fun b i => ⨆ a : A, ((f a) i - dist a.1 b)
    have hmem : ∀ b : B, Memℓp (rawG b) ⊤ := by
      intro b
      rw [memℓp_infty_iff]
      refine ⟨‖f a0‖ + dist a0.1 b, ?_⟩
      rintro _ ⟨i, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs, abs_le]
      have ha0 : |(f a0) i| ≤ ‖f a0‖ := by
        simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (f a0) i
      have ha0' := abs_le.mp ha0
      constructor
      · have hlow : (f a0) i - dist a0.1 b ≤ rawG b i := le_ciSup (hbdd b i) a0
        linarith
      · apply ciSup_le
        intro a
        have h1 : |(f a) i - (f a0) i| ≤ dist (f a) (f a0) := by
          simpa [Real.norm_eq_abs, dist_eq_norm] using lp.norm_apply_le_norm ENNReal.top_ne_zero (f a - f a0) i
        have h2 : dist (f a) (f a0) ≤ dist a.1 a0.1 := by
          have := hf.dist_le_mul a a0
          rw [NNReal.coe_one, one_mul, Subtype.dist_eq] at this
          exact this
        have h3 : dist a.1 a0.1 ≤ dist a.1 b + dist b a0.1 := dist_triangle a.1 b a0.1
        rw [dist_comm b a0.1] at h3
        linarith [(abs_le.mp h1).2]
    let g : B → lp (fun _ : I => ℝ) ⊤ := fun b => ⟨rawG b, hmem b⟩
    refine ⟨g, ?_, ?_⟩
    · rw [lipschitzWith_iff_dist_le_mul]
      intro b b'
      rw [NNReal.coe_one, one_mul, dist_eq_norm]
      apply lp.norm_le_of_forall_le dist_nonneg
      intro i
      rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, abs_le]
      have haux : ∀ u v : B, rawG u i - rawG v i ≤ dist u v := by
        intro u v
        have hle : rawG u i ≤ rawG v i + dist u v := by
          apply ciSup_le
          intro a
          have h1 : (f a) i - dist a.1 v ≤ rawG v i := le_ciSup (hbdd v i) a
          have h2 : dist a.1 v ≤ dist a.1 u + dist u v := dist_triangle a.1 u v
          linarith
        linarith
      constructor
      · have := haux b' b; rw [dist_comm] at this; linarith
      · exact haux b b'
    · intro a
      ext i
      apply le_antisymm
      · apply ciSup_le
        intro a'
        have h1 : |(f a') i - (f a) i| ≤ dist (f a') (f a) := by
          simpa [Real.norm_eq_abs, dist_eq_norm] using lp.norm_apply_le_norm ENNReal.top_ne_zero (f a' - f a) i
        have h2 : dist (f a') (f a) ≤ dist a'.1 a.1 := by
          have := hf.dist_le_mul a' a
          rw [NNReal.coe_one, one_mul, Subtype.dist_eq] at this
          exact this
        linarith [(abs_le.mp h1).2]
      · simpa [dist_self] using le_ciSup (hbdd a.1 i) a
  · refine ⟨fun _ => 0, (LipschitzWith.const 0).weaken zero_le_one, ?_⟩
    intro a
    exact (hA ⟨a.1, a.2⟩).elim

theorem prove_claim_3 : claim_3 := by
  intro X _
  constructor
  · intro hX Y _ i hi
    obtain ⟨g, hgLip, hgExt⟩ := isbell_extend_isometry i hi X hX id LipschitzWith.id
    let r : Y → Set.range i := fun y => ⟨i (g y), ⟨g y, rfl⟩⟩
    refine ⟨r, ?_, ?_⟩
    · rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      rw [NNReal.coe_one, one_mul]
      calc dist (r a) (r b) = dist (i (g a)) (i (g b)) := rfl
        _ = dist (g a) (g b) := hi.dist_eq _ _
        _ ≤ dist a b := by simpa using hgLip.dist_le_mul a b
    · intro x
      simp [r, hgExt x]
  · intro hRet
    have hne : Nonempty X := by
      by_contra h
      haveI : IsEmpty X := not_nonempty_iff.mp h
      obtain ⟨r, _, _⟩ := hRet PUnit (fun x => isEmptyElim x)
        (isometry_iff_dist_eq.mpr (fun x => isEmptyElim x))
      obtain ⟨x, _⟩ := (r PUnit.unit).2
      exact isEmptyElim x
    obtain ⟨z⟩ := hne
    let k : X → lp (fun _ : X => ℝ) ⊤ := fun x =>
      ⟨fun w => dist x w - dist z w, by
        change Memℓp (fun w => dist x w - dist z w) ⊤
        rw [memℓp_infty_iff]
        refine ⟨dist x z, ?_⟩
        rintro _ ⟨w, rfl⟩
        dsimp only
        rw [Real.norm_eq_abs]
        exact abs_dist_sub_le x z w⟩
    have hkIso : Isometry k := by
      rw [isometry_iff_dist_eq]
      intro x y
      rw [dist_eq_norm]
      apply le_antisymm
      · apply lp.norm_le_of_forall_le dist_nonneg
        intro w
        simp only [lp.coeFn_sub, Pi.sub_apply, k, Real.norm_eq_abs]
        have heq : dist x w - dist z w - (dist y w - dist z w) = dist x w - dist y w := by ring
        rw [heq]
        exact abs_dist_sub_le x y w
      · have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero (k x - k y) y
        simp only [lp.coeFn_sub, Pi.sub_apply, k, dist_self, sub_sub_sub_cancel_right,
          sub_zero, Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at h1
        exact h1
    obtain ⟨r, hrLip, hrRet⟩ := hRet (lp (fun _ : X => ℝ) ⊤) k hkIso
    choose kinv hkinv using (fun y : Set.range k => y.2)
    have hkinv_eq : ∀ x : X, kinv (r (k x)) = x := fun x => hkIso.injective (by
      rw [hkinv (r (k x)), hrRet x])
    intro B _ A f hf
    obtain ⟨G, hGLip, hGExt⟩ := lpTop_isInjective B A (k ∘ f) (by simpa using hkIso.lipschitzWith.comp hf)
    let g : B → X := fun b => kinv (r (G b))
    refine ⟨g, ?_, ?_⟩
    · rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      rw [NNReal.coe_one, one_mul]
      calc dist (kinv (r (G a))) (kinv (r (G b)))
          = dist (k (kinv (r (G a)))) (k (kinv (r (G b)))) := (hkIso.dist_eq _ _).symm
        _ = dist (r (G a)) (r (G b)) := by rw [hkinv, hkinv]; rfl
        _ ≤ dist (G a) (G b) := by simpa using hrLip.dist_le_mul _ _
        _ ≤ dist a b := by simpa using hGLip.dist_le_mul a b
    · intro a
      simp only [g, hGExt a, Function.comp_apply, hkinv_eq]

/-!
Claim 4 (Proposition 2.3)
-/
def claim_4 : Prop :=
  ∀ (X : Type) [MetricSpace X], IsInjectiveMetric X ↔ IsHyperconvex X

theorem prove_claim_4 : claim_4 := by
  intro X _
  constructor
  · intro hX I x r hr
    by_cases hI : IsEmpty I
    · obtain ⟨y⟩ := injective_nonempty hX
      exact ⟨y, fun i => isEmptyElim i⟩
    · haveI : Nonempty I := not_isEmpty_iff.mp hI
      have hr0 : ∀ i : I, 0 ≤ r i := fun i => by
        have := hr i i; rw [dist_self] at this; linarith
      have hbdd : ∀ u : X, BddBelow (Set.range (fun i : I => dist u (x i) + r i)) := by
        intro u
        refine ⟨0, ?_⟩
        rintro _ ⟨i, rfl⟩
        linarith [dist_nonneg (x := u) (y := x i), hr0 i]
      let dStar : X → ℝ := fun u => ⨅ i : I, (dist u (x i) + r i)
      have hdStar_nonneg : ∀ u : X, 0 ≤ dStar u := fun u =>
        le_ciInf (fun i => by linarith [dist_nonneg (x := u) (y := x i), hr0 i])
      by_cases hzero : ∃ u : X, dStar u = 0
      · obtain ⟨u, hu⟩ := hzero
        refine ⟨u, ?_⟩
        intro j
        rw [Metric.mem_closedBall]
        have hle : ∀ i : I, dist u (x j) - r j ≤ dist u (x i) + r i := by
          intro i
          have h1 := dist_triangle u (x i) (x j)
          have h2 := hr i j
          linarith
        have hle' : dist u (x j) - r j ≤ dStar u := le_ciInf hle
        linarith
      · push_neg at hzero
        have hdStar_pos : ∀ u : X, 0 < dStar u := fun u =>
          lt_of_le_of_ne (hdStar_nonneg u) (Ne.symm (hzero u))
        have hdStar_tri1 : ∀ u v : X, dist u v ≤ dStar u + dStar v := by
          intro u v
          have h1 : ∀ i j : I, dist u v ≤ (dist u (x i) + r i) + (dist v (x j) + r j) := by
            intro i j
            have ht1 := dist_triangle u (x i) v
            have ht2 := dist_triangle (x i) (x j) v
            rw [dist_comm (x j) v] at ht2
            have hrij := hr i j
            linarith
          have h2 : ∀ i : I, dist u v - (dist u (x i) + r i) ≤ dStar v := fun i =>
            le_ciInf (fun j => by linarith [h1 i j])
          have h3 : dist u v - dStar v ≤ dStar u := le_ciInf (fun i => by linarith [h2 i])
          linarith
        have hdStar_tri2 : ∀ u v : X, dStar u ≤ dist u v + dStar v := by
          intro u v
          have hle : dStar u - dist u v ≤ dStar v := by
            apply le_ciInf
            intro i
            have h1 : dStar u ≤ dist u (x i) + r i := ciInf_le (hbdd u) i
            have h2 := dist_triangle u v (x i)
            linarith
          linarith
        let dOpt : Option X → Option X → ℝ
          | none, none => 0
          | none, some v => dStar v
          | some u, none => dStar u
          | some u, some v => dist u v
        letI : MetricSpace (Option X) :=
          { dist := dOpt
            dist_self := fun a => by cases a <;> simp [dOpt]
            dist_comm := fun a b => by cases a <;> cases b <;> simp [dOpt, dist_comm]
            dist_triangle := fun a b c => by
              cases a with
              | none =>
                cases b with
                | none =>
                  cases c <;> simp [dOpt]
                | some b =>
                  cases c with
                  | none => simp only [dOpt]; linarith [hdStar_nonneg b]
                  | some c => simp only [dOpt]; linarith [hdStar_tri2 c b, dist_comm c b]
              | some a =>
                cases b with
                | none =>
                  cases c with
                  | none => simp [dOpt]
                  | some c => exact hdStar_tri1 a c
                | some b =>
                  cases c with
                  | none => exact hdStar_tri2 a b
                  | some c => exact dist_triangle a b c
            eq_of_dist_eq_zero := fun {a b} hab => by
              cases a <;> cases b
              · rfl
              · exact absurd hab (ne_of_gt (hdStar_pos _))
              · exact absurd hab (ne_of_gt (hdStar_pos _))
              · exact congrArg some (eq_of_dist_eq_zero hab) }
        have hsomeIso : Isometry (some : X → Option X) := by
          rw [isometry_iff_dist_eq]; intro u v; rfl
        obtain ⟨g, hgLip, hgExt⟩ := isbell_extend_isometry (some : X → Option X) hsomeIso X hX id LipschitzWith.id
        refine ⟨g none, ?_⟩
        intro i
        rw [Metric.mem_closedBall]
        calc dist (g none) (x i) = dist (g none) (g (some (x i))) := by rw [hgExt (x i), id_eq]
          _ ≤ dist (none : Option X) (some (x i)) := by simpa using hgLip.dist_le_mul none (some (x i))
          _ = dStar (x i) := rfl
          _ ≤ dist (x i) (x i) + r i := ciInf_le (hbdd (x i)) i
          _ = r i := by rw [dist_self, zero_add]
  · intro hHyp B _ A f hf
    let P : Set (Set B × (B → X)) :=
      { p | A ⊆ p.1 ∧ (∀ a : A, p.2 a.1 = f a) ∧
            ∀ u ∈ p.1, ∀ v ∈ p.1, dist (p.2 u) (p.2 v) ≤ dist u v }
    have hP_nonempty : P.Nonempty := by
      by_cases hA : A.Nonempty
      · obtain ⟨a0, ha0⟩ := hA
        classical
        refine ⟨(A, fun b => if hb : b ∈ A then f ⟨b, hb⟩ else f ⟨a0, ha0⟩),
          subset_rfl, fun a => by simp [a.2], ?_⟩
        intro u hu v hv
        simp only [hu, hv, ↓reduceDIte]
        have := hf.dist_le_mul ⟨u, hu⟩ ⟨v, hv⟩
        rw [NNReal.coe_one, one_mul, Subtype.dist_eq] at this
        exact this
      · obtain ⟨x0, _⟩ := hHyp PEmpty (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
        refine ⟨(A, fun _ => x0), subset_rfl, fun a => (hA ⟨a.1, a.2⟩).elim, ?_⟩
        intro u hu
        exact (hA ⟨u, hu⟩).elim
    letI : Preorder (Set B × (B → X)) :=
      { le := fun p q => p.1 ⊆ q.1 ∧ ∀ u ∈ p.1, p.2 u = q.2 u
        le_refl := fun p => ⟨subset_rfl, fun _ _ => rfl⟩
        le_trans := fun p q r hpq hqr => ⟨subset_trans hpq.1 hqr.1, fun u hu => (hpq.2 u hu).trans (hqr.2 u (hpq.1 hu))⟩ }
    have hchain : ∀ c ⊆ P, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ P, ∀ p ∈ c, p ≤ ub := by
      intro c hc hch p0 hp0c
      classical
      let U : Set B := ⋃ p ∈ c, p.1
      let g : B → X := fun b =>
        if h : ∃ p ∈ c, b ∈ p.1 then h.choose.2 b else p0.2 b
      have hg_eq : ∀ p ∈ c, ∀ u ∈ p.1, g u = p.2 u := by
        intro p hpc u hup
        have hex : ∃ q ∈ c, u ∈ q.1 := ⟨p, hpc, hup⟩
        simp only [g, dif_pos hex]
        have hq := hex.choose_spec
        rcases hch.total hq.1 hpc with hle | hle
        · exact hle.2 u hq.2
        · exact (hle.2 u hup).symm
      refine ⟨(U, g), ?_, ?_⟩
      · refine ⟨subset_trans (hc hp0c).1 (Set.subset_biUnion_of_mem hp0c), ?_, ?_⟩
        · intro a
          have ha0 : a.1 ∈ p0.1 := (hc hp0c).1 a.2
          change g a.1 = f a
          rw [hg_eq p0 hp0c a.1 ha0]
          exact (hc hp0c).2.1 a
        · intro u hu v hv
          rw [Set.mem_iUnion₂] at hu hv
          obtain ⟨p, hpc, hup⟩ := hu
          obtain ⟨q, hqc, hvq⟩ := hv
          change dist (g u) (g v) ≤ dist u v
          rcases hch.total hpc hqc with hle | hle
          · rw [hg_eq q hqc u (hle.1 hup), hg_eq q hqc v hvq]
            exact (hc hqc).2.2 u (hle.1 hup) v hvq
          · rw [hg_eq p hpc u hup, hg_eq p hpc v (hle.1 hvq)]
            exact (hc hpc).2.2 u hup v (hle.1 hvq)
      · intro p hpc
        exact ⟨Set.subset_biUnion_of_mem hpc, fun u hu => (hg_eq p hpc u hu).symm⟩
    obtain ⟨m, _, hmP, hmax⟩ := zorn_le_nonempty₀ P hchain hP_nonempty.some hP_nonempty.some_mem
    have hm_univ : m.1 = Set.univ := by
      by_contra hne
      have hnot : ∃ b : B, b ∉ m.1 := by
        by_contra hall
        push_neg at hall
        exact hne (Set.eq_univ_of_forall hall)
      obtain ⟨b, hb⟩ := hnot
      have hrad : ∀ u v : m.1, dist (m.2 u.1) (m.2 v.1) ≤ dist u.1 b + dist v.1 b := by
        intro u v
        calc dist (m.2 u.1) (m.2 v.1) ≤ dist u.1 v.1 := hmP.2.2 u.1 u.2 v.1 v.2
          _ ≤ dist u.1 b + dist b v.1 := dist_triangle u.1 b v.1
          _ = dist u.1 b + dist v.1 b := by rw [dist_comm b v.1]
      obtain ⟨y, hy⟩ := hHyp m.1 (fun u => m.2 u.1) (fun u => dist u.1 b) hrad
      classical
      let m' : Set B × (B → X) := (insert b m.1, Function.update m.2 b y)
      have hm'P : m' ∈ P := by
        refine ⟨subset_trans hmP.1 (Set.subset_insert b m.1), ?_, ?_⟩
        · intro a
          have hne_ab : a.1 ≠ b := fun heq => hb (heq ▸ hmP.1 a.2)
          simp [m', Function.update_of_ne hne_ab, hmP.2.1 a]
        · intro u hu v hv
          rcases Set.mem_insert_iff.mp hu with rfl | hum <;>
          rcases Set.mem_insert_iff.mp hv with rfl | hvm
          · simp [m']
          · have hne_vb : v ≠ u := fun heq => hb (heq ▸ hvm)
            simp only [m', Function.update_self, Function.update_of_ne hne_vb]
            have h1 := Metric.mem_closedBall.mp (hy ⟨v, hvm⟩)
            rw [dist_comm v u] at h1
            exact h1
          · have hne_ub : u ≠ v := fun heq => hb (heq ▸ hum)
            simp only [m', Function.update_self, Function.update_of_ne hne_ub]
            have h1 := Metric.mem_closedBall.mp (hy ⟨u, hum⟩)
            rw [dist_comm (m.2 u) y]
            exact h1
          · have hne_ub : u ≠ b := fun heq => hb (heq ▸ hum)
            have hne_vb : v ≠ b := fun heq => hb (heq ▸ hvm)
            simp only [m', Function.update_of_ne hne_ub, Function.update_of_ne hne_vb]
            exact hmP.2.2 u hum v hvm
      have hle : m ≤ m' := by
        refine ⟨Set.subset_insert b m.1, ?_⟩
        intro u hum
        have hne_ub : u ≠ b := fun heq => hb (heq ▸ hum)
        simp [m', Function.update_of_ne hne_ub]
      have hback : m' ≤ m := hmax hm'P hle
      exact hb (hback.1 (Set.mem_insert b m.1))
    refine ⟨m.2, ?_, hmP.2.1⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    rw [NNReal.coe_one, one_mul]
    exact hmP.2.2 u (hm_univ ▸ Set.mem_univ u) v (hm_univ ▸ Set.mem_univ v)

/-!
Claim 5 (Proposition 2.4)
-/
def claim_5 : Prop :=
  ∀ (I : Type) [Nonempty I]
    (S₁ : Set (I × ℝ × ℝ)) (S₂ : Set (I × I × ℝ × ℝ × ℝ)),
    (∀ c ∈ S₁, |c.2.1| = 1) →
    (∀ c ∈ S₂, |c.2.2.1| = 1 ∧ |c.2.2.2.1| = 1) →
    let Q : Set (lp (fun _ : I => ℝ) ⊤) :=
      {x | (∀ c ∈ S₁, c.2.1 * x c.1 ≤ c.2.2) ∧
           (∀ c ∈ S₂, c.2.2.1 * x c.1 + c.2.2.2.1 * x c.2.1 ≤ c.2.2.2.2)}
    Q.Nonempty → IsInjectiveMetric Q

lemma real_symm_ext_props {B : Type} [MetricSpace B] {A : Set B} [Nonempty A]
    (f : A → ℝ) (hf : LipschitzWith 1 f) :
    let u : B → ℝ := fun b => ⨆ a : A, (f a - dist a.1 b)
    let v : B → ℝ := fun b => ⨅ a : A, (f a + dist a.1 b)
    let g : B → ℝ := fun b => max 0 (u b) + min 0 (v b)
    LipschitzWith 1 g ∧ (∀ a : A, g a.1 = f a) ∧
    (∀ b : B, u b ≤ v b) ∧
    (∀ b : B, 0 < g b → g b = u b) ∧
    (∀ b : B, g b < 0 → g b = v b) ∧
    (∀ b : B, g b ≤ max 0 (u b)) ∧
    (∀ b : B, min 0 (v b) ≤ g b) := by
  obtain ⟨a0⟩ := ‹Nonempty A›
  have hbddU : ∀ b : B, BddAbove (Set.range (fun a : A => f a - dist a.1 b)) := by
    intro b
    refine ⟨f a0 + dist a0.1 b, ?_⟩
    rintro _ ⟨a, rfl⟩
    have h0 := hf.dist_le_mul a a0
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq] at h0
    have h1 := (abs_le.mp h0).2
    have h2 : dist a.1 a0.1 ≤ dist a.1 b + dist b a0.1 := dist_triangle a.1 b a0.1
    rw [dist_comm b a0.1] at h2
    linarith
  have hbddV : ∀ b : B, BddBelow (Set.range (fun a : A => f a + dist a.1 b)) := by
    intro b
    refine ⟨f a0 - dist a0.1 b, ?_⟩
    rintro _ ⟨a, rfl⟩
    have h0 := hf.dist_le_mul a0 a
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq] at h0
    have h1 := (abs_le.mp h0).2
    have h2 : dist a0.1 a.1 ≤ dist a0.1 b + dist b a.1 := dist_triangle a0.1 b a.1
    rw [dist_comm b a.1] at h2
    linarith
  let u : B → ℝ := fun b => ⨆ a : A, (f a - dist a.1 b)
  let v : B → ℝ := fun b => ⨅ a : A, (f a + dist a.1 b)
  let g : B → ℝ := fun b => max 0 (u b) + min 0 (v b)
  have huv : ∀ b : B, u b ≤ v b := by
    intro b
    apply ciSup_le
    intro a
    apply le_ciInf
    intro a'
    have h0 := hf.dist_le_mul a a'
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq] at h0
    have h1 := (abs_le.mp h0).2
    have h2 : dist a.1 a'.1 ≤ dist a.1 b + dist b a'.1 := dist_triangle a.1 b a'.1
    rw [dist_comm b a'.1] at h2
    linarith
  have huLip : ∀ b b' : B, |u b - u b'| ≤ dist b b' := by
    intro b b'
    rw [abs_le]
    have haux : ∀ x y : B, u x - u y ≤ dist x y := by
      intro x y
      have hle : u x ≤ u y + dist x y := by
        apply ciSup_le
        intro a
        have h1 : f a - dist a.1 y ≤ u y := le_ciSup (hbddU y) a
        have h2 : dist a.1 y ≤ dist a.1 x + dist x y := dist_triangle a.1 x y
        linarith
      linarith
    exact ⟨by have := haux b' b; rw [dist_comm] at this; linarith, haux b b'⟩
  have hvLip : ∀ b b' : B, |v b - v b'| ≤ dist b b' := by
    intro b b'
    rw [abs_le]
    have haux : ∀ x y : B, v x - v y ≤ dist x y := by
      intro x y
      have hle : v x - dist x y ≤ v y := by
        apply le_ciInf
        intro a
        have h1 : v x ≤ f a + dist a.1 x := ciInf_le (hbddV x) a
        have h2 : dist a.1 x ≤ dist a.1 y + dist y x := dist_triangle a.1 y x
        rw [dist_comm y x] at h2
        linarith
      linarith
    exact ⟨by have := haux b' b; rw [dist_comm] at this; linarith, haux b b'⟩
  have hg_pos : ∀ b : B, 0 < g b → g b = u b := by
    intro b hpos
    have h1 := huv b
    dsimp only [g] at hpos ⊢
    by_cases hv0 : 0 ≤ v b
    · rw [min_eq_left hv0, add_zero] at hpos ⊢
      exact max_eq_right (by by_contra h; push_neg at h; rw [max_eq_left (le_of_lt h)] at hpos; linarith)
    · push_neg at hv0
      have hu0 : u b ≤ 0 := by linarith
      rw [max_eq_left hu0, zero_add, min_eq_right (le_of_lt hv0)] at hpos
      linarith
  have hg_neg : ∀ b : B, g b < 0 → g b = v b := by
    intro b hneg
    have h1 := huv b
    dsimp only [g] at hneg ⊢
    by_cases hu0 : u b ≤ 0
    · rw [max_eq_left hu0, zero_add] at hneg ⊢
      exact min_eq_right (by by_contra h; push_neg at h; rw [min_eq_left (le_of_lt h)] at hneg; linarith)
    · push_neg at hu0
      have hv0 : 0 ≤ v b := by linarith
      rw [max_eq_right (le_of_lt hu0), min_eq_left hv0, add_zero] at hneg
      linarith
  have hgLip : LipschitzWith 1 g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro b b'
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
    have haux : ∀ x y : B, g x - g y ≤ dist x y := by
      intro x y
      have h1 := (abs_le.mp (huLip x y)).2
      have h2 := (abs_le.mp (hvLip x y)).2
      have hx := huv x
      have hy := huv y
      have hd : 0 ≤ dist x y := dist_nonneg
      dsimp only [g]
      rcases le_total 0 (u x) with hux | hux <;>
      rcases le_total (v x) 0 with hvx | hvx <;>
      rcases le_total 0 (u y) with huy | huy <;>
      rcases le_total (v y) 0 with hvy | hvy
      all_goals
        simp only [max_eq_right, max_eq_left, min_eq_right, min_eq_left, *]
        try linarith
    exact ⟨by have := haux b' b; rw [dist_comm] at this; linarith, haux b b'⟩
  have hgExt : ∀ a : A, g a.1 = f a := by
    intro a
    have hua : u a.1 = f a := by
      apply le_antisymm
      · apply ciSup_le
        intro a'
        have h0 := hf.dist_le_mul a' a
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq] at h0
        have h1 := (abs_le.mp h0).2
        linarith
      · simpa [dist_self] using le_ciSup (hbddU a.1) a
    have hva : v a.1 = f a := by
      apply le_antisymm
      · simpa [dist_self] using ciInf_le (hbddV a.1) a
      · apply le_ciInf
        intro a'
        have h0 := hf.dist_le_mul a a'
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq] at h0
        have h1 := (abs_le.mp h0).2
        rw [dist_comm a.1 a'.1] at h1
        linarith
    dsimp only [g]
    rw [hua, hva]
    rcases le_total 0 (f a) with h | h
    · rw [max_eq_right h, min_eq_left h, add_zero]
    · rw [max_eq_left h, min_eq_right h, zero_add]
  refine ⟨hgLip, hgExt, huv, hg_pos, hg_neg, ?_, ?_⟩
  · intro b; dsimp only [g]; linarith [min_le_left 0 (v b)]
  · intro b; dsimp only [g]; linarith [le_max_left 0 (u b)]

theorem prove_claim_5 : claim_5 := by
  intro I _ S₁ S₂ hS₁ hS₂ Q hQne
  obtain ⟨x0, hx0Q⟩ := hQne
  intro B _ A f hf
  by_cases hA : A.Nonempty
  · haveI : Nonempty A := hA.to_subtype
    obtain ⟨a0⟩ := ‹Nonempty A›
    -- Shift by -x0 so 0 is in shifted Q
    let fShift : A → lp (fun _ : I => ℝ) ⊤ := fun a => (f a).1 - x0
    have hfShift : LipschitzWith 1 fShift := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      rw [NNReal.coe_one, one_mul]
      change dist ((f a).1 - x0) ((f b).1 - x0) ≤ dist a b
      rw [dist_sub_right]
      have := hf.dist_le_mul a b
      rw [NNReal.coe_one, one_mul] at this
      exact this
    have hcompLip : ∀ i : I, LipschitzWith 1 (fun a : A => fShift a i) := by
      intro i
      rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      calc |fShift a i - fShift b i| ≤ dist (fShift a) (fShift b) := by
            simpa [Real.norm_eq_abs, dist_eq_norm] using
              lp.norm_apply_le_norm ENNReal.top_ne_zero (fShift a - fShift b) i
        _ ≤ dist a b := by simpa using hfShift.dist_le_mul a b
    let u : I → B → ℝ := fun i b => ⨆ a : A, (fShift a i - dist a.1 b)
    let v : I → B → ℝ := fun i b => ⨅ a : A, (fShift a i + dist a.1 b)
    let phi : B → I → ℝ := fun b i => max 0 (u i b) + min 0 (v i b)
    have hphi_props : ∀ i : I,
        LipschitzWith 1 (fun b => phi b i) ∧ (∀ a : A, phi a.1 i = fShift a i) ∧
        (∀ b : B, u i b ≤ v i b) ∧
        (∀ b : B, 0 < phi b i → phi b i = u i b) ∧
        (∀ b : B, phi b i < 0 → phi b i = v i b) ∧
        (∀ b : B, phi b i ≤ max 0 (u i b)) ∧
        (∀ b : B, min 0 (v i b) ≤ phi b i) := fun i =>
      real_symm_ext_props (fun a => fShift a i) (hcompLip i)
    -- Reflection equivariance and sum inequality for signed components
    have hbddU : ∀ (i : I) (b : B), BddAbove (Set.range (fun a : A => fShift a i - dist a.1 b)) := by
      intro i b
      refine ⟨fShift a0 i + dist a0.1 b, ?_⟩
      rintro _ ⟨a, rfl⟩
      have h0 := (hcompLip i).dist_le_mul a a0
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq] at h0
      have h1 := (abs_le.mp h0).2
      have h2 := dist_triangle a.1 b a0.1
      rw [dist_comm b a0.1] at h2
      linarith
    have hbddV : ∀ (i : I) (b : B), BddBelow (Set.range (fun a : A => fShift a i + dist a.1 b)) := by
      intro i b
      refine ⟨fShift a0 i - dist a0.1 b, ?_⟩
      rintro _ ⟨a, rfl⟩
      have h0 := (hcompLip i).dist_le_mul a0 a
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq] at h0
      have h1 := (abs_le.mp h0).2
      have h2 := dist_triangle a0.1 b a.1
      rw [dist_comm b a.1] at h2
      linarith
    have hsum_bound : ∀ (i j : I) (σ τ C : ℝ), |σ| = 1 → |τ| = 1 → 0 ≤ C →
        (∀ a : A, σ * fShift a i + τ * fShift a j ≤ C) →
        ∀ b : B, σ * phi b i + τ * phi b j ≤ C := by
      intro i j σ τ C hσ hτ hC hfa b
      -- Helper for signed u_σ(i, b) and v_σ(i, b):
      let fS : A → ℝ := fun a => σ * fShift a i
      let fT : A → ℝ := fun a => τ * fShift a j
      have hσ_cases : σ = 1 ∨ σ = -1 := abs_eq (by norm_num) |>.mp hσ
      have hτ_cases : τ = 1 ∨ τ = -1 := abs_eq (by norm_num) |>.mp hτ
      have hLipS : LipschitzWith 1 fS := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro a a'
        rw [NNReal.coe_one, one_mul, Real.dist_eq]
        have : |σ * fShift a i - σ * fShift a' i| = |fShift a i - fShift a' i| := by
          rw [← mul_sub, abs_mul, hσ, one_mul]
        rw [this]
        simpa [Real.dist_eq] using (hcompLip i).dist_le_mul a a'
      have hLipT : LipschitzWith 1 fT := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro a a'
        rw [NNReal.coe_one, one_mul, Real.dist_eq]
        have : |τ * fShift a j - τ * fShift a' j| = |fShift a j - fShift a' j| := by
          rw [← mul_sub, abs_mul, hτ, one_mul]
        rw [this]
        simpa [Real.dist_eq] using (hcompLip j).dist_le_mul a a'
      let uS : B → ℝ := fun x => ⨆ a : A, (fS a - dist a.1 x)
      let vS : B → ℝ := fun x => ⨅ a : A, (fS a + dist a.1 x)
      let uT : B → ℝ := fun x => ⨆ a : A, (fT a - dist a.1 x)
      let vT : B → ℝ := fun x => ⨅ a : A, (fT a + dist a.1 x)
      let gS : B → ℝ := fun x => max 0 (uS x) + min 0 (vS x)
      let gT : B → ℝ := fun x => max 0 (uT x) + min 0 (vT x)
      have hS_eq : σ * phi b i = gS b := by
        rcases hσ_cases with rfl | rfl
        · simp [gS, uS, vS, fS, phi, u, v]
        · have hu_neg : uS b = -v i b := by
            have h1 : (fun a : A => fS a - dist a.1 b) = fun a : A => -(fShift a i + dist a.1 b) := by
              funext a; simp only [fS]; ring
            simp only [uS, h1, v]
            exact real_iSup_neg _ (hbddV i b)
          have hv_neg : vS b = -u i b := by
            have h1 : (fun a : A => fS a + dist a.1 b) = fun a : A => -(fShift a i - dist a.1 b) := by
              funext a; simp only [fS]; ring
            simp only [vS, h1, u]
            exact real_iInf_neg _ (hbddU i b)
          simp only [gS, hu_neg, hv_neg, phi]
          calc -1 * (max 0 (u i b) + min 0 (v i b))
              = -max 0 (u i b) + -min 0 (v i b) := by ring
            _ = min (-0) (-u i b) + max (-0) (-v i b) := by rw [neg_max_eq, neg_min_eq]
            _ = max 0 (-v i b) + min 0 (-u i b) := by rw [neg_zero, add_comm]
      have hT_eq : τ * phi b j = gT b := by
        rcases hτ_cases with rfl | rfl
        · simp [gT, uT, vT, fT, phi, u, v]
        · have hu_neg : uT b = -v j b := by
            have h1 : (fun a : A => fT a - dist a.1 b) = fun a : A => -(fShift a j + dist a.1 b) := by
              funext a; simp only [fT]; ring
            simp only [uT, h1, v]
            exact real_iSup_neg _ (hbddV j b)
          have hv_neg : vT b = -u j b := by
            have h1 : (fun a : A => fT a + dist a.1 b) = fun a : A => -(fShift a j - dist a.1 b) := by
              funext a; simp only [fT]; ring
            simp only [vT, h1, u]
            exact real_iInf_neg _ (hbddU j b)
          simp only [gT, hu_neg, hv_neg, phi]
          calc -1 * (max 0 (u j b) + min 0 (v j b))
              = -max 0 (u j b) + -min 0 (v j b) := by ring
            _ = min (-0) (-u j b) + max (-0) (-v j b) := by rw [neg_max_eq, neg_min_eq]
            _ = max 0 (-v j b) + min 0 (-u j b) := by rw [neg_zero, add_comm]
      rw [hS_eq, hT_eq]
      have hpS := real_symm_ext_props fS hLipS
      have hpT := real_symm_ext_props fT hLipT
      -- Now apply the 3-case argument from Proposition 2.4!
      have hcase : ∀ (f1 f2 : A → ℝ) (hf1 : LipschitzWith 1 f1) (hf2 : LipschitzWith 1 f2),
          (∀ a : A, f1 a + f2 a ≤ C) →
          let u1 := ⨆ a : A, (f1 a - dist a.1 b)
          let v1 := ⨅ a : A, (f1 a + dist a.1 b)
          let u2 := ⨆ a : A, (f2 a - dist a.1 b)
          let v2 := ⨅ a : A, (f2 a + dist a.1 b)
          let g1 := max 0 u1 + min 0 v1
          let g2 := max 0 u2 + min 0 v2
          g2 ≤ g1 → g1 + g2 ≤ C := by
        intro f1 f2 hf1 hf2 hf12 u1 v1 u2 v2 g1 g2 hge
        have hp1 := real_symm_ext_props f1 hf1
        have hp2 := real_symm_ext_props f2 hf2
        by_cases h2pos : 0 < g2
        · have hg1 : g1 = u1 := hp1.2.2.2.1 b (lt_of_lt_of_le h2pos hge)
          have hg2 : g2 = u2 := hp2.2.2.2.1 b h2pos
          rw [hg1, hg2]
          have hstep1 : ∀ a : A, (f1 a - dist a.1 b) + u2 ≤ C := by
            intro a
            have : u2 ≤ C - (f1 a - dist a.1 b) := by
              apply ciSup_le
              intro a'
              have h0 := hf2.dist_le_mul a' a
              rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq] at h0
              have hlip := (abs_le.mp h0).2
              have htri := dist_triangle a'.1 b a.1
              rw [dist_comm b a.1] at htri
              linarith [hf12 a]
            linarith
          have : u1 ≤ C - u2 := ciSup_le (fun a => by linarith [hstep1 a])
          linarith
        · push_neg at h2pos
          by_cases h1pos : 0 < g1
          · have hg1 : g1 = u1 := hp1.2.2.2.1 b h1pos
            have hg2 : g2 ≤ v2 := by
              by_cases h2neg : g2 < 0
              · exact le_of_eq (hp2.2.2.2.2.1 b h2neg)
              · push_neg at h2neg
                have h2zero : g2 = 0 := le_antisymm h2pos h2neg
                have hv2_nonneg : 0 ≤ v2 := by
                  by_contra hlt; push_neg at hlt
                  have hu2_le : u2 ≤ 0 := le_trans (hp2.2.2.1 b) (le_of_lt hlt)
                  have : g2 = v2 := by simp [g2, max_eq_left hu2_le, min_eq_right (le_of_lt hlt)]
                  linarith
                linarith
            have hu1v2 : u1 + v2 ≤ C := by
              have : u1 ≤ C - v2 := by
                apply ciSup_le
                intro a
                have hv2_le : v2 ≤ f2 a + dist a.1 b := by
                  apply ciInf_le
                  refine ⟨f2 a0 - dist a0.1 b, ?_⟩
                  rintro _ ⟨a', rfl⟩
                  have h0 := hf2.dist_le_mul a0 a'
                  rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq] at h0
                  have h1 := (abs_le.mp h0).2
                  have h2 := dist_triangle a0.1 b a'.1
                  rw [dist_comm b a'.1] at h2
                  linarith
                linarith [hf12 a]
              linarith
            linarith
          · push_neg at h1pos
            linarith
      rcases le_total (gT b) (gS b) with h | h
      · exact hcase fS fT hLipS hLipT hfa h
      · rw [add_comm]
        exact hcase fT fS hLipT hLipS (fun a => by rw [add_comm]; exact hfa a) h
    have hphi_mem : ∀ b : B, Memℓp (phi b) ⊤ := by
      intro b
      rw [memℓp_infty_iff]
      refine ⟨‖fShift a0‖ + dist a0.1 b, ?_⟩
      rintro _ ⟨i, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs]
      have h1 : |phi b i - phi a0.1 i| ≤ dist b a0.1 := by
        simpa [Real.dist_eq] using (hphi_props i).1.dist_le_mul b a0.1
      rw [(hphi_props i).2.1 a0, dist_comm b a0.1] at h1
      have h2 : |fShift a0 i| ≤ ‖fShift a0‖ := by
        simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (fShift a0) i
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    let Gshift : B → lp (fun _ : I => ℝ) ⊤ := fun b => ⟨phi b, hphi_mem b⟩
    have hG_in_Q : ∀ b : B, Gshift b + x0 ∈ Q := by
      intro b
      constructor
      · intro c hc
        have hσ := hS₁ c hc
        have hC : 0 ≤ 2 * (c.2.2 - c.2.1 * x0 c.1) := by linarith [hx0Q.1 c hc]
        have hfa : ∀ a : A, c.2.1 * fShift a c.1 + c.2.1 * fShift a c.1 ≤ 2 * (c.2.2 - c.2.1 * x0 c.1) := by
          intro a
          have haQ := (f a).2.1 c hc
          simp only [fShift, lp.coeFn_sub, Pi.sub_apply]
          linarith
        have hb := hsum_bound c.1 c.1 c.2.1 c.2.1 (2 * (c.2.2 - c.2.1 * x0 c.1)) hσ hσ hC hfa b
        simp only [Gshift, lp.coeFn_add, Pi.add_apply]
        linarith
      · intro c hc
        have ⟨hσ, hτ⟩ := hS₂ c hc
        have hC : 0 ≤ c.2.2.2.2 - c.2.2.1 * x0 c.1 - c.2.2.2.1 * x0 c.2.1 := by linarith [hx0Q.2 c hc]
        have hfa : ∀ a : A, c.2.2.1 * fShift a c.1 + c.2.2.2.1 * fShift a c.2.1 ≤
            c.2.2.2.2 - c.2.2.1 * x0 c.1 - c.2.2.2.1 * x0 c.2.1 := by
          intro a
          have haQ := (f a).2.2 c hc
          simp only [fShift, lp.coeFn_sub, Pi.sub_apply]
          linarith
        have hb := hsum_bound c.1 c.2.1 c.2.2.1 c.2.2.2.1 _ hσ hτ hC hfa b
        simp only [Gshift, lp.coeFn_add, Pi.add_apply]
        linarith
    let G : B → Q := fun b => ⟨Gshift b + x0, hG_in_Q b⟩
    refine ⟨G, ?_, ?_⟩
    · rw [lipschitzWith_iff_dist_le_mul]
      intro b b'
      rw [NNReal.coe_one, one_mul]
      change dist (Gshift b + x0) (Gshift b' + x0) ≤ dist b b'
      rw [dist_add_right, dist_eq_norm]
      apply lp.norm_le_of_forall_le dist_nonneg
      intro i
      have h1 := (hphi_props i).1.dist_le_mul b b'
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
      change |phi b i - phi b' i| ≤ dist b b'
      exact h1
    · intro a
      apply Subtype.ext
      ext i
      simp only [G, Gshift, lp.coeFn_add, Pi.add_apply]
      rw [(hphi_props i).2.1 a]
      simp [fShift]
  · refine ⟨fun _ => ⟨x0, hx0Q⟩, (LipschitzWith.const (⟨x0, hx0Q⟩ : Q)).weaken zero_le_one, ?_⟩
    intro a
    exact (hA ⟨a.1, a.2⟩).elim

/-!
Claim 1 (Proposition 1.2)
-/
def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X], IsInjectiveMetric X →
    ∀ (Λ : Subgroup (X ≃ᵢ X)),
      (∀ x : X, Bornology.IsBounded {y : X | ∃ L ∈ Λ, L x = y}) →
      Nonempty {x : X // ∀ L ∈ Λ, L x = x} ∧
      IsInjectiveMetric {x : X // ∀ L ∈ Λ, L x = x} ∧
      ContractibleSpace {x : X // ∀ L ∈ Λ, L x = x}

lemma injective_contractible {Y : Type} [MetricSpace Y] (hY : IsInjectiveMetric Y) :
    ContractibleSpace Y := by
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨z⟩ := injective_nonempty hY
  let k : Y → lp (fun _ : Y => ℝ) ⊤ := fun y =>
    ⟨fun w => dist y w - dist z w, by
      change Memℓp (fun w => dist y w - dist z w) ⊤
      rw [memℓp_infty_iff]
      refine ⟨dist y z, ?_⟩
      rintro _ ⟨w, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs]
      exact abs_dist_sub_le y z w⟩
  have hkIso : Isometry k := by
    rw [isometry_iff_dist_eq]
    intro x y
    rw [dist_eq_norm]
    apply le_antisymm
    · apply lp.norm_le_of_forall_le dist_nonneg
      intro w
      simp only [lp.coeFn_sub, Pi.sub_apply, k, Real.norm_eq_abs]
      have heq : dist x w - dist z w - (dist y w - dist z w) = dist x w - dist y w := by ring
      rw [heq]
      exact abs_dist_sub_le x y w
    · have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero (k x - k y) y
      simp only [lp.coeFn_sub, Pi.sub_apply, k, dist_self, sub_sub_sub_cancel_right,
        sub_zero, Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at h1
      exact h1
  have hkz : k z = 0 := by ext w; simp [k]
  obtain ⟨π, hπLip, hπExt⟩ := isbell_extend_isometry k hkIso Y hY id LipschitzWith.id
  refine ⟨z, ⟨⟨⟨fun p : unitInterval × Y => π ((1 - (p.1 : ℝ)) • k p.2), ?_⟩, ?_, ?_⟩⟩⟩
  · have h1 : Continuous (fun p : unitInterval × Y => 1 - (p.1 : ℝ)) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous (fun p : unitInterval × Y => k p.2) :=
      hkIso.continuous.comp continuous_snd
    exact hπLip.continuous.comp (h1.smul h2)
  · intro y
    simp [hπExt y]
  · intro y
    simp [← hkz, hπExt z]

lemma exists_fixed_point_of_bounded_orbits {X : Type} [MetricSpace X]
    (hX : IsInjectiveMetric X) (Λ : Subgroup (X ≃ᵢ X))
    (hbdd : ∀ x : X, Bornology.IsBounded {y : X | ∃ L ∈ Λ, L x = y}) :
    ∃ z : X, ∀ L ∈ Λ, L z = z := by
  haveI : Nonempty X := injective_nonempty hX
  -- Orbit-invariant extremal function via Zorn's Lemma on Delta(Λ\X, D)
  have hbddPair : ∀ x y : X, BddAbove (Set.range (fun L : Λ => dist x (L.1 y))) := by
    intro x y
    obtain ⟨C, hC⟩ := (hbdd y).subset_closedBall x
    refine ⟨C, ?_⟩
    rintro _ ⟨L, rfl⟩
    have hy : L.1 y ∈ Metric.closedBall x C := hC ⟨L.1, L.2, rfl⟩
    rw [Metric.mem_closedBall, dist_comm] at hy
    exact hy
  let D : X → X → ℝ := fun x y => ⨆ L : Λ, dist x (L.1 y)
  have hD_ge : ∀ x y : X, ∀ L ∈ Λ, dist x (L y) ≤ D x y := fun x y L hL =>
    le_ciSup (hbddPair x y) ⟨L, hL⟩
  have hD_ge_self : ∀ x y : X, dist x y ≤ D x y := fun x y => by
    simpa using hD_ge x y 1 Λ.one_mem
  have hD_inv_left : ∀ x y : X, ∀ M ∈ Λ, D (M x) y = D x y := by
    intro x y M hM
    simp only [D]
    let e : Λ ≃ Λ :=
      { toFun := fun L => ⟨M⁻¹ * L.1, Λ.mul_mem (Λ.inv_mem hM) L.2⟩
        invFun := fun L => ⟨M * L.1, Λ.mul_mem hM L.2⟩
        left_inv := fun L => Subtype.ext (by simp)
        right_inv := fun L => Subtype.ext (by simp) }
    rw [← Equiv.iSup_comp (g := fun L : Λ => dist x (L.1 y)) e]
    congr 1; funext L
    calc dist (M x) (L.1 y) = dist (M⁻¹ (M x)) (M⁻¹ (L.1 y)) := (M⁻¹.dist_eq _ _).symm
      _ = dist x ((M⁻¹ * L.1) y) := by
          have : M⁻¹ (M x) = x := M.symm_apply_apply x
          rw [this]; rfl
  have hD_inv_right : ∀ x y : X, ∀ M ∈ Λ, D x (M y) = D x y := by
    intro x y M hM
    simp only [D]
    let e : Λ ≃ Λ :=
      { toFun := fun L => ⟨L.1 * M, Λ.mul_mem L.2 hM⟩
        invFun := fun L => ⟨L.1 * M⁻¹, Λ.mul_mem L.2 (Λ.inv_mem hM)⟩
        left_inv := fun L => Subtype.ext (by simp)
        right_inv := fun L => Subtype.ext (by simp) }
    rw [← Equiv.iSup_comp (g := fun L : Λ => dist x (L.1 y)) e]
    rfl
  have hD_comm : ∀ x y : X, D x y = D y x := by
    intro x y
    simp only [D]
    let e : Λ ≃ Λ :=
      { toFun := fun L => ⟨L.1⁻¹, Λ.inv_mem L.2⟩
        invFun := fun L => ⟨L.1⁻¹, Λ.inv_mem L.2⟩
        left_inv := fun L => Subtype.ext (inv_inv L.1)
        right_inv := fun L => Subtype.ext (inv_inv L.1) }
    rw [← Equiv.iSup_comp (g := fun L : Λ => dist y (L.1 x)) e]
    congr 1; funext L
    calc dist x (L.1 y) = dist (L.1⁻¹ x) (L.1⁻¹ (L.1 y)) := (L.1⁻¹.dist_eq _ _).symm
      _ = dist (L.1⁻¹ x) y := by
          have : L.1⁻¹ (L.1 y) = y := L.1.symm_apply_apply y
          rw [this]
      _ = dist y (L.1⁻¹ x) := dist_comm _ _
  have hD_tri : ∀ x y z : X, D x z ≤ D x y + D y z := by
    intro x y z
    apply ciSup_le
    intro L
    calc dist x (L.1 z) ≤ dist x y + dist y (L.1 z) := dist_triangle x y (L.1 z)
      _ ≤ D x y + D y z := add_le_add (hD_ge_self x y) (hD_ge y z L.1 L.2)
  -- Set of Λ-invariant functions G with G(x) + G(y) >= D(x, y)
  let InvD : Set (X → ℝ) :=
    {G | (∀ x : X, ∀ L ∈ Λ, G (L x) = G x) ∧ ∀ x y : X, D x y ≤ G x + G y}
  obtain ⟨z0⟩ := ‹Nonempty X›
  have hG0 : (fun x => D x z0) ∈ InvD :=
    ⟨fun x L hL => hD_inv_left x z0 L hL, fun x y => by
      calc D x y ≤ D x z0 + D z0 y := hD_tri x z0 y
        _ = D x z0 + D y z0 := by rw [hD_comm z0 y]⟩
  have hchain : ∀ c ⊆ InvD, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ lb ∈ InvD, ∀ g ∈ c, lb ≤ g := by
    intro c hc hch g0 hg0c
    have hbddC : ∀ x : X, BddBelow (Set.range (fun g : c => g.1 x)) := by
      intro x
      refine ⟨0, ?_⟩
      rintro _ ⟨g, rfl⟩
      have h1 := (hc g.2).2 x x
      have h2 : 0 ≤ D x x := le_trans dist_nonneg (hD_ge_self x x)
      linarith
    let lb : X → ℝ := fun x => ⨅ g : c, g.1 x
    have hlb_le : ∀ g ∈ c, lb ≤ g := fun g hg x => ciInf_le (hbddC x) ⟨g, hg⟩
    refine ⟨lb, ⟨?_, ?_⟩, hlb_le⟩
    · intro x L hL
      simp only [lb]
      congr 1; funext g
      exact (hc g.2).1 x L hL
    · intro x y
      have : Nonempty c := ⟨⟨g0, hg0c⟩⟩
      have hle1 : ∀ g : c, D x y - g.1 x ≤ lb y := by
        intro g
        apply le_ciInf
        intro g'
        rcases hch.total g.2 g'.2 with h1 | h1
        · have hD := (hc g'.2).2 x y
          linarith [h1 x]
        · have hD := (hc g.2).2 x y
          linarith [h1 y]
      have hle2 : D x y - lb y ≤ lb x := le_ciInf (fun g => by linarith [hle1 g])
      linarith
  obtain ⟨F, _, hFInv, hFmin⟩ := zorn_ge_nonempty₀ InvD hchain (fun x => D x z0) hG0
  -- Show F is extremal in E(X)
  have hF_delta : F ∈ DeltaSet X := fun x y => le_trans (hD_ge_self x y) (hFInv.2 x y)
  have hF_ext : F ∈ ExtremalSet X := by
    apply extremal_of_eq_star hF_delta
    intro x
    apply le_antisymm _ (starOp_le hF_delta x)
    by_contra hlt
    push_neg at hlt
    let δ : ℝ := (F x - starOp F x) / 2
    have hδ_def : δ = (F x - starOp F x) / 2 := rfl
    have hδ : 0 < δ := by linarith
    -- Check if inf_y (F x + F y - D x y) > 0
    have hinf_pos : ∀ y : X, D x y + δ ≤ F x + F y := by
      intro y
      have hle : D x y ≤ F x + F y - δ := by
        apply ciSup_le
        intro L
        have h1 : dist x (L.1 y) - F (L.1 y) ≤ starOp F x :=
          le_ciSup (starOp_bddAbove hF_delta x) (L.1 y)
        rw [hFInv.1 y L.1 L.2] at h1
        linarith
      linarith
    -- Decrease F on the entire orbit Λ x by δ/2
    classical
    let F' : X → ℝ := fun w => if ∃ L ∈ Λ, L x = w then F w - δ / 2 else F w
    have hF'Inv : F' ∈ InvD := by
      refine ⟨?_, ?_⟩
      · intro w M hM
        have hiff : (∃ L ∈ Λ, L x = M w) ↔ (∃ L ∈ Λ, L x = w) := by
          constructor
          · rintro ⟨L, hL, hLx⟩
            refine ⟨M⁻¹ * L, Λ.mul_mem (Λ.inv_mem hM) hL, ?_⟩
            change M.symm (L x) = w
            rw [hLx, M.symm_apply_apply]
          · rintro ⟨L, hL, hLx⟩
            refine ⟨M * L, Λ.mul_mem hM hL, ?_⟩
            change M (L x) = M w
            rw [hLx]
        by_cases hw : ∃ L ∈ Λ, L x = w
        · simp only [F', if_pos hw, if_pos (hiff.mpr hw), hFInv.1 w M hM]
        · simp only [F', if_neg hw, if_neg (mt hiff.mp hw), hFInv.1 w M hM]
      · intro a b
        by_cases ha : ∃ L ∈ Λ, L x = a <;> by_cases hb : ∃ L ∈ Λ, L x = b
        · simp only [F', if_pos ha, if_pos hb]
          obtain ⟨La, hLa, rfl⟩ := ha
          obtain ⟨Lb, hLb, rfl⟩ := hb
          rw [hD_inv_left x (Lb x) La hLa, hD_inv_right x x Lb hLb,
              hFInv.1 x La hLa, hFInv.1 x Lb hLb]
          linarith [hinf_pos x]
        · simp only [F', if_pos ha, if_neg hb]
          obtain ⟨La, hLa, rfl⟩ := ha
          rw [hD_inv_left x b La hLa, hFInv.1 x La hLa]
          linarith [hinf_pos b]
        · simp only [F', if_neg ha, if_pos hb]
          obtain ⟨Lb, hLb, rfl⟩ := hb
          rw [hD_comm a (Lb x), hD_inv_left x a Lb hLb, hFInv.1 x Lb hLb]
          linarith [hinf_pos a]
        · simp only [F', if_neg ha, if_neg hb]
          exact hFInv.2 a b
    have hF'le : ∀ w, F' w ≤ F w := by
      intro w
      by_cases hw : ∃ L ∈ Λ, L x = w
      · simp only [F', if_pos hw]; linarith
      · simp only [F', if_neg hw, le_rfl]
    have hback := hFmin hF'Inv hF'le x
    have hx : ∃ L ∈ Λ, L x = x := ⟨1, Λ.one_mem, rfl⟩
    simp only [F', if_pos hx] at hback
    linarith
  -- Since X is injective, every extremal function is d_z for some z
  obtain ⟨z, hz⟩ := injective_embedX_surjective hX ⟨F, hF_ext⟩
  refine ⟨z, ?_⟩
  intro L hL
  have hFz : ∀ w, F w = dist w z := fun w => congrFun (congrArg Subtype.val hz.symm) w
  have h1 : dist (L z) z = 0 := by
    calc dist (L z) z = F (L z) := (hFz (L z)).symm
      _ = F z := hFInv.1 z L hL
      _ = dist z z := hFz z
      _ = 0 := dist_self z
  exact eq_of_dist_eq_zero h1

theorem prove_claim_1 : claim_1 := by
  intro X _ hX Λ hbdd
  obtain ⟨z0, hz0⟩ := exists_fixed_point_of_bounded_orbits hX Λ hbdd
  have hFix_ne : Nonempty {x : X // ∀ L ∈ Λ, L x = x} := ⟨⟨z0, hz0⟩⟩
  have hFix_inj : IsInjectiveMetric {x : X // ∀ L ∈ Λ, L x = x} := by
    rw [prove_claim_4]
    intro I x r hr
    by_cases hI : IsEmpty I
    · exact ⟨⟨z0, hz0⟩, fun i => isEmptyElim i⟩
    · haveI : Nonempty I := not_isEmpty_iff.mp hI
      let Y : Set X := ⋂ i : I, Metric.closedBall (x i).1 (r i)
      have hY_ne : Y.Nonempty := by
        obtain ⟨y, hy⟩ := (prove_claim_4 X).mp hX I (fun i => (x i).1) r hr
        exact ⟨y, Set.mem_iInter.mpr hy⟩
      have hY_hyp : IsHyperconvex Y := by
        intro J y s hs
        by_cases hJ : IsEmpty J
        · obtain ⟨w, hw⟩ := hY_ne
          exact ⟨⟨w, hw⟩, fun j => isEmptyElim j⟩
        · let ctr : I ⊕ J → X := Sum.elim (fun i => (x i).1) (fun j => (y j).1)
          let rad : I ⊕ J → ℝ := Sum.elim r s
          have hrad : ∀ a b : I ⊕ J, dist (ctr a) (ctr b) ≤ rad a + rad b := by
            intro a b
            cases a with
            | inl i =>
              cases b with
              | inl i' => exact hr i i'
              | inr j =>
                have hj : (y j).1 ∈ Metric.closedBall (x i).1 (r i) := Set.mem_iInter.mp (y j).2 i
                rw [Metric.mem_closedBall, dist_comm] at hj
                have hs0 : 0 ≤ s j := by have := hs j j; rw [dist_self] at this; linarith
                change dist (x i).1 (y j).1 ≤ r i + s j
                linarith
            | inr j =>
              cases b with
              | inl i =>
                have hj : (y j).1 ∈ Metric.closedBall (x i).1 (r i) := Set.mem_iInter.mp (y j).2 i
                rw [Metric.mem_closedBall] at hj
                have hs0 : 0 ≤ s j := by have := hs j j; rw [dist_self] at this; linarith
                change dist (y j).1 (x i).1 ≤ s j + r i
                linarith
              | inr j' => exact hs j j'
          obtain ⟨w, hw⟩ := (prove_claim_4 X).mp hX (I ⊕ J) ctr rad hrad
          have hwY : w ∈ Y := Set.mem_iInter.mpr (fun i => hw (Sum.inl i))
          exact ⟨⟨w, hwY⟩, fun j => hw (Sum.inr j)⟩
      have hY_inj : IsInjectiveMetric Y := (prove_claim_4 Y).mpr hY_hyp
      have hL_pres : ∀ L ∈ Λ, ∀ y ∈ Y, L y ∈ Y := by
        intro L hL y hy
        rw [Set.mem_iInter] at hy ⊢
        intro i
        have hyi := hy i
        rw [Metric.mem_closedBall] at hyi ⊢
        have hxfix := (x i).2 L hL
        calc dist (L y) (x i).1 = dist (L y) (L (x i).1) := by rw [hxfix]
          _ = dist y (x i).1 := L.dist_eq y (x i).1
          _ ≤ r i := hyi
      let restL : Λ → (Y ≃ᵢ Y) := fun L =>
        { toFun := fun y => ⟨L.1 y.1, hL_pres L.1 L.2 y.1 y.2⟩
          invFun := fun y => ⟨L.1⁻¹ y.1, hL_pres L.1⁻¹ (Λ.inv_mem L.2) y.1 y.2⟩
          left_inv := fun y => Subtype.ext (L.1.symm_apply_apply y.1)
          right_inv := fun y => Subtype.ext (L.1.apply_symm_apply y.1)
          isometry_toFun := by
            rw [isometry_iff_dist_eq]
            intro a b
            exact L.1.dist_eq a.1 b.1 }
      let hom : Λ →* (Y ≃ᵢ Y) :=
        { toFun := restL
          map_one' := by apply IsometryEquiv.ext; intro y; rfl
          map_mul' := fun L1 L2 => by apply IsometryEquiv.ext; intro y; rfl }
      let ΛY : Subgroup (Y ≃ᵢ Y) := hom.range
      have hY_bdd : ∀ y : Y, Bornology.IsBounded {w : Y | ∃ M ∈ ΛY, M y = w} := by
        intro y
        obtain ⟨i0⟩ := ‹Nonempty I›
        rw [Metric.isBounded_iff_subset_closedBall y]
        refine ⟨2 * r i0, ?_⟩
        rintro w ⟨M, ⟨L, rfl⟩, rfl⟩
        rw [Metric.mem_closedBall]
        have hy0 := Metric.mem_closedBall.mp (Set.mem_iInter.mp y.2 i0)
        have hLy0 := Metric.mem_closedBall.mp (Set.mem_iInter.mp (hL_pres L.1 L.2 y.1 y.2) i0)
        calc dist (L.1 y.1) y.1 ≤ dist (L.1 y.1) (x i0).1 + dist (x i0).1 y.1 := dist_triangle _ _ _
          _ = dist (L.1 y.1) (x i0).1 + dist y.1 (x i0).1 := by rw [dist_comm (x i0).1 y.1]
          _ ≤ r i0 + r i0 := add_le_add hLy0 hy0
          _ = 2 * r i0 := by ring
      obtain ⟨w, hw⟩ := exists_fixed_point_of_bounded_orbits hY_inj ΛY hY_bdd
      have hwFix : ∀ L ∈ Λ, L w.1 = w.1 := fun L hL =>
        congrArg Subtype.val (hw (hom ⟨L, hL⟩) ⟨⟨L, hL⟩, rfl⟩)
      exact ⟨⟨w.1, hwFix⟩, fun i => Set.mem_iInter.mp w.2 i⟩
  exact ⟨hFix_ne, hFix_inj, injective_contractible hFix_inj⟩

/-!
Claim 2 (Proposition 1.3)
-/
def claim_2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [Nonempty X] (δ : ℝ),
    IsDeltaHyperbolic X δ →
    IsDeltaHyperbolic (ExtremalSpace X) δ ∧
    (IsGeodesicSpace X → ∀ f : ExtremalSpace X, Metric.infDist f (Set.range (embedX X)) ≤ δ) ∧
    (IsDiscretelyGeodesic X → ∀ f : ExtremalSpace X, Metric.infDist f (Set.range (embedX X)) ≤ δ + 1 / 2)

theorem prove_claim_2 : claim_2 := by
  intro X _ _ δ hδ
  have hE_hyp : IsDeltaHyperbolic (ExtremalSpace X) δ := by
    refine ⟨hδ.1, ?_⟩
    intro e f g h
    have hex_pair : ∀ (a b : ExtremalSpace X) (ε : ℝ), 0 < ε →
        ∃ u v : X, dist a b ≤ dist u v - a.1 u - b.1 v + 2 * ε := by
      intro a b ε hε
      have hlt : dist a b - ε < ⨆ x : X, |a.1 x - b.1 x| := by
        rw [← dist_extremal_def]; linarith
      obtain ⟨p, hp⟩ := exists_lt_of_lt_ciSup hlt
      rcases le_total (b.1 p) (a.1 p) with hba | hab
      · rw [abs_of_nonneg (by linarith)] at hp
        have hstar : a.1 p = ⨆ w : X, (dist p w - a.1 w) := extremal_eq_star a.2 p
        have hlt2 : a.1 p - ε < ⨆ w : X, (dist p w - a.1 w) := by linarith
        obtain ⟨w, hw⟩ := exists_lt_of_lt_ciSup hlt2
        refine ⟨w, p, ?_⟩
        rw [dist_comm w p]
        linarith
      · rw [abs_of_nonpos (by linarith)] at hp
        have hstar : b.1 p = ⨆ x : X, (dist p x - b.1 x) := extremal_eq_star b.2 p
        have hlt2 : b.1 p - ε < ⨆ x : X, (dist p x - b.1 x) := by linarith
        obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup hlt2
        refine ⟨p, x, ?_⟩
        linarith
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨w, x, hwx⟩ := hex_pair e f (ε / 4) (by linarith)
    obtain ⟨y, z, hyz⟩ := hex_pair g h (ε / 4) (by linarith)
    have hX4 := hδ.2 w x y z
    have hwy : dist w y ≤ e.1 w + e.1 y := e.2.1 w y
    have hxz : dist x z ≤ f.1 x + f.1 z := f.2.1 x z
    have hxy : dist x y ≤ g.1 x + g.1 y := g.2.1 x y
    have hwz : dist w z ≤ h.1 w + h.1 z := h.2.1 w z
    have heg : e.1 y - g.1 y ≤ dist e g := (abs_le.mp (abs_sub_le_dist_extremal e g y)).2
    have hfh : f.1 z - h.1 z ≤ dist f h := (abs_le.mp (abs_sub_le_dist_extremal f h z)).2
    have hgf : g.1 x - f.1 x ≤ dist f g := by
      have := (abs_le.mp (abs_sub_le_dist_extremal f g x)).1; linarith
    have hhe : h.1 w - e.1 w ≤ dist e h := by
      have := (abs_le.mp (abs_sub_le_dist_extremal e h w)).1; linarith
    have h1 : dist w y + dist x z - (e.1 w + f.1 x + g.1 y + h.1 z) ≤ dist e g + dist f h := by
      linarith
    have h2 : dist x y + dist w z - (e.1 w + f.1 x + g.1 y + h.1 z) ≤ dist f g + dist e h := by
      linarith
    have hmax : max (dist w y + dist x z) (dist x y + dist w z) - (e.1 w + f.1 x + g.1 y + h.1 z) ≤
        max (dist e g + dist f h) (dist f g + dist e h) := by
      rcases max_choice (dist w y + dist x z) (dist x y + dist w z) with hm | hm
      · rw [hm]; exact le_trans h1 (le_max_left _ _)
      · rw [hm]; exact le_trans h2 (le_max_right _ _)
    linarith
  have hdist_step : ∀ (ν : ℝ) (f : ExtremalSpace X),
      (∀ (x y : X), ∃ v : X, dist v x ≤ f.1 x + ν ∧ dist v y ≤ f.1 y + ν) →
      Metric.infDist f (Set.range (embedX X)) ≤ δ + ν := by
    intro ν f hmid
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨x⟩ := ‹Nonempty X›
    have hstar : f.1 x = ⨆ y : X, (dist x y - f.1 y) := extremal_eq_star f.2 x
    have hlt : f.1 x - ε < ⨆ y : X, (dist x y - f.1 y) := by linarith
    obtain ⟨y, hy⟩ := exists_lt_of_lt_ciSup hlt
    obtain ⟨v, hvx, hvy⟩ := hmid x y
    have h4 := hE_hyp.2 f (embedX X v) (embedX X x) (embedX X y)
    rw [dist_extremal_embedX f v, dist_extremal_embedX f x, dist_extremal_embedX f y,
        embedX_isometry.dist_eq x y, embedX_isometry.dist_eq v y, embedX_isometry.dist_eq v x] at h4
    have hmax : max (f.1 x + dist v y) (dist v x + f.1 y) ≤ f.1 x + f.1 y + ν :=
      max_le (by linarith) (by linarith)
    have hfv : f.1 v ≤ δ + ν + ε := by linarith
    have hinf : Metric.infDist f (Set.range (embedX X)) ≤ dist f (embedX X v) :=
      Metric.infDist_le_dist_of_mem ⟨v, rfl⟩
    rw [dist_extremal_embedX] at hinf
    linarith
  refine ⟨hE_hyp, ?_, ?_⟩
  · intro hGeo f
    have h := hdist_step 0 f (fun x y => by
      obtain ⟨γ, hγIso, hγ0, hγ1⟩ := hGeo x y
      let t : ℝ := min (f.1 x) (dist x y)
      have ht0 : 0 ≤ t := le_min (delta_nonneg f.2.1 x) dist_nonneg
      have ht1 : t ≤ dist x y := min_le_right _ _
      refine ⟨γ ⟨t, ⟨ht0, ht1⟩⟩, ?_, ?_⟩
      · calc dist (γ ⟨t, ⟨ht0, ht1⟩⟩) x
            = dist (γ ⟨t, ⟨ht0, ht1⟩⟩) (γ ⟨0, ⟨le_rfl, dist_nonneg⟩⟩) := by rw [hγ0]
          _ = dist (⟨t, ⟨ht0, ht1⟩⟩ : Set.Icc (0 : ℝ) (dist x y)) ⟨0, ⟨le_rfl, dist_nonneg⟩⟩ :=
                hγIso.dist_eq _ _
          _ = |t - 0| := rfl
          _ = t := by rw [sub_zero, abs_of_nonneg ht0]
          _ ≤ f.1 x + 0 := by rw [add_zero]; exact min_le_left _ _
      · calc dist (γ ⟨t, ⟨ht0, ht1⟩⟩) y
            = dist (γ ⟨t, ⟨ht0, ht1⟩⟩) (γ ⟨dist x y, ⟨dist_nonneg, le_rfl⟩⟩) := by rw [hγ1]
          _ = dist (⟨t, ⟨ht0, ht1⟩⟩ : Set.Icc (0 : ℝ) (dist x y)) ⟨dist x y, ⟨dist_nonneg, le_rfl⟩⟩ :=
                hγIso.dist_eq _ _
          _ = |t - dist x y| := rfl
          _ = dist x y - t := by rw [abs_of_nonpos (by linarith)]; ring
          _ ≤ f.1 y + 0 := by
              rw [add_zero]
              have hfx : dist x y ≤ f.1 x + f.1 y := f.2.1 x y
              have hfy : 0 ≤ f.1 y := delta_nonneg f.2.1 y
              rcases min_choice (f.1 x) (dist x y) with hm | hm
              · dsimp only [t]; rw [hm]; linarith
              · dsimp only [t]; rw [hm]; linarith)
    simpa using h
  · intro hDGeo f
    exact hdist_step (1 / 2) f (fun x y => by
      obtain ⟨n, γ, hdn, hγ0, hγn, hγIso⟩ := hDGeo.2 x y
      let t : ℝ := min (f.1 x) (n : ℝ)
      have ht0 : 0 ≤ t := le_min (delta_nonneg f.2.1 x) (Nat.cast_nonneg n)
      have htn : t ≤ (n : ℝ) := min_le_right _ _
      let k : ℕ := Nat.floor (t + 1 / 2)
      have hk_le_n : k ≤ n := by
        have hlt : t + 1 / 2 < (n : ℝ) + 1 := by linarith
        have hlt' : Nat.floor (t + 1 / 2) < n + 1 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
        exact Nat.lt_succ_iff.mp hlt'
      have hkf : (k : ℝ) ≤ t + 1 / 2 := Nat.floor_le (by linarith)
      have hkf' : t + 1 / 2 - 1 < (k : ℝ) := Nat.sub_one_lt_floor (t + 1 / 2)
      refine ⟨γ ⟨k, Nat.lt_succ_of_le hk_le_n⟩, ?_, ?_⟩
      · calc dist (γ ⟨k, Nat.lt_succ_of_le hk_le_n⟩) x
            = dist (γ ⟨k, Nat.lt_succ_of_le hk_le_n⟩) (γ ⟨0, Nat.zero_lt_succ n⟩) := by rw [hγ0]
          _ = |(k : ℝ) - (0 : ℝ)| := by simpa using hγIso ⟨k, Nat.lt_succ_of_le hk_le_n⟩ ⟨0, Nat.zero_lt_succ n⟩
          _ = (k : ℝ) := by rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg k)]
          _ ≤ f.1 x + 1 / 2 := by have : t ≤ f.1 x := min_le_left _ _; linarith
      · calc dist (γ ⟨k, Nat.lt_succ_of_le hk_le_n⟩) y
            = dist (γ ⟨k, Nat.lt_succ_of_le hk_le_n⟩) (γ ⟨n, Nat.lt_succ_self n⟩) := by rw [hγn]
          _ = |(k : ℝ) - (n : ℝ)| := by simpa using hγIso ⟨k, Nat.lt_succ_of_le hk_le_n⟩ ⟨n, Nat.lt_succ_self n⟩
          _ = (n : ℝ) - (k : ℝ) := by
                have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk_le_n
                rw [abs_of_nonpos (by linarith)]; ring
          _ ≤ f.1 y + 1 / 2 := by
                have hfx : (n : ℝ) ≤ f.1 x + f.1 y := by rw [← hdn]; exact f.2.1 x y
                have hfy : 0 ≤ f.1 y := delta_nonneg f.2.1 y
                rcases min_choice (f.1 x) (n : ℝ) with hm | hm
                · dsimp only [t] at hkf'; rw [hm] at hkf'; linarith
                · dsimp only [t] at hkf'; rw [hm] at hkf'; linarith)

/-!
Section 4: Polyhedral structure infrastructure (edge sets, affine subspaces, rank, cells).
-/

/-- The edge set A(f) of unordered pairs {x, y} with f(x) + f(y) = d(x, y). -/
def edgeSet {X : Type} [MetricSpace X] (f : X → ℝ) : Set (Sym2 X) :=
  {e | Sym2.lift ⟨fun x y => f x + f y = dist x y, fun x y => by dsimp only; rw [add_comm, dist_comm]⟩ e}

@[simp]
lemma mem_edgeSet_iff {X : Type} [MetricSpace X] (f : X → ℝ) (x y : X) :
    s(x, y) ∈ edgeSet f ↔ f x + f y = dist x y := Iff.rfl

/-- Condition U A = X (no isolated vertices in (X, A)). -/
def noIsolated {X : Type} (A : Set (Sym2 X)) : Prop :=
  ∀ x : X, ∃ y : X, s(x, y) ∈ A

/-- E'(X): functions f in Delta(X) such that (X, A(f)) has no isolated vertices. -/
def ExtremalPrimeSet (X : Type) [MetricSpace X] : Set (X → ℝ) :=
  {f | f ∈ DeltaSet X ∧ noIsolated (edgeSet f)}

lemma extremalPrime_subset_extremal {X : Type} [MetricSpace X] {f : X → ℝ}
    (hf : f ∈ ExtremalPrimeSet X) : f ∈ ExtremalSet X := by
  refine ⟨hf.1, ?_⟩
  intro g hg hle
  funext x
  obtain ⟨y, hy⟩ := hf.2 x
  rw [mem_edgeSet_iff] at hy
  have h1 := hg x y
  have h2 := hle x
  have h3 := hle y
  linarith

/-- Admissible edge sets A(X): sets A = A(f) for some f in E'(X). -/
def AdmissibleSet (X : Type) [MetricSpace X] : Set (Set (Sym2 X)) :=
  {A | ∃ f ∈ ExtremalPrimeSet X, edgeSet f = A}

/-- The affine subspace H(A) = {g : X -> R | A <= A(g)}. -/
def affineH {X : Type} [MetricSpace X] (A : Set (Sym2 X)) : Set (X → ℝ) :=
  {g | A ⊆ edgeSet g}

/-- The direction vector space of H(A): {v : X -> R | forall {x, y} in A, v x + v y = 0}. -/
def dirH {X : Type} (A : Set (Sym2 X)) : Submodule ℝ (X → ℝ) where
  carrier := {v | ∀ x y : X, s(x, y) ∈ A → v x + v y = 0}
  add_mem' := fun {u v} hu hv x y hxy => by
    simp only [Pi.add_apply]
    linarith [hu x y hxy, hv x y hxy]
  zero_mem' := fun _ _ _ => by simp
  smul_mem' := fun c {v} hv x y hxy => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_add, hv x y hxy, mul_zero]

/-- The rank rk(A) = dim(H(A)) in N_infty. -/
noncomputable def edgeRank {X : Type} (A : Set (Sym2 X)) : ENat :=
  Cardinal.toENat (Module.rank ℝ (dirH A))

/-- The cell P(A) = E'(X) cap H(A). -/
def cellP {X : Type} [MetricSpace X] (A : Set (Sym2 X)) : Set (X → ℝ) :=
  ExtremalPrimeSet X ∩ affineH A

lemma cellP_eq_delta_inter_affineH {X : Type} [MetricSpace X] {A : Set (Sym2 X)}
    (hA : A ∈ AdmissibleSet X) : cellP A = DeltaSet X ∩ affineH A := by
  obtain ⟨f, hf, rfl⟩ := hA
  ext g
  constructor
  · intro ⟨hgE, hgH⟩; exact ⟨hgE.1, hgH⟩
  · intro ⟨hgD, hgH⟩
    refine ⟨⟨hgD, ?_⟩, hgH⟩
    intro x
    obtain ⟨y, hy⟩ := hf.2 x
    exact ⟨y, hgH hy⟩

lemma cellP_subset_iff {X : Type} [MetricSpace X] {A A' : Set (Sym2 X)}
    (hA' : A' ∈ AdmissibleSet X) : cellP A' ⊆ cellP A ↔ A ⊆ A' := by
  constructor
  · intro hsub
    obtain ⟨f', hf', rfl⟩ := hA'
    have hf'_mem : f' ∈ cellP (edgeSet f') := ⟨hf', show edgeSet f' ⊆ edgeSet f' from subset_rfl⟩
    exact (hsub hf'_mem).2
  · intro hsub g ⟨hgE, hgH⟩
    exact ⟨hgE, subset_trans hsub hgH⟩

/-- Inductive A-path with length parity (false = even, true = odd). -/
inductive APathParity {X : Type} (A : Set (Sym2 X)) : X → X → Bool → Prop
  | refl (x : X) : APathParity A x x false
  | step {x y z : X} {b : Bool} : APathParity A x y b → s(y, z) ∈ A → APathParity A x z (!b)

lemma aPathParity_trans {X : Type} {A : Set (Sym2 X)} {x y z : X} {b1 b2 : Bool}
    (h1 : APathParity A x y b1) (h2 : APathParity A y z b2) :
    APathParity A x z (xor b1 b2) := by
  induction h2 with
  | refl => simpa using h1
  | step _ hstep ih =>
    have h := APathParity.step ih hstep
    cases b1 <;> cases ‹Bool› <;> simpa using h

lemma aPathParity_symm {X : Type} {A : Set (Sym2 X)} {x y : X} {b : Bool}
    (h : APathParity A x y b) : APathParity A y x b := by
  induction h with
  | refl => exact APathParity.refl _
  | step hxy hyz ih =>
    have hzy : APathParity A _ _ true :=
      APathParity.step (APathParity.refl _) (by rwa [Sym2.eq_swap])
    have hc := aPathParity_trans hzy ih
    cases ‹Bool› <;> simpa using hc

lemma dirH_eval_of_path {X : Type} {A : Set (Sym2 X)} {v : X → ℝ} (hv : v ∈ dirH A)
    {x y : X} {b : Bool} (h : APathParity A x y b) :
    v y = if b then -v x else v x := by
  induction h with
  | refl => simp
  | step _ hyz ih =>
    have hsum := hv _ _ hyz
    cases ‹Bool› <;> simp at ih ⊢ <;> linarith

lemma affineH_sub_mem_dirH {X : Type} [MetricSpace X] {A : Set (Sym2 X)}
    {g h : X → ℝ} (hg : g ∈ affineH A) (hh : h ∈ affineH A) :
    (fun x => g x - h x) ∈ dirH A := by
  intro x y hxy
  have h1 : g x + g y = dist x y := hg hxy
  have h2 : h x + h y = dist x y := hh hxy
  linarith

def AConnected {X : Type} (A : Set (Sym2 X)) (x y : X) : Prop :=
  ∃ b : Bool, APathParity A x y b

def IsOddVertex {X : Type} (A : Set (Sym2 X)) (x : X) : Prop :=
  APathParity A x x true

lemma aConnected_refl {X : Type} (A : Set (Sym2 X)) (x : X) : AConnected A x x :=
  ⟨false, APathParity.refl x⟩

lemma aConnected_symm {X : Type} {A : Set (Sym2 X)} {x y : X} (h : AConnected A x y) :
    AConnected A y x :=
  let ⟨b, hb⟩ := h; ⟨b, aPathParity_symm hb⟩

lemma aConnected_trans {X : Type} {A : Set (Sym2 X)} {x y z : X}
    (h1 : AConnected A x y) (h2 : AConnected A y z) : AConnected A x z :=
  let ⟨b1, hb1⟩ := h1; let ⟨b2, hb2⟩ := h2; ⟨xor b1 b2, aPathParity_trans hb1 hb2⟩

lemma isOddVertex_of_connected {X : Type} {A : Set (Sym2 X)} {x y : X}
    (hc : AConnected A x y) (hx : IsOddVertex A x) : IsOddVertex A y := by
  obtain ⟨b, hb⟩ := hc
  have h1 := aPathParity_trans (aPathParity_symm hb) (aPathParity_trans hx hb)
  cases b <;> simpa [IsOddVertex] using h1

lemma dirH_eq_zero_of_odd {X : Type} {A : Set (Sym2 X)} {v : X → ℝ} (hv : v ∈ dirH A)
    {x : X} (hx : IsOddVertex A x) : v x = 0 := by
  have h := dirH_eval_of_path hv hx
  simp at h
  linarith

lemma evenVertex_parity_unique {X : Type} {A : Set (Sym2 X)} {x y : X}
    (heven : ¬ IsOddVertex A x) {b1 b2 : Bool}
    (h1 : APathParity A x y b1) (h2 : APathParity A x y b2) : b1 = b2 := by
  by_contra hne
  have hc := aPathParity_trans h1 (aPathParity_symm h2)
  cases b1 <;> cases b2
  · exact hne rfl
  · exact heven (by simpa [IsOddVertex] using hc)
  · exact heven (by simpa [IsOddVertex] using hc)
  · exact hne rfl

def evenCompSetoid {X : Type} (A : Set (Sym2 X)) : Setoid {x : X // ¬ IsOddVertex A x} where
  r a b := AConnected A a.1 b.1
  iseqv := ⟨fun a => aConnected_refl A a.1, fun h => aConnected_symm h, fun h1 h2 => aConnected_trans h1 h2⟩

def EvenComp {X : Type} (A : Set (Sym2 X)) : Type :=
  Quotient (evenCompSetoid A)

/-- Linear equivalence dirH(A) ≃ₗ[ℝ] (EvenComp A -> R). -/
noncomputable def dirHEquivEvenComp {X : Type} (A : Set (Sym2 X)) :
    dirH A ≃ₗ[ℝ] (EvenComp A → ℝ) := by
  classical
  let rep : EvenComp A → X := fun c => (Quotient.out c).1
  have hrep_even : ∀ c : EvenComp A, ¬ IsOddVertex A (rep c) := fun c => (Quotient.out c).2
  have hrep_mk : ∀ (x : X) (hx : ¬ IsOddVertex A x),
      AConnected A (rep (Quotient.mk (evenCompSetoid A) ⟨x, hx⟩)) x := fun x hx =>
    Quotient.exact (Quotient.out_eq (Quotient.mk (evenCompSetoid A) ⟨x, hx⟩))
  let toFun : dirH A → (EvenComp A → ℝ) := fun v c => v.1 (rep c)
  let invFunRaw : (EvenComp A → ℝ) → (X → ℝ) := fun t x =>
    if hx : IsOddVertex A x then 0
    else
      let c : EvenComp A := Quotient.mk (evenCompSetoid A) ⟨x, hx⟩
      if APathParity A (rep c) x false then t c else -t c
  have hinv_mem : ∀ t : EvenComp A → ℝ, invFunRaw t ∈ dirH A := by
    intro t x y hxy
    have hstep : APathParity A x y true := APathParity.step (APathParity.refl x) hxy
    have hconn : AConnected A x y := ⟨true, hstep⟩
    by_cases hx : IsOddVertex A x
    · have hy : IsOddVertex A y := isOddVertex_of_connected hconn hx
      simp [invFunRaw, hx, hy]
    · have hy : ¬ IsOddVertex A y := fun hoy => hx (isOddVertex_of_connected (aConnected_symm hconn) hoy)
      have hc_eq : Quotient.mk (evenCompSetoid A) ⟨x, hx⟩ = Quotient.mk (evenCompSetoid A) ⟨y, hy⟩ :=
        Quotient.sound hconn
      set c := Quotient.mk (evenCompSetoid A) ⟨x, hx⟩
      have hcx : AConnected A (rep c) x := hrep_mk x hx
      obtain ⟨bx, hbx⟩ := hcx
      have hby : APathParity A (rep c) y (!bx) := APathParity.step hbx hxy
      have hinvx : invFunRaw t x = if APathParity A (rep c) x false then t c else -t c := by
        simp [invFunRaw, hx, c]
      have hinvy : invFunRaw t y = if APathParity A (rep c) y false then t c else -t c := by
        simp [invFunRaw, hy, ← hc_eq, c]
      rw [hinvx, hinvy]
      cases bx
      · have hxf : APathParity A (rep c) x false := hbx
        have hynf : ¬ APathParity A (rep c) y false := fun hyf =>
          Bool.noConfusion (evenVertex_parity_unique (hrep_even c) hby hyf)
        rw [if_pos hxf, if_neg hynf]
        ring
      · have hxnf : ¬ APathParity A (rep c) x false := fun hxf =>
          Bool.noConfusion (evenVertex_parity_unique (hrep_even c) hbx hxf)
        have hyf : APathParity A (rep c) y false := by simpa using hby
        rw [if_neg hxnf, if_pos hyf]
        ring
  refine
    { toFun := toFun
      invFun := fun t => ⟨invFunRaw t, hinv_mem t⟩
      map_add' := fun u v => rfl
      map_smul' := fun r v => rfl
      left_inv := fun v => by
        apply Subtype.ext
        funext x
        by_cases hx : IsOddVertex A x
        · simp [invFunRaw, hx, dirH_eq_zero_of_odd v.2 hx]
        · set c := Quotient.mk (evenCompSetoid A) ⟨x, hx⟩
          obtain ⟨b, hb⟩ := hrep_mk x hx
          have heval := dirH_eval_of_path v.2 hb
          have hinvx : invFunRaw (toFun v) x = if APathParity A (rep c) x false then v.1 (rep c) else -v.1 (rep c) := by
            simp [invFunRaw, hx, toFun, c]
          change invFunRaw (toFun v) x = v.1 x
          rw [hinvx]
          cases b
          · rw [if_pos hb]; simp at heval; exact heval.symm
          · have hnf : ¬ APathParity A (rep c) x false := fun hf =>
              Bool.noConfusion (evenVertex_parity_unique (hrep_even c) hb hf)
            rw [if_neg hnf]; simp at heval; exact heval.symm
      right_inv := fun t => by
        funext c
        have hne : ¬ IsOddVertex A (rep c) := hrep_even c
        have hmk : Quotient.mk (evenCompSetoid A) ⟨rep c, hne⟩ = c := Quotient.out_eq c
        simp only [toFun, invFunRaw, dif_neg hne, hmk, APathParity.refl, ↓reduceIte] }

lemma edgeRank_eq_mk_evenComp {X : Type} (A : Set (Sym2 X)) :
    edgeRank A = Cardinal.toENat (Cardinal.mk (EvenComp A)) := by
  unfold edgeRank
  rw [(dirHEquivEvenComp A).rank_eq]
  by_cases hfin : Finite (EvenComp A)
  · haveI : Fintype (EvenComp A) := Fintype.ofFinite (EvenComp A)
    rw [rank_fun', Cardinal.mk_fintype]
  · haveI : Infinite (EvenComp A) := not_finite_iff_infinite.mp hfin
    have hinf_mk : Cardinal.aleph0 ≤ Cardinal.mk (EvenComp A) :=
      Cardinal.infinite_iff.mp ‹Infinite (EvenComp A)›
    have hle : Cardinal.mk (EvenComp A) ≤ Module.rank ℝ (EvenComp A → ℝ) := by
      let f : (EvenComp A →₀ ℝ) →ₗ[ℝ] (EvenComp A → ℝ) :=
        { toFun := fun u => u
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hf : Function.Injective f := DFunLike.coe_injective
      have hr := LinearMap.rank_le_of_injective f hf
      rw [rank_finsupp_self] at hr
      simpa using hr
    have hinf_rk : Cardinal.aleph0 ≤ Module.rank ℝ (EvenComp A → ℝ) := le_trans hinf_mk hle
    rw [Cardinal.toENat_eq_top.mpr hinf_rk, Cardinal.toENat_eq_top.mpr hinf_mk]

lemma dirH_eval_eq_abs {X : Type} {A : Set (Sym2 X)} (v : dirH A)
    {x y : X} (hc : AConnected A x y) : |v.1 y| = |v.1 x| := by
  obtain ⟨b, hb⟩ := hc
  have h := dirH_eval_of_path v.2 hb
  cases b <;> simp [h]

/-!
Claim 13 (Lemma 4.1)
-/
def claim_13 : Prop :=
  ∀ (X : Type) [MetricSpace X] (A : Set (Sym2 X)) (n : ℕ),
    A ∈ AdmissibleSet X → 1 ≤ n → edgeRank A = (n : ENat) →
    (∀ g h : X → ℝ, g ∈ affineH A → h ∈ affineH A → ∃ C : ℝ, ∀ x : X, |g x - h x| ≤ C) ∧
    ∃ (I : affineH A → PiLp ⊤ (fun _ : Fin n => ℝ)),
      Function.Bijective I ∧
      (∀ (g h : affineH A) (t : ℝ) (hmem : (fun x => (1 - t) * g.1 x + t * h.1 x) ∈ affineH A),
        I ⟨_, hmem⟩ = (1 - t) • I g + t • I h) ∧
      (∀ g h : affineH A, dist (I g) (I h) = ⨆ x : X, |g.1 x - h.1 x|) ∧
      ∀ [MetricSpace (affineH A)],
        (∀ g h : affineH A, dist g h = ⨆ x : X, |g.1 x - h.1 x|) → IsInjectiveMetric (affineH A)

theorem prove_claim_13 : claim_13 := by
  intro X _ A n hA hn hrk
  rw [edgeRank_eq_mk_evenComp] at hrk
  have hmk : Cardinal.mk (EvenComp A) = (n : Cardinal) := by
    have hlt : Cardinal.mk (EvenComp A) < Cardinal.aleph0 := by
      by_contra hge
      push_neg at hge
      have htop : Cardinal.toENat (Cardinal.mk (EvenComp A)) = ⊤ := Cardinal.toENat_eq_top.mpr hge
      rw [htop] at hrk
      exact ENat.top_ne_coe n hrk
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt
    rw [hm, map_natCast] at hrk
    have hmn : m = n := Nat.cast_injective hrk
    rw [hm, hmn]
  have hbij_e : Nonempty (EvenComp A ≃ Fin n) := by
    rw [← Cardinal.eq]
    simpa using hmk
  obtain ⟨eComp⟩ := hbij_e
  haveI : Fintype (EvenComp A) := Fintype.ofEquiv (Fin n) eComp.symm
  have hne_fin : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let pts : Fin n → X := fun k => (Quotient.out (eComp.symm k)).1
  have hpts_even : ∀ k : Fin n, ¬ IsOddVertex A (pts k) := fun k => (Quotient.out (eComp.symm k)).2
  have hpts_mk : ∀ k : Fin n, Quotient.mk (evenCompSetoid A) ⟨pts k, hpts_even k⟩ = eComp.symm k :=
    fun k => Quotient.out_eq (eComp.symm k)
  have hneX : Nonempty X := ⟨pts ⟨0, by omega⟩⟩
  have hv_max : ∀ (v : dirH A), ∀ x : X, ∃ k : Fin n, |v.1 x| ≤ |v.1 (pts k)| := by
    intro v x
    by_cases hx : IsOddVertex A x
    · refine ⟨⟨0, by omega⟩, ?_⟩
      rw [dirH_eq_zero_of_odd v.2 hx, abs_zero]
      exact abs_nonneg _
    · let c : EvenComp A := Quotient.mk (evenCompSetoid A) ⟨x, hx⟩
      let k : Fin n := eComp c
      refine ⟨k, ?_⟩
      have hceq : Quotient.mk (evenCompSetoid A) ⟨pts k, hpts_even k⟩ = c := by
        rw [hpts_mk k, eComp.symm_apply_apply]
      have hconn : AConnected A (pts k) x := Quotient.exact hceq
      exact le_of_eq (dirH_eval_eq_abs v hconn)
  have hdiff_bdd : ∀ g h : X → ℝ, g ∈ affineH A → h ∈ affineH A →
      ∃ C : ℝ, ∀ x : X, |g x - h x| ≤ C := by
    intro g h hg hh
    let v : dirH A := ⟨fun x => g x - h x, affineH_sub_mem_dirH hg hh⟩
    refine ⟨∑ k : Fin n, |v.1 (pts k)|, ?_⟩
    intro x
    obtain ⟨k, hk⟩ := hv_max v x
    exact le_trans hk (Finset.single_le_sum (fun j _ => abs_nonneg (v.1 (pts j))) (Finset.mem_univ k))
  let I : affineH A → PiLp ⊤ (fun _ : Fin n => ℝ) :=
    fun g => WithLp.toLp ⊤ (fun k : Fin n => g.1 (pts k))
  have hI_dist : ∀ g h : affineH A, dist (I g) (I h) = ⨆ x : X, |g.1 x - h.1 x| := by
    intro g h
    let v : dirH A := ⟨fun x => g.1 x - h.1 x, affineH_sub_mem_dirH g.2 h.2⟩
    have hbdd_gh : BddAbove (Set.range (fun x : X => |g.1 x - h.1 x|)) := by
      obtain ⟨C, hC⟩ := hdiff_bdd g.1 h.1 g.2 h.2
      exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩
    have hdist_le : ∀ k : Fin n, |g.1 (pts k) - h.1 (pts k)| ≤ dist (I g) (I h) := by
      intro k
      simpa [I, Real.dist_eq] using PiLp.dist_apply_le (p := ⊤) (I g) (I h) k
    apply le_antisymm
    · rw [PiLp.dist_eq_iSup]
      apply ciSup_le
      intro k
      simpa [I, Real.dist_eq] using le_ciSup hbdd_gh (pts k)
    · apply ciSup_le
      intro x
      obtain ⟨k, hk⟩ := hv_max v x
      exact le_trans hk (hdist_le k)
  obtain ⟨f0, hf0E, hf0A⟩ := hA
  have hf0H : f0 ∈ affineH A := by rw [← hf0A]; exact show edgeSet f0 ⊆ edgeSet f0 from subset_rfl
  have hI_bij : Function.Bijective I := by
    constructor
    · intro g h hgh
      apply Subtype.ext
      funext x
      have hdist0 : dist (I g) (I h) = 0 := by rw [hgh, dist_self]
      rw [hI_dist g h] at hdist0
      have hbdd_gh : BddAbove (Set.range (fun z : X => |g.1 z - h.1 z|)) := by
        obtain ⟨C, hC⟩ := hdiff_bdd g.1 h.1 g.2 h.2
        exact ⟨C, by rintro _ ⟨z, rfl⟩; exact hC z⟩
      have hx0 : |g.1 x - h.1 x| ≤ 0 := by rw [← hdist0]; exact le_ciSup hbdd_gh x
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hx0 (abs_nonneg _)))
    · intro y
      let t : EvenComp A → ℝ := fun c => y (eComp c) - f0 (pts (eComp c))
      let v : dirH A := (dirHEquivEvenComp A).symm t
      have hv_pts : ∀ k : Fin n, v.1 (pts k) = y k - f0 (pts k) := by
        intro k
        have h1 : (dirHEquivEvenComp A v) (eComp.symm k) = t (eComp.symm k) :=
          congrFun ((dirHEquivEvenComp A).apply_symm_apply t) (eComp.symm k)
        simpa [dirHEquivEvenComp, pts, t] using h1
      have hgH : (fun x => f0 x + v.1 x) ∈ affineH A := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_edgeSet_iff]
          have h1 : f0 a + f0 b = dist a b := hf0H he
          have h2 : v.1 a + v.1 b = 0 := v.2 a b he
          linarith
      refine ⟨⟨fun x => f0 x + v.1 x, hgH⟩, ?_⟩
      ext k
      simp only [I, WithLp.ofLp_toLp]
      linarith [hv_pts k]
  refine ⟨hdiff_bdd, I, hI_bij, ?_, hI_dist, ?_⟩
  · intro g h t hmem
    ext k
    simp [I]
  · intro instM hdistM
    have hIso : Isometry I := by
      rw [isometry_iff_dist_eq]
      intro g h
      rw [hI_dist g h, hdistM g h]
    let eqv : affineH A ≃ᵢ PiLp ⊤ (fun _ : Fin n => ℝ) := isomEquivOfBijective I hIso hI_bij
    -- PiLp ⊤ (Fin n -> R) is isometric to lp (fun _ : Fin n => R) ⊤, which is injective!
    let toLp : PiLp ⊤ (fun _ : Fin n => ℝ) ≃ᵢ lp (fun _ : Fin n => ℝ) ⊤ :=
      { toFun := fun v => ⟨fun k => v k, by
          change Memℓp (fun k => v k) ⊤
          exact memℓp_infty_iff.mpr (Set.toFinite _).bddAbove⟩
        invFun := fun v => WithLp.toLp ⊤ (fun k => v k)
        left_inv := fun v => by ext k; rfl
        right_inv := fun v => by ext k; rfl
        isometry_toFun := by
          rw [isometry_iff_dist_eq]
          intro u v
          rw [dist_eq_norm]
          apply le_antisymm
          · apply lp.norm_le_of_forall_le dist_nonneg
            intro k
            change |u k - v k| ≤ dist u v
            simpa [Real.dist_eq] using PiLp.dist_apply_le (p := ⊤) u v k
          · rw [PiLp.dist_eq_iSup]
            apply ciSup_le
            intro k
            have h := lp.norm_apply_le_norm ENNReal.top_ne_zero
              ((⟨fun j => u j, memℓp_infty_iff.mpr (Set.toFinite _).bddAbove⟩ : lp (fun _ : Fin n => ℝ) ⊤) -
               ⟨fun j => v j, memℓp_infty_iff.mpr (Set.toFinite _).bddAbove⟩) k
            change |u k - v k| ≤ _ at h
            rwa [Real.dist_eq] }
    let totEqv : affineH A ≃ᵢ lp (fun _ : Fin n => ℝ) ⊤ := eqv.trans toLp
    intro B _ S f hf
    obtain ⟨G, hGLip, hGExt⟩ := lpTop_isInjective B S (totEqv ∘ f)
      (by simpa using totEqv.isometry.lipschitzWith.comp hf)
    refine ⟨totEqv.symm ∘ G, by simpa using totEqv.symm.isometry.lipschitzWith.comp hGLip, ?_⟩
    intro a
    simp [hGExt a]

/-!
Claim 14 (Proposition 4.2)
-/
def claim_14 : Prop :=
  ∀ (X : Type) [MetricSpace X],
    (∀ (f0 f1 : X → ℝ) (lam : ℝ),
      f0 ∈ ExtremalPrimeSet X → f1 ∈ ExtremalPrimeSet X → 0 < lam → lam < 1 →
      let f : X → ℝ := fun x => (1 - lam) * f0 x + lam * f1 x
      f ∈ DeltaSet X ∧ edgeSet f = edgeSet f0 ∩ edgeSet f1 ∧
      (f ∈ ExtremalPrimeSet X ↔ noIsolated (edgeSet f0 ∩ edgeSet f1))) ∧
    (∀ (A0 A1 : Set (Sym2 X)),
      A0 ∈ AdmissibleSet X → A1 ∈ AdmissibleSet X →
      let c1 : Prop := ∃ A ∈ AdmissibleSet X, cellP A0 ∪ cellP A1 ⊆ cellP A
      let c2 : Prop := noIsolated (A0 ∩ A1)
      let c3 : Prop := A0 ∩ A1 ∈ AdmissibleSet X
      (c1 ↔ c2) ∧ (c2 ↔ c3) ∧
      (c1 → ∀ A ∈ AdmissibleSet X, cellP A0 ∪ cellP A1 ⊆ cellP A →
        cellP A0 ∪ cellP A1 ⊆ cellP (A0 ∩ A1) ∧ cellP (A0 ∩ A1) ⊆ cellP A))

theorem prove_claim_14 : claim_14 := by
  intro X _
  have hpart1 : ∀ (f0 f1 : X → ℝ) (lam : ℝ),
      f0 ∈ ExtremalPrimeSet X → f1 ∈ ExtremalPrimeSet X → 0 < lam → lam < 1 →
      let f : X → ℝ := fun x => (1 - lam) * f0 x + lam * f1 x
      f ∈ DeltaSet X ∧ edgeSet f = edgeSet f0 ∩ edgeSet f1 ∧
      (f ∈ ExtremalPrimeSet X ↔ noIsolated (edgeSet f0 ∩ edgeSet f1)) := by
    intro f0 f1 lam hf0 hf1 hlam0 hlam1
    let f : X → ℝ := fun x => (1 - lam) * f0 x + lam * f1 x
    have hfD : f ∈ DeltaSet X := by
      intro x y
      have h0 := hf0.1 x y
      have h1 := hf1.1 x y
      simp only [f]
      nlinarith
    have hfA : edgeSet f = edgeSet f0 ∩ edgeSet f1 := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Set.mem_inter_iff, mem_edgeSet_iff, f]
        have h0 := hf0.1 x y
        have h1 := hf1.1 x y
        have hlam1' : 0 < 1 - lam := by linarith
        constructor
        · intro heq
          constructor <;> nlinarith
        · rintro ⟨he0, he1⟩
          nlinarith
    refine ⟨hfD, hfA, ?_⟩
    exact ⟨fun h => hfA ▸ h.2, fun h => ⟨hfD, hfA.symm ▸ h⟩⟩
  refine ⟨hpart1, ?_⟩
  intro A0 A1 hA0 hA1
  obtain ⟨f0, hf0E, rfl⟩ := hA0
  obtain ⟨f1, hf1E, rfl⟩ := hA1
  have hmid := hpart1 f0 f1 (1 / 2) hf0E hf1E (by norm_num) (by norm_num)
  let fm : X → ℝ := fun x => (1 - (1 / 2 : ℝ)) * f0 x + (1 / 2 : ℝ) * f1 x
  have h12 : (∃ A ∈ AdmissibleSet X, cellP (edgeSet f0) ∪ cellP (edgeSet f1) ⊆ cellP A) →
      noIsolated (edgeSet f0 ∩ edgeSet f1) := by
    rintro ⟨A, hAA, hsub⟩
    have hf0A : f0 ∈ cellP A := hsub (Or.inl ⟨hf0E, show edgeSet f0 ⊆ edgeSet f0 from subset_rfl⟩)
    have hf1A : f1 ∈ cellP A := hsub (Or.inr ⟨hf1E, show edgeSet f1 ⊆ edgeSet f1 from subset_rfl⟩)
    have hfmH : fm ∈ affineH A := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have h0 : f0 x + f0 y = dist x y := hf0A.2 he
        have h1 : f1 x + f1 y = dist x y := hf1A.2 he
        simp only [mem_edgeSet_iff, fm]
        linarith
    have hfmP : fm ∈ cellP A := (cellP_eq_delta_inter_affineH hAA).symm ▸ ⟨hmid.1, hfmH⟩
    exact hmid.2.2.mp hfmP.1
  have h23 : noIsolated (edgeSet f0 ∩ edgeSet f1) → (edgeSet f0 ∩ edgeSet f1) ∈ AdmissibleSet X := by
    intro hni
    exact ⟨fm, hmid.2.2.mpr hni, hmid.2.1⟩
  have h31 : (edgeSet f0 ∩ edgeSet f1) ∈ AdmissibleSet X →
      ∃ A ∈ AdmissibleSet X, cellP (edgeSet f0) ∪ cellP (edgeSet f1) ⊆ cellP A := by
    intro hadm
    refine ⟨edgeSet f0 ∩ edgeSet f1, hadm, ?_⟩
    rintro g (hg0 | hg1)
    · exact ⟨hg0.1, subset_trans Set.inter_subset_left hg0.2⟩
    · exact ⟨hg1.1, subset_trans Set.inter_subset_right hg1.2⟩
  refine ⟨⟨h12, fun h2 => h31 (h23 h2)⟩, ⟨h23, fun h3 => h12 (h31 h3)⟩, ?_⟩
  intro h1 A hAA hsub
  constructor
  · rintro g (hg0 | hg1)
    · exact ⟨hg0.1, subset_trans Set.inter_subset_left hg0.2⟩
    · exact ⟨hg1.1, subset_trans Set.inter_subset_right hg1.2⟩
  · have hAsub0 : A ⊆ edgeSet f0 := (cellP_subset_iff ⟨f0, hf0E, rfl⟩).mp (subset_trans Set.subset_union_left hsub)
    have hAsub1 : A ⊆ edgeSet f1 := (cellP_subset_iff ⟨f1, hf1E, rfl⟩).mp (subset_trans Set.subset_union_right hsub)
    exact (cellP_subset_iff (h23 (h12 h1))).mpr (Set.subset_inter hAsub0 hAsub1)

/-!
Claim 15 (Proposition 4.4)
-/
def claim_15 : Prop :=
  ∀ (X : Type) [MetricSpace X] [Nonempty X],
    (∀ x y : X, ∃ k : ℤ, dist x y = k) →
    ∀ (f : ExtremalSpace X) (m : ℕ), 1 ≤ m →
      ∃ f' : ExtremalSpace X,
        f'.1 ∈ ExtremalPrimeSet X ∧
        (∀ x : X, ∃ k : ℤ, f'.1 x = (k : ℝ) / (m : ℝ)) ∧
        dist f f' ≤ 1 / (2 * (m : ℝ))

theorem prove_claim_15 : claim_15 := by
  intro X _ _ hint f m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let eps : ℝ := 1 / (2 * (m : ℝ))
  have heps_pos : 0 < eps := by positivity
  have h2eps : 2 * eps = 1 / (m : ℝ) := by simp only [eps]; field_simp
  let Fset : Set (X → ℝ) :=
    {g | g ∈ DeltaSet X ∧ (∀ x : X, ∃ k : ℤ, g x = (k : ℝ) / (m : ℝ)) ∧
         ∀ x : X, |f.1 x - g x| ≤ eps}
  -- Construct g0(x) = floor(m * (f x + eps)) / m
  let g0 : X → ℝ := fun x => (⌊(m : ℝ) * (f.1 x + eps)⌋ : ℝ) / (m : ℝ)
  have hg0_bound : ∀ x : X, f.1 x - eps < g0 x ∧ g0 x ≤ f.1 x + eps := by
    intro x
    have hfl1 : (⌊(m : ℝ) * (f.1 x + eps)⌋ : ℝ) ≤ (m : ℝ) * (f.1 x + eps) := Int.floor_le _
    have hfl2 : (m : ℝ) * (f.1 x + eps) - 1 < (⌊(m : ℝ) * (f.1 x + eps)⌋ : ℝ) := Int.sub_one_lt_floor _
    have h1 : g0 x ≤ f.1 x + eps := by
      simp only [g0]; rw [div_le_iff₀ hm_pos]; linarith
    have h2 : f.1 x - eps < g0 x := by
      simp only [g0]; rw [lt_div_iff₀ hm_pos]
      have hmeps : (m : ℝ) * (2 * eps) = 1 := by rw [h2eps]; field_simp
      linarith
    exact ⟨h2, h1⟩
  have hg0_mem : g0 ∈ Fset := by
    refine ⟨?_, fun x => ⟨⌊(m : ℝ) * (f.1 x + eps)⌋, rfl⟩, ?_⟩
    · intro x y
      obtain ⟨k, hk⟩ := hint x y
      have hx := (hg0_bound x).1
      have hy := (hg0_bound y).1
      have hxy := f.2.1 x y
      have hgt : dist x y - 2 * eps < g0 x + g0 y := by linarith
      let a : ℤ := ⌊(m : ℝ) * (f.1 x + eps)⌋
      let b : ℤ := ⌊(m : ℝ) * (f.1 y + eps)⌋
      have hg0_mul : (m : ℝ) * (g0 x + g0 y) = (a : ℝ) + (b : ℝ) := by
        change (m : ℝ) * ((a : ℝ) / (m : ℝ) + (b : ℝ) / (m : ℝ)) = (a : ℝ) + (b : ℝ)
        rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hm_pos), mul_div_cancel₀ _ (ne_of_gt hm_pos)]
      have hgt_int : (m : ℤ) * k - 1 < a + b := by
        have hreal : ((m : ℤ) * k - 1 : ℝ) < ((a + b : ℤ) : ℝ) := by
          have h1 : (m : ℝ) * (dist x y - 2 * eps) < (m : ℝ) * (g0 x + g0 y) :=
            mul_lt_mul_of_pos_left hgt hm_pos
          have h3 : (m : ℝ) * (dist x y - 2 * eps) = (m : ℝ) * (k : ℝ) - 1 := by
            rw [hk, mul_sub, h2eps, mul_one_div_cancel (ne_of_gt hm_pos)]
          push_cast; linarith
        exact_mod_cast hreal
      have hge_int : (m : ℤ) * k ≤ a + b := Int.le_of_sub_one_lt hgt_int
      have hge_real : ((m : ℤ) * k : ℝ) ≤ ((a + b : ℤ) : ℝ) := by exact_mod_cast hge_int
      push_cast at hge_real
      have hfinal : (k : ℝ) ≤ g0 x + g0 y := by
        have : (m : ℝ) * (k : ℝ) ≤ (m : ℝ) * (g0 x + g0 y) := by linarith
        exact le_of_mul_le_mul_left this hm_pos
      rwa [hk]
    · intro x
      rw [abs_le]
      have ⟨h1, h2⟩ := hg0_bound x
      constructor <;> linarith
  -- Zorn's Lemma on Fset for a minimal element
  have hchain : ∀ c ⊆ Fset, IsChain (· ≥ ·) c → ∀ g ∈ c, ∃ lb ∈ Fset, ∀ h ∈ c, lb ≤ h := by
    intro c hc hch g1 hg1c
    -- For each x, {h x | h ∈ c} is bounded below by f x - eps and is discrete in (1/m)Z, so attains a minimum!
    have hex_min : ∀ x : X, ∃ h ∈ c, ∀ h' ∈ c, h x ≤ h' x := by
      intro x
      -- Map h ∈ c to the integer k with h x = k / m; note k >= floor(m * (f x - eps))
      let lbZ : ℤ := ⌊(m : ℝ) * (f.1 x - eps)⌋
      have hmem_nat : ∀ h ∈ c, ∃ n : ℕ, h x = ((lbZ + (n : ℤ) : ℤ) : ℝ) / (m : ℝ) := by
        intro h hhc
        obtain ⟨k, hk⟩ := (hc hhc).2.1 x
        have hlow : f.1 x - eps ≤ h x := by
          have := (abs_le.mp ((hc hhc).2.2 x)).2; linarith
        have hkm : (m : ℝ) * (f.1 x - eps) ≤ (k : ℝ) := by
          rw [hk, le_div_iff₀ hm_pos] at hlow; linarith
        have hlbk : lbZ ≤ k := Int.floor_le_iff.mpr (by push_cast; linarith)
        refine ⟨(k - lbZ).toNat, ?_⟩
        rw [hk]
        congr 1
        have hkn : lbZ + ((k - lbZ).toNat : ℤ) = k := by omega
        exact_mod_cast hkn.symm
      let S : Set ℕ := {n | ∃ h ∈ c, h x = ((lbZ + (n : ℤ) : ℤ) : ℝ) / (m : ℝ)}
      obtain ⟨n1, hn1⟩ := hmem_nat g1 hg1c
      have hSne : S.Nonempty := ⟨n1, g1, hg1c, hn1⟩
      classical
      let nmin : ℕ := Nat.find hSne
      obtain ⟨hmin, hhmin_c, hhmin_eq⟩ := Nat.find_spec hSne
      refine ⟨hmin, hhmin_c, ?_⟩
      intro h' hh'c
      obtain ⟨n', hn'⟩ := hmem_nat h' hh'c
      have hle_n : nmin ≤ n' := Nat.find_min' hSne ⟨h', hh'c, hn'⟩
      rw [hhmin_eq, hn']
      apply div_le_div_of_nonneg_right _ (le_of_lt hm_pos)
      have hle_z : lbZ + (nmin : ℤ) ≤ lbZ + (n' : ℤ) := by omega
      exact_mod_cast hle_z
    choose hmin hhmin_c hhmin_le using hex_min
    let lb : X → ℝ := fun x => hmin x x
    refine ⟨lb, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x y
      rcases hch.total (hhmin_c x) (hhmin_c y) with h1 | h1
      · have h2 := (hc (hhmin_c y)).1 x y
        have hx : lb x = hmin y x := le_antisymm (hhmin_le x (hmin y) (hhmin_c y)) (h1 x)
        simpa [lb, hx] using h2
      · have h2 := (hc (hhmin_c x)).1 x y
        have hy : lb y = hmin x y := le_antisymm (hhmin_le y (hmin x) (hhmin_c x)) (h1 y)
        simpa [lb, hy] using h2
    · intro x
      exact (hc (hhmin_c x)).2.1 x
    · intro x
      exact (hc (hhmin_c x)).2.2 x
    · intro h hhc x
      exact hhmin_le x h hhc
  obtain ⟨f', _, hf'F, hf'min⟩ := zorn_ge_nonempty₀ Fset hchain g0 hg0_mem
  have hf'ni : noIsolated (edgeSet f') := by
    intro x
    by_contra hno
    push_neg at hno
    obtain ⟨kx, hkx⟩ := hf'F.2.1 x
    have hstrict : ∀ y : X, dist x y - f' y + 2 * eps ≤ f' x := by
      intro y
      have hne : f' x + f' y ≠ dist x y := hno y
      have hge : dist x y ≤ f' x + f' y := hf'F.1 x y
      have hlt : dist x y < f' x + f' y := lt_of_le_of_ne hge (Ne.symm hne)
      obtain ⟨ky, hky⟩ := hf'F.2.1 y
      obtain ⟨kd, hkd⟩ := hint x y
      have hlt_z : (m : ℤ) * kd < kx + ky := by
        have hreal : ((m : ℤ) * kd : ℝ) < ((kx + ky : ℤ) : ℝ) := by
          have h1 : (m : ℝ) * dist x y < (m : ℝ) * (f' x + f' y) := mul_lt_mul_of_pos_left hlt hm_pos
          have h2 : (m : ℝ) * (f' x + f' y) = (kx : ℝ) + (ky : ℝ) := by rw [hkx, hky]; field_simp
          rw [hkd] at h1
          push_cast; linarith
        exact_mod_cast hreal
      have hge_z : (m : ℤ) * kd + 1 ≤ kx + ky := Int.add_one_le_of_lt hlt_z
      have hge_r : ((m : ℤ) * kd + 1 : ℝ) ≤ ((kx + ky : ℤ) : ℝ) := by exact_mod_cast hge_z
      push_cast at hge_r
      have h1 : (m : ℝ) * (dist x y - f' y + 2 * eps) ≤ (m : ℝ) * f' x := by
        rw [hkx, hky, hkd, h2eps]
        have hm1 : (m : ℝ) * ((kx : ℝ) / (m : ℝ)) = (kx : ℝ) := mul_div_cancel₀ _ (ne_of_gt hm_pos)
        have hm2 : (m : ℝ) * ((ky : ℝ) / (m : ℝ)) = (ky : ℝ) := mul_div_cancel₀ _ (ne_of_gt hm_pos)
        have hm3 : (m : ℝ) * (1 / (m : ℝ)) = 1 := mul_one_div_cancel (ne_of_gt hm_pos)
        linarith
      exact le_of_mul_le_mul_left h1 hm_pos
    have hfx_ge : f.1 x + eps ≤ f' x := by
      have hstar := extremal_eq_star f.2 x
      rw [hstar]
      have hle : starOp f.1 x ≤ f' x - eps := by
        apply ciSup_le
        intro y
        have h1 := hstrict y
        have h2 := (abs_le.mp (hf'F.2.2 y)).1
        linarith
      linarith
    have hfx_eq : f' x = f.1 x + eps := le_antisymm (by linarith [(abs_le.mp (hf'F.2.2 x)).1]) hfx_ge
    have hfx_ge2 : 2 * eps ≤ f' x := by
      have h0 : 0 < f' x := by linarith [delta_nonneg f.2.1 x]
      have hkx_pos : 0 < kx := by
        have : (0 : ℝ) < (kx : ℝ) / (m : ℝ) := hkx ▸ h0
        have : (0 : ℝ) < (kx : ℝ) := (div_pos_iff_of_pos_right hm_pos).mp this
        exact_mod_cast this
      have hkx1 : (1 : ℤ) ≤ kx := hkx_pos
      have hkx1r : (1 : ℝ) ≤ (kx : ℝ) := by exact_mod_cast hkx1
      rw [h2eps, hkx]
      exact div_le_div_of_nonneg_right hkx1r (le_of_lt hm_pos)
    classical
    let g' : X → ℝ := Function.update f' x (f' x - 2 * eps)
    have hg'_mem : g' ∈ Fset := by
      refine ⟨?_, ?_, ?_⟩
      · intro a b
        by_cases ha : a = x <;> by_cases hb : b = x
        · rw [ha, hb]; simp only [g', Function.update_self, dist_self]; linarith
        · rw [ha]; simp only [g', Function.update_self, Function.update_of_ne hb]; linarith [hstrict b]
        · rw [hb]; simp only [g', Function.update_self, Function.update_of_ne ha]
          rw [dist_comm a x]; linarith [hstrict a]
        · simp only [g', Function.update_of_ne ha, Function.update_of_ne hb]; exact hf'F.1 a b
      · intro z
        by_cases hz : z = x
        · rw [hz]; simp only [g', Function.update_self, hkx, h2eps]
          refine ⟨kx - 1, ?_⟩
          push_cast; ring
        · simp only [g', Function.update_of_ne hz]; exact hf'F.2.1 z
      · intro z
        by_cases hz : z = x
        · rw [hz]; simp only [g', Function.update_self, hfx_eq, abs_le]; constructor <;> linarith
        · simp only [g', Function.update_of_ne hz]; exact hf'F.2.2 z
    have hg'_le : g' ≤ f' := by
      intro z
      by_cases hz : z = x
      · rw [hz]; simp only [g', Function.update_self]; linarith
      · simp only [g', Function.update_of_ne hz, le_rfl]
    have hback := hf'min hg'_mem hg'_le x
    simp only [g', Function.update_self] at hback
    linarith
  have hf'_E' : f' ∈ ExtremalPrimeSet X := ⟨hf'F.1, hf'ni⟩
  let f'E : ExtremalSpace X := ⟨f', extremalPrime_subset_extremal hf'_E'⟩
  refine ⟨f'E, hf'_E', hf'F.2.1, ?_⟩
  rw [dist_extremal_def]
  exact ciSup_le (fun x => hf'F.2.2 x)

/-!
Claim 16 (Example 4.7 - Historical Lead - REFUTED as printed!)
-/

inductive Ex47Pt
  | x1 | x2 | y1 | y2 | y3 | z
  deriving DecidableEq

instance instFintypeEx47Pt : Fintype Ex47Pt where
  elems := {.x1, .x2, .y1, .y2, .y3, .z}
  complete := fun p => by cases p <;> simp

instance instNonemptyEx47Pt : Nonempty Ex47Pt := ⟨.x1⟩

def ex47Dist : Ex47Pt → Ex47Pt → ℝ
  | a, b =>
    if a = b then 0
    else match a, b with
      | .x1, .z | .x2, .z | .z, .x1 | .z, .x2 => 2
      | .y1, .y2 | .y1, .y3 | .y2, .y1 | .y2, .y3 | .y3, .y1 | .y3, .y2 => 2
      | _, _ => 1

noncomputable instance instMetricSpaceEx47Pt : MetricSpace Ex47Pt where
  dist := ex47Dist
  dist_self := fun a => by simp [ex47Dist]
  dist_comm := fun a b => by cases a <;> cases b <;> simp [ex47Dist]
  dist_triangle := fun a b c => by
    cases a <;> cases b <;> cases c <;> simp [ex47Dist] <;> norm_num
  eq_of_dist_eq_zero := fun {a b} h => by
    cases a <;> cases b <;> simp [ex47Dist] at h ⊢

noncomputable def ex47_d (p : Ex47Pt) : Ex47Pt → ℝ := fun q => dist q p

noncomputable def ex47_f1 : Ex47Pt → ℝ
  | .x1 | .x2 | .y1 => 1 / 2
  | _ => 3 / 2

noncomputable def ex47_f2 : Ex47Pt → ℝ
  | .x1 | .x2 | .y2 => 1 / 2
  | _ => 3 / 2

noncomputable def ex47_f3 : Ex47Pt → ℝ
  | .x1 | .x2 | .y3 => 1 / 2
  | _ => 3 / 2

noncomputable def ex47_g : Ex47Pt → ℝ
  | .x1 | .x2 => 1 / 2
  | .y1 | .y2 | .y3 => 1
  | .z => 3 / 2

noncomputable def mkL2Inf (a b : ℝ) : PiLp ⊤ (fun _ : Fin 2 => ℝ) :=
  WithLp.toLp ⊤ ![a, b]

def claim_16 : Prop :=
  -- Vertices of E(X) are the 6 distance functions plus f1, f2, f3, g
  ({h : Ex47Pt → ℝ | h ∈ ExtremalPrimeSet Ex47Pt ∧ edgeRank (edgeSet h) = 0} =
    Set.range ex47_d ∪ {ex47_f1, ex47_f2, ex47_f3, ex47_g}) ∧
  -- The graph (X, A(g)) consists of two 3-cycles {x1, x2, z} and {y1, y2, y3}
  (edgeSet ex47_g =
    {s(Ex47Pt.x1, Ex47Pt.x2), s(Ex47Pt.x1, Ex47Pt.z), s(Ex47Pt.x2, Ex47Pt.z),
     s(Ex47Pt.y1, Ex47Pt.y2), s(Ex47Pt.y1, Ex47Pt.y3), s(Ex47Pt.y2, Ex47Pt.y3)}) ∧
  -- Deletion of {y1, y2} gives the edge [g, f3] of length 1/2, and [g, d_z] has length 3/2
  (cellP (edgeSet ex47_g \ {s(Ex47Pt.y1, Ex47Pt.y2)}) = convexHull ℝ ({ex47_g, ex47_f3} : Set (Ex47Pt → ℝ))) ∧
  (dist ex47_g (ex47_d .x1) = 1 / 2 ∧ dist ex47_g (ex47_d .x2) = 1 / 2 ∧
   dist ex47_g ex47_f1 = 1 / 2 ∧ dist ex47_g ex47_f2 = 1 / 2 ∧ dist ex47_g ex47_f3 = 1 / 2 ∧
   dist ex47_g (ex47_d .z) = 3 / 2) ∧
  -- Maximal cells of E(X) are the 6 triangles and 3 quadrilaterals
  ({C : Set (Ex47Pt → ℝ) | Maximal (· ∈ {cellP A | A ∈ AdmissibleSet Ex47Pt}) C} =
    {convexHull ℝ ({ex47_d .x1, ex47_f1, ex47_g} : Set (Ex47Pt → ℝ)),
     convexHull ℝ ({ex47_d .x1, ex47_f2, ex47_g} : Set (Ex47Pt → ℝ)),
     convexHull ℝ ({ex47_d .x1, ex47_f3, ex47_g} : Set (Ex47Pt → ℝ)),
     convexHull ℝ ({ex47_d .x2, ex47_f1, ex47_g} : Set (Ex47Pt → ℝ)),
     convexHull ℝ ({ex47_d .x2, ex47_f2, ex47_g} : Set (Ex47Pt → ℝ)),
     convexHull ℝ ({ex47_d .x2, ex47_f3, ex47_g} : Set (Ex47Pt → ℝ)),
     convexHull ℝ ({ex47_g, ex47_f1, ex47_d .y1, ex47_d .z} : Set (Ex47Pt → ℝ)),
     convexHull ℝ ({ex47_g, ex47_f2, ex47_d .y2, ex47_d .z} : Set (Ex47Pt → ℝ)),
     convexHull ℝ ({ex47_g, ex47_f3, ex47_d .y3, ex47_d .z} : Set (Ex47Pt → ℝ))}) ∧
  -- The 6 triangles are isometric to [(1/2, 0), (0, 1/2), (0, 0)] in l^2_infty
  (∀ x ∈ ({Ex47Pt.x1, Ex47Pt.x2} : Set Ex47Pt),
    ∀ f ∈ ({ex47_f1, ex47_f2, ex47_f3} : Set (Ex47Pt → ℝ)),
      Nonempty ((convexHull ℝ ({ex47_d x, f, ex47_g} : Set (Ex47Pt → ℝ))) ≃ᵢ
        (convexHull ℝ ({mkL2Inf (1 / 2) 0, mkL2Inf 0 (1 / 2), mkL2Inf 0 0} :
          Set (PiLp ⊤ (fun _ : Fin 2 => ℝ)))))) ∧
  -- The 3 quadrilaterals [g, f_j, d_{y_j}, d_z] are isometric to [(0,0), (0,1/2), (-1/2,1), (0,-3/2)] in l^2_infty
  (Nonempty ((convexHull ℝ ({ex47_g, ex47_f1, ex47_d .y1, ex47_d .z} : Set (Ex47Pt → ℝ))) ≃ᵢ
      (convexHull ℝ ({mkL2Inf 0 0, mkL2Inf 0 (1 / 2), mkL2Inf (-1 / 2) 1, mkL2Inf 0 (-3 / 2)} :
        Set (PiLp ⊤ (fun _ : Fin 2 => ℝ))))) ∧
   Nonempty ((convexHull ℝ ({ex47_g, ex47_f2, ex47_d .y2, ex47_d .z} : Set (Ex47Pt → ℝ))) ≃ᵢ
      (convexHull ℝ ({mkL2Inf 0 0, mkL2Inf 0 (1 / 2), mkL2Inf (-1 / 2) 1, mkL2Inf 0 (-3 / 2)} :
        Set (PiLp ⊤ (fun _ : Fin 2 => ℝ))))) ∧
   Nonempty ((convexHull ℝ ({ex47_g, ex47_f3, ex47_d .y3, ex47_d .z} : Set (Ex47Pt → ℝ))) ≃ᵢ
      (convexHull ℝ ({mkL2Inf 0 0, mkL2Inf 0 (1 / 2), mkL2Inf (-1 / 2) 1, mkL2Inf 0 (-3 / 2)} :
        Set (PiLp ⊤ (fun _ : Fin 2 => ℝ))))))

theorem refute_claim_16 : ¬ claim_16 := by
  intro h
  obtain ⟨iso⟩ := h.2.2.2.2.2.2.1
  let Q1 : Set (Ex47Pt → ℝ) := convexHull ℝ ({ex47_g, ex47_f1, ex47_d .y1, ex47_d .z} : Set (Ex47Pt → ℝ))
  let Q2 : Set (PiLp ⊤ (fun _ : Fin 2 => ℝ)) :=
    convexHull ℝ ({mkL2Inf 0 0, mkL2Inf 0 (1 / 2), mkL2Inf (-1 / 2) 1, mkL2Inf 0 (-3 / 2)} :
      Set (PiLp ⊤ (fun _ : Fin 2 => ℝ)))
  -- Lower and upper coordinate bounds for Q1
  let lo : Ex47Pt → ℝ
    | .x1 | .x2 => 1 / 2
    | .y1 | .z => 0
    | .y2 | .y3 => 1
  let hi : Ex47Pt → ℝ
    | .x1 | .x2 | .y2 | .y3 => 2
    | .y1 => 1
    | .z => 3 / 2
  let Box : Set (Ex47Pt → ℝ) := Set.univ.pi (fun p => Set.Icc (lo p) (hi p))
  have hBox_conv : Convex ℝ Box := convex_pi (fun p _ => convex_Icc (lo p) (hi p))
  have hSub : ({ex47_g, ex47_f1, ex47_d .y1, ex47_d .z} : Set (Ex47Pt → ℝ)) ⊆ Box := by
    intro u hu p _
    rcases hu with rfl | rfl | rfl | rfl <;>
    cases p <;> simp [ex47_g, ex47_f1, ex47_d, ex47Dist, lo, hi, dist] <;> norm_num
  have hQ1_sub : Q1 ⊆ Box := convexHull_min hSub hBox_conv
  have hQ1_diam : ∀ u v : Q1, dist u v ≤ 3 / 2 := by
    intro u v
    change dist u.1 v.1 ≤ 3 / 2
    rw [dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    intro p
    have hu := hQ1_sub u.2 p (Set.mem_univ p)
    have hv := hQ1_sub v.2 p (Set.mem_univ p)
    rw [Real.dist_eq, abs_le]
    cases p <;> simp only [lo, hi, Set.mem_Icc] at hu hv <;> constructor <;> linarith
  -- In Q2, the points (-1/2, 1) and (0, -3/2) are at distance 5/2 > 3/2
  let p3 : PiLp ⊤ (fun _ : Fin 2 => ℝ) := mkL2Inf (-1 / 2) 1
  let p4 : PiLp ⊤ (fun _ : Fin 2 => ℝ) := mkL2Inf 0 (-3 / 2)
  have hp3 : p3 ∈ Q2 := subset_convexHull ℝ _ (by simp [p3])
  have hp4 : p4 ∈ Q2 := subset_convexHull ℝ _ (by simp [p4])
  have hdist_52 : 5 / 2 ≤ dist (⟨p3, hp3⟩ : Q2) ⟨p4, hp4⟩ := by
    change 5 / 2 ≤ dist p3 p4
    have hcoord : dist (p3 1) (p4 1) ≤ dist p3 p4 := PiLp.dist_apply_le (p := ⊤) p3 p4 1
    have hval : dist (p3 1) (p4 1) = 5 / 2 := by
      simp only [p3, p4, mkL2Inf, WithLp.ofLp_toLp, Matrix.cons_val_one, Real.dist_eq]
      norm_num
    linarith
  have hcontra : dist (⟨p3, hp3⟩ : Q2) ⟨p4, hp4⟩ ≤ 3 / 2 := by
    rw [← iso.symm.dist_eq]
    exact hQ1_diam (iso.symm ⟨p3, hp3⟩) (iso.symm ⟨p4, hp4⟩)
  linarith

/-!
Section 5: Intervals, cones, stability, and local finiteness bounds (Claims 17-24).
-/

/-- The interval I(x, y) = {v in X : d(x, v) + d(v, y) = d(x, y)}. -/
def metricInterval {X : Type} [MetricSpace X] (x y : X) : Set X :=
  {v | dist x v + dist v y = dist x y}

/-- The cone C(x, v) = {y in X : v in I(x, y)}. -/
def metricCone {X : Type} [MetricSpace X] (x v : X) : Set X :=
  {y | v ∈ metricInterval x y}

/-- The family C(v) of all cones C(x, v) as x ranges over X. -/
def coneFamily {X : Type} [MetricSpace X] (v : X) : Set (Set X) :=
  {S | ∃ x : X, S = metricCone x v}

/-- The family C(B) of all pointed cones (v, C(x, v)) with v in B and x in X. -/
def pointedConeFamily {X : Type} [MetricSpace X] (B : Set X) : Set (X × Set X) :=
  {p | p.1 ∈ B ∧ ∃ x : X, p.2 = metricCone x p.1}

/-- Beta-stable intervals (Section 1, equation (1.2)). -/
def HasBetaStableIntervals (X : Type) [MetricSpace X] (β : ℝ) : Prop :=
  0 ≤ β ∧ ∀ x y y' : X, dist y y' = 1 →
    Metric.hausdorffEDist (metricInterval x y) (metricInterval x y') ≤ ENNReal.ofReal β

/-!
Claim 17 (Lemma 5.1)
-/
def claim_17 : Prop :=
  ∀ (X : Type) [MetricSpace X] (f : X → ℝ) (x y : X),
    f ∈ Delta1Set X → s(x, y) ∈ edgeSet f →
    ∀ z ∈ metricCone x y, s(x, z) ∈ edgeSet f ∧ f z = f y + dist y z

theorem prove_claim_17 : claim_17 := by
  intro X _ f x y hf hxy z hz
  have h1 : dist x z ≤ f x + f z := hf.1 x z
  have h2 : dist x y + dist y z = dist x z := hz
  have h3 : f x + f y = dist x y := hxy
  have h4 := hf.2.dist_le_mul z y
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at h4
  have h5 : f z - f y ≤ dist y z := by
    rw [dist_comm] at h4
    exact (abs_le.mp h4).2
  constructor
  · rw [mem_edgeSet_iff]; linarith
  · linarith

/-!
Claim 18 (Lemma 5.2)
-/
def claim_18 : Prop :=
  ∀ (X : Type) [MetricSpace X] (f : X → ℝ) (x y x' y' : X),
    f ∈ DeltaSet X → s(x, y) ∈ edgeSet f → s(x', y') ∈ edgeSet f →
    ((dist x y + dist x' y' ≤ dist x y' + dist x' y) ∨
     (metricCone x y ∩ metricCone x' y').Nonempty ∨
     (metricInterval x y' ∩ metricInterval x' y).Nonempty ∨
     (∃ v ∈ metricInterval x y ∩ metricInterval x' y', metricCone x v = metricCone x' v)) →
    s(x, y') ∈ edgeSet f ∧ s(x', y) ∈ edgeSet f

theorem prove_claim_18 : claim_18 := by
  intro X _ f x y x' y' hf hxy hx'y' hcond
  have hfrom1 : dist x y + dist x' y' ≤ dist x y' + dist x' y →
      s(x, y') ∈ edgeSet f ∧ s(x', y) ∈ edgeSet f := by
    intro hineq
    have h1 : f x + f y = dist x y := hxy
    have h2 : f x' + f y' = dist x' y' := hx'y'
    have h3 : dist x y' ≤ f x + f y' := hf x y'
    have h4 : dist x' y ≤ f x' + f y := hf x' y
    constructor <;> rw [mem_edgeSet_iff] <;> linarith
  have hfrom3 : (metricInterval x y' ∩ metricInterval x' y).Nonempty →
      dist x y + dist x' y' ≤ dist x y' + dist x' y := by
    rintro ⟨v, hv1, hv2⟩
    have ht1 : dist x y ≤ dist x v + dist v y := dist_triangle x v y
    have ht2 : dist x' y' ≤ dist x' v + dist v y' := dist_triangle x' v y'
    have he1 : dist x v + dist v y' = dist x y' := hv1
    have he2 : dist x' v + dist v y = dist x' y := hv2
    linarith
  rcases hcond with h1 | h2 | h3 | h4
  · exact hfrom1 h1
  · obtain ⟨z, hz1, hz2⟩ := h2
    have ha1 : dist x y + dist y z = dist x z := hz1
    have ha2 : dist x z ≤ dist x y' + dist y' z := dist_triangle x y' z
    have hb1 : dist x' y' + dist y' z = dist x' z := hz2
    have hb2 : dist x' z ≤ dist x' y + dist y z := dist_triangle x' y z
    exact hfrom1 (by linarith)
  · exact hfrom1 (hfrom3 h3)
  · obtain ⟨v, ⟨hv1, hv2⟩, hceq⟩ := h4
    have hy' : y' ∈ metricCone x v := by rw [hceq]; exact hv2
    have hy : y ∈ metricCone x' v := by rw [← hceq]; exact hv1
    exact hfrom1 (hfrom3 ⟨v, hy', hy⟩)

/-!
Claim 19 (Proposition 5.3)
-/
def claim_19 : Prop :=
  ∀ (X : Type) [MetricSpace X] (k : ℕ),
    (∀ (I : Type) (x y : I → X),
      Pairwise (fun i j => Disjoint (metricCone (x i) (y i)) (metricCone (x j) (y j))) →
      Cardinal.mk I ≤ (k : Cardinal)) →
    ∀ A ∈ AdmissibleSet X, ∃ n : ℕ, edgeRank A = (n : ENat) ∧ (n : ℝ) ≤ (k : ℝ) / 2

theorem prove_claim_19 : claim_19 := by
  intro X _ k hcone A hA
  obtain ⟨f, hfE, rfl⟩ := hA
  have hfD1 : f ∈ Delta1Set X := by
    by_cases hne : Nonempty X
    · exact extremal_subset_delta1 (extremalPrime_subset_extremal hfE)
    · haveI : IsEmpty X := not_nonempty_iff.mp hne
      exact ⟨hfE.1, lipschitzWith_iff_dist_le_mul.mpr (fun x => isEmptyElim x)⟩
  let uRep : EvenComp (edgeSet f) → X := fun c => (Quotient.out c).1
  have huEven : ∀ c : EvenComp (edgeSet f), ¬ IsOddVertex (edgeSet f) (uRep c) :=
    fun c => (Quotient.out c).2
  choose wRep hwRep using (fun c : EvenComp (edgeSet f) => hfE.2 (uRep c))
  let xPair : EvenComp (edgeSet f) × Bool → X := fun p => if p.2 then wRep p.1 else uRep p.1
  let yPair : EvenComp (edgeSet f) × Bool → X := fun p => if p.2 then uRep p.1 else wRep p.1
  have hpair_edge : ∀ p : EvenComp (edgeSet f) × Bool, s(xPair p, yPair p) ∈ edgeSet f := by
    rintro ⟨c, b⟩
    cases b
    · exact hwRep c
    · simpa [xPair, yPair, Sym2.eq_swap] using hwRep c
  have hdisj : Pairwise (fun p q : EvenComp (edgeSet f) × Bool =>
      Disjoint (metricCone (xPair p) (yPair p)) (metricCone (xPair q) (yPair q))) := by
    rintro ⟨c1, b1⟩ ⟨c2, b2⟩ hne
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have he1 : s(xPair (c1, b1), z) ∈ edgeSet f := (prove_claim_17 X f _ _ hfD1 (hpair_edge (c1, b1)) z hz1).1
    have he2 : s(xPair (c2, b2), z) ∈ edgeSet f := (prove_claim_17 X f _ _ hfD1 (hpair_edge (c2, b2)) z hz2).1
    have hpath : APathParity (edgeSet f) (xPair (c1, b1)) (xPair (c2, b2)) false := by
      have p1 : APathParity (edgeSet f) (xPair (c1, b1)) z true :=
        APathParity.step (APathParity.refl _) he1
      have p2 : APathParity (edgeSet f) z (xPair (c2, b2)) true :=
        APathParity.step (APathParity.refl _) (by rwa [Sym2.eq_swap])
      simpa using aPathParity_trans p1 p2
    by_cases hc : c1 = c2
    · subst hc
      have hb : b1 ≠ b2 := fun h => hne (by rw [h])
      -- Then xPair (c1, b1) and xPair (c1, b2) are uRep c1 and wRep c1 in opposite order!
      have hodd : IsOddVertex (edgeSet f) (uRep c1) := by
        cases b1 <;> cases b2
        · exact absurd rfl hb
        · -- xPair (c1, false) = uRep c1, xPair (c1, true) = wRep c1
          have h1 : APathParity (edgeSet f) (uRep c1) (wRep c1) false := hpath
          have h2 : APathParity (edgeSet f) (wRep c1) (uRep c1) true :=
            APathParity.step (APathParity.refl _) (by simpa [Sym2.eq_swap] using hwRep c1)
          simpa [IsOddVertex] using aPathParity_trans h1 h2
        · have h1 : APathParity (edgeSet f) (wRep c1) (uRep c1) false := hpath
          have h2 : APathParity (edgeSet f) (uRep c1) (wRep c1) true :=
            APathParity.step (APathParity.refl _) (hwRep c1)
          simpa [IsOddVertex] using aPathParity_trans h2 h1
        · exact absurd rfl hb
      exact huEven c1 hodd
    · -- Connect uRep c1 to uRep c2 via xPair (c1, b1) and xPair (c2, b2)
      have hconn1 : AConnected (edgeSet f) (uRep c1) (xPair (c1, b1)) := by
        cases b1
        · exact aConnected_refl _ _
        · exact ⟨true, APathParity.step (APathParity.refl _) (hwRep c1)⟩
      have hconn2 : AConnected (edgeSet f) (xPair (c2, b2)) (uRep c2) := by
        cases b2
        · exact aConnected_refl _ _
        · exact ⟨true, APathParity.step (APathParity.refl _) (by
            change s(wRep c2, uRep c2) ∈ edgeSet f
            rw [Sym2.eq_swap]; exact hwRep c2)⟩
      have hconn : AConnected (edgeSet f) (uRep c1) (uRep c2) :=
        aConnected_trans hconn1 (aConnected_trans ⟨false, hpath⟩ hconn2)
      have hceq : c1 = c2 := by
        rw [← Quotient.out_eq c1, ← Quotient.out_eq c2]
        exact Quotient.sound hconn
      exact hc hceq
  have hmk := hcone (EvenComp (edgeSet f) × Bool) xPair yPair hdisj
  rw [Cardinal.mk_prod, Cardinal.mk_bool, Cardinal.lift_id, Cardinal.lift_id] at hmk
  have hlt : Cardinal.mk (EvenComp (edgeSet f)) < Cardinal.aleph0 := by
    by_contra hge
    push_neg at hge
    have h1 : Cardinal.aleph0 ≤ Cardinal.mk (EvenComp (edgeSet f)) * 2 := by
      calc Cardinal.aleph0 ≤ Cardinal.mk (EvenComp (edgeSet f)) := hge
        _ ≤ Cardinal.mk (EvenComp (edgeSet f)) * 2 :=
            le_mul_of_one_le_right zero_le (by norm_num)
    have h2 : Cardinal.aleph0 ≤ (k : Cardinal) := le_trans h1 hmk
    exact not_lt_of_ge h2 (Cardinal.natCast_lt_aleph0)
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
  rw [hn] at hmk
  have h2n : 2 * n ≤ k := by
    have hcast : ((n * 2 : ℕ) : Cardinal) ≤ (k : Cardinal) := by simpa using hmk
    have := Nat.cast_le.mp hcast
    omega
  refine ⟨n, ?_, ?_⟩
  · rw [edgeRank_eq_mk_evenComp, hn, map_natCast]
  · have h2nr : (2 * n : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2n
    linarith

/-!
Claim 20 (Proposition 5.4)
-/
def claim_20 : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [Nonempty Y] (X : Set Y) [Nonempty X],
    (∀ x y : Y, (metricCone x y ∩ X).Nonempty) →
    (∀ f : ExtremalSpace Y, (fun x : X => f.1 x.1) ∈ ExtremalSet X) ∧
    ∃ R : ExtremalSpace Y ≃ᵢ ExtremalSpace X,
      ∀ (f : ExtremalSpace Y) (x : X), (R f).1 x = f.1 x.1

theorem prove_claim_20 : claim_20 := by
  intro Y _ _ X _ hcone
  have hsup_eq : ∀ (f : ExtremalSpace Y) (x : Y),
      f.1 x = ⨆ z : X, (dist x z.1 - f.1 z.1) := by
    intro f x
    have hbdd : BddAbove (Set.range (fun z : X => dist x z.1 - f.1 z.1)) := by
      refine ⟨f.1 x, ?_⟩
      rintro _ ⟨z, rfl⟩
      linarith [f.2.1 x z.1]
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      have hstar : f.1 x = ⨆ y : Y, (dist x y - f.1 y) := extremal_eq_star f.2 x
      have hlt : f.1 x - ε < ⨆ y : Y, (dist x y - f.1 y) := by linarith
      obtain ⟨y, hy⟩ := exists_lt_of_lt_ciSup hlt
      obtain ⟨z, hzCone, hzX⟩ := hcone x y
      have hdz : dist x y + dist y z = dist x z := hzCone
      have hlip := (extremal_lipschitz f.2).dist_le_mul z y
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
      have hfz : f.1 z - f.1 y ≤ dist y z := by rw [dist_comm] at hlip; exact (abs_le.mp hlip).2
      have hle : dist x z - f.1 z ≤ ⨆ w : X, (dist x w.1 - f.1 w.1) :=
        le_ciSup hbdd ⟨z, hzX⟩
      linarith
    · apply ciSup_le
      intro z
      linarith [f.2.1 x z.1]
  have hrest_ext : ∀ f : ExtremalSpace Y, (fun x : X => f.1 x.1) ∈ ExtremalSet X := by
    intro f
    apply extremal_of_eq_star (fun a b => f.2.1 a.1 b.1)
    intro x
    exact hsup_eq f x.1
  let resFun : ExtremalSpace Y → ExtremalSpace X := fun f => ⟨fun x => f.1 x.1, hrest_ext f⟩
  have hres_iso : Isometry resFun := by
    rw [isometry_iff_dist_eq]
    intro f g
    apply le_antisymm
    · rw [dist_extremal_def]
      apply ciSup_le
      intro x
      exact abs_sub_le_dist_extremal f g x.1
    · rw [dist_extremal_def]
      apply ciSup_le
      intro y
      rw [abs_le]
      have haux : ∀ u v : ExtremalSpace Y, u.1 y - v.1 y ≤ dist (resFun u) (resFun v) := by
        intro u v
        rw [hsup_eq u y]
        have hle : (⨆ z : X, (dist y z.1 - u.1 z.1)) ≤ v.1 y + dist (resFun u) (resFun v) := by
          apply ciSup_le
          intro z
          have h1 : dist y z.1 ≤ v.1 y + v.1 z.1 := v.2.1 y z.1
          have h2 : v.1 z.1 - u.1 z.1 ≤ dist (resFun u) (resFun v) := by
            have := (abs_le.mp (abs_sub_le_dist_extremal (resFun u) (resFun v) z)).1
            change -(dist (resFun u) (resFun v)) ≤ u.1 z.1 - v.1 z.1 at this
            linarith
          linarith
        linarith
      constructor
      · have := haux g f; rw [dist_comm] at this; linarith
      · exact haux f g
  have hres_surj : Function.Surjective resFun := by
    intro g
    obtain ⟨f0⟩ := ‹Nonempty X›
    obtain ⟨g', hg'rest, _⟩ := (prove_claim_10 Y X).2 g (embedX Y f0.1)
    refine ⟨g', ?_⟩
    apply Subtype.ext
    funext x
    exact hg'rest x
  exact ⟨hrest_ext, isomEquivOfBijective resFun hres_iso ⟨hres_iso.injective, hres_surj⟩,
    fun f x => rfl⟩

/-!
Helper lemma for Proposition 5.6 and Proposition 5.12: rank-1 partition & sign uniqueness.
-/

lemma rank1_partition_unique {X : Type} [MetricSpace X] [Nonempty X]
    {f : X → ℝ} (hfE : f ∈ ExtremalPrimeSet X) (hf0 : edgeRank (edgeSet f) = 0)
    {A : Set (Sym2 X)} (hAA : A ∈ AdmissibleSet X) (hAsub : A ⊆ edgeSet f) (hArk1 : edgeRank A = 1) :
    ∃ (X1 Xm1 : Set X),
      X1.Nonempty ∧ Xm1.Nonempty ∧ Disjoint X1 Xm1 ∧
      (∀ x ∈ X1, ¬ IsOddVertex A x) ∧
      (∀ x ∈ Xm1, ¬ IsOddVertex A x) ∧
      (∀ x : X, ¬ IsOddVertex A x → x ∈ X1 ∨ x ∈ Xm1) ∧
      (∀ x ∈ X1, ∀ y ∈ X1, s(x, y) ∉ A) ∧
      (∀ x ∈ Xm1, ∀ y ∈ Xm1, s(x, y) ∉ A) ∧
      (∀ (g : X → ℝ) (hgE : g ∈ ExtremalPrimeSet X), edgeSet g = A →
        let gE : ExtremalSpace X := ⟨g, extremalPrime_subset_extremal hgE⟩
        let fE : ExtremalSpace X := ⟨f, extremalPrime_subset_extremal hfE⟩
        let r : ℝ := dist gE fE
        0 < r ∧
        (∀ x ∈ X1, g x = f x + r) ∧
        (∀ x ∈ Xm1, g x = f x - r) ∧
        (∀ x : X, x ∉ X1 → x ∉ Xm1 → g x = f x)) := by
  obtain ⟨g0, hg0E, hg0A⟩ := hAA
  have hmk1 : Cardinal.mk (EvenComp A) = 1 := by
    rw [edgeRank_eq_mk_evenComp] at hArk1
    have hlt : Cardinal.mk (EvenComp A) < Cardinal.aleph0 := by
      by_contra hge
      push_neg at hge
      rw [Cardinal.toENat_eq_top.mpr hge] at hArk1
      exact ENat.top_ne_coe 1 hArk1
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt
    rw [hm, map_natCast] at hArk1
    have hm1 : m = 1 := Nat.cast_injective hArk1
    rw [hm, hm1]; simp
  have huniq : Nonempty (Unique (EvenComp A)) := by
    have hbij : Nonempty (EvenComp A ≃ Fin 1) := by
      rw [← Cardinal.eq]; simpa using hmk1
    obtain ⟨e⟩ := hbij
    exact ⟨{ default := e.symm 0, uniq := fun c => by rw [← e.symm_apply_apply c]; congr 1; exact Fin.eq_zero _ }⟩
  obtain ⟨uInst⟩ := huniq
  let c0 : EvenComp A := uInst.default
  let rep : X := (Quotient.out c0).1
  have hrep_even : ¬ IsOddVertex A rep := (Quotient.out c0).2
  have hconn_all : ∀ x : X, ¬ IsOddVertex A x → AConnected A rep x := by
    intro x hx
    have heq : Quotient.mk (evenCompSetoid A) ⟨rep, hrep_even⟩ =
               Quotient.mk (evenCompSetoid A) ⟨x, hx⟩ := by
      rw [Quotient.out_eq c0]
      exact (uInst.uniq _).symm
    exact Quotient.exact heq
  -- For any g ∈ E'(X) with edgeSet g = A, g - f ∈ dirH A
  have hg_sub_dir : ∀ g : X → ℝ, edgeSet g = A → (fun x => g x - f x) ∈ dirH A := by
    intro g hgA
    have hgH : g ∈ affineH A := by rw [← hgA]; exact show edgeSet g ⊆ edgeSet g from subset_rfl
    have hfH : f ∈ affineH A := hAsub
    exact affineH_sub_mem_dirH hgH hfH
  have hg0_ne_f : g0 ≠ f := by
    intro heq
    rw [← heq, hg0A, hArk1] at hf0
    exact one_ne_zero hf0
  have hg0_rep_ne : g0 rep - f rep ≠ 0 := by
    intro h0
    apply hg0_ne_f
    funext x
    have hv := hg_sub_dir g0 hg0A
    by_cases hx : IsOddVertex A x
    · have := dirH_eq_zero_of_odd hv hx; linarith
    · obtain ⟨b, hb⟩ := hconn_all x hx
      have hev := dirH_eval_of_path hv hb
      cases b <;> simp [h0] at hev <;> linarith
  -- Choose base point x1 in the even component so that g0 x1 - f x1 > 0
  have hex_pos : ∃ x1 : X, ¬ IsOddVertex A x1 ∧ 0 < g0 x1 - f x1 := by
    rcases lt_or_gt_of_ne hg0_rep_ne with hlt | hgt
    · obtain ⟨w, hw⟩ := hg0E.2 rep
      rw [hg0A] at hw
      have hw_even : ¬ IsOddVertex A w := fun how =>
        hrep_even (isOddVertex_of_connected ⟨true, APathParity.step (APathParity.refl w) (by rwa [Sym2.eq_swap])⟩ how)
      have hv := hg_sub_dir g0 hg0A rep w hw
      exact ⟨w, hw_even, by linarith⟩
    · exact ⟨rep, hrep_even, hgt⟩
  obtain ⟨x1, hx1_even, hx1_pos⟩ := hex_pos
  have hx1_conn : ∀ x : X, ¬ IsOddVertex A x → AConnected A x1 x := fun x hx =>
    aConnected_trans (aConnected_symm (hconn_all x1 hx1_even)) (hconn_all x hx)
  let X1 : Set X := {x | ¬ IsOddVertex A x ∧ APathParity A x1 x false}
  let Xm1 : Set X := {x | ¬ IsOddVertex A x ∧ APathParity A x1 x true}
  have hX1_ne : X1.Nonempty := ⟨x1, hx1_even, APathParity.refl x1⟩
  have hXm1_ne : Xm1.Nonempty := by
    obtain ⟨w, hw⟩ := hg0E.2 x1
    rw [hg0A] at hw
    have hw_even : ¬ IsOddVertex A w := fun how =>
      hx1_even (isOddVertex_of_connected ⟨true, APathParity.step (APathParity.refl w) (by rwa [Sym2.eq_swap])⟩ how)
    exact ⟨w, hw_even, APathParity.step (APathParity.refl x1) hw⟩
  have hdisj : Disjoint X1 Xm1 := by
    rw [Set.disjoint_left]
    intro x hx1 hxm1
    exact Bool.noConfusion (evenVertex_parity_unique hx1_even hx1.2 hxm1.2)
  have hcov : ∀ x : X, ¬ IsOddVertex A x → x ∈ X1 ∨ x ∈ Xm1 := by
    intro x hx
    obtain ⟨b, hb⟩ := hx1_conn x hx
    cases b
    · exact Or.inl ⟨hx, hb⟩
    · exact Or.inr ⟨hx, hb⟩
  have hno_X1 : ∀ x ∈ X1, ∀ y ∈ X1, s(x, y) ∉ A := by
    intro x hx y hy hxy
    have hodd : APathParity A x1 y true := APathParity.step hx.2 hxy
    exact Bool.noConfusion (evenVertex_parity_unique hx1_even hodd hy.2)
  have hno_Xm1 : ∀ x ∈ Xm1, ∀ y ∈ Xm1, s(x, y) ∉ A := by
    intro x hx y hy hxy
    have hev : APathParity A x1 y false := by simpa using APathParity.step hx.2 hxy
    exact Bool.noConfusion (evenVertex_parity_unique hx1_even hev hy.2)
  refine ⟨X1, Xm1, hX1_ne, hXm1_ne, hdisj, fun _ h => h.1, fun _ h => h.1, hcov, hno_X1, hno_Xm1, ?_⟩
  intro g hgE hgA
  let gE : ExtremalSpace X := ⟨g, extremalPrime_subset_extremal hgE⟩
  let fE : ExtremalSpace X := ⟨f, extremalPrime_subset_extremal hfE⟩
  let r : ℝ := dist gE fE
  have hv := hg_sub_dir g hgA
  have hg_eval : ∀ x : X,
      (x ∈ X1 → g x - f x = g x1 - f x1) ∧
      (x ∈ Xm1 → g x - f x = -(g x1 - f x1)) ∧
      (x ∉ X1 → x ∉ Xm1 → g x - f x = 0) := by
    intro x
    refine ⟨fun hx => by simpa using dirH_eval_of_path hv hx.2,
            fun hx => by simpa using dirH_eval_of_path hv hx.2,
            fun h1 h2 => ?_⟩
    have hodd : IsOddVertex A x := by
      by_contra heven
      rcases hcov x heven with hx1' | hxm1'
      · exact h1 hx1'
      · exact h2 hxm1'
    exact dirH_eq_zero_of_odd hv hodd
  have hr_eq : r = |g x1 - f x1| := by
    apply le_antisymm
    · dsimp only [r]
      rw [dist_extremal_def]
      apply ciSup_le
      intro x
      by_cases h1 : x ∈ X1
      · rw [(hg_eval x).1 h1]
      · by_cases h2 : x ∈ Xm1
        · rw [(hg_eval x).2.1 h2, abs_neg]
        · rw [(hg_eval x).2.2 h1 h2, abs_zero]; exact abs_nonneg _
    · exact abs_sub_le_dist_extremal gE fE x1
  have hg_ne_f : g ≠ f := by
    intro heq
    rw [← heq, hgA, hArk1] at hf0
    exact one_ne_zero hf0
  have hr_pos : 0 < r := dist_pos.mpr (fun heq => hg_ne_f (congrArg Subtype.val heq))
  -- Prove g x1 - f x1 > 0 (cannot be negative, else convex combination of g and g0 equals f, contradicting rank 0!)
  have hg_pos : 0 < g x1 - f x1 := by
    by_contra hle
    push_neg at hle
    have hg_neg : g x1 - f x1 < 0 := by
      have hne : g x1 - f x1 ≠ 0 := by intro h0; rw [h0, abs_zero] at hr_eq; linarith
      exact lt_of_le_of_ne hle hne
    let a : ℝ := g0 x1 - f x1
    let b : ℝ := f x1 - g x1
    have ha : 0 < a := hx1_pos
    have hb : 0 < b := by linarith
    let lam : ℝ := a / (a + b)
    have hlam0 : 0 < lam := div_pos ha (by linarith)
    have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hab_ne : a + b ≠ 0 := by linarith
    have hcomb_ab : (1 - lam) * a + lam * (-b) = 0 := by
      simp only [lam]; field_simp; ring
    have hcomb : (fun x => (1 - lam) * g0 x + lam * g x) = f := by
      funext x
      have hv0 := hg_sub_dir g0 hg0A
      by_cases h1 : x ∈ X1
      · have e0 : g0 x - f x = a := by simpa [a] using dirH_eval_of_path hv0 h1.2
        have eg : g x - f x = -b := by have := (hg_eval x).1 h1; simp only [b]; linarith
        have hlin : (1 - lam) * (g0 x - f x) + lam * (g x - f x) = 0 := by rw [e0, eg]; exact hcomb_ab
        linarith
      · by_cases h2 : x ∈ Xm1
        · have e0 : g0 x - f x = -a := by simpa [a] using dirH_eval_of_path hv0 h2.2
          have eg : g x - f x = b := by have := (hg_eval x).2.1 h2; simp only [b]; linarith
          have hlin : (1 - lam) * (g0 x - f x) + lam * (g x - f x) = 0 := by
            rw [e0, eg]; linear_combination -hcomb_ab
          linear_combination hlin
        · have hodd : IsOddVertex A x := by
            by_contra hev
            rcases hcov x hev with hx1' | hxm1'
            · exact h1 hx1'
            · exact h2 hxm1'
          have e0 : g0 x - f x = 0 := dirH_eq_zero_of_odd hv0 hodd
          have eg : g x - f x = 0 := (hg_eval x).2.2 h1 h2
          linear_combination (1 - lam) * e0 + lam * eg
    have hA_eq := (prove_claim_14 X).1 g0 g lam hg0E hgE hlam0 hlam1 |>.2.1
    rw [hcomb, hg0A, hgA, Set.inter_self] at hA_eq
    rw [hA_eq, hArk1] at hf0
    exact one_ne_zero hf0
  have hr_eq' : g x1 - f x1 = r := by rw [hr_eq, abs_of_pos hg_pos]
  refine ⟨hr_pos, fun x hx => ?_, fun x hx => ?_, fun x h1 h2 => ?_⟩
  · have h1 := (hg_eval x).1 hx; change g x = f x + r; linarith
  · have h1 := (hg_eval x).2.1 hx; change g x = f x - r; linarith
  · have h1 := (hg_eval x).2.2 h1 h2; linarith

/-!
Claim 21 (Proposition 5.6)
-/
def claim_21 : Prop :=
  ∀ (X : Type) [MetricSpace X] (v : X),
    (coneFamily v).Finite →
    let Av : Set (Sym2 X) := edgeSet (fun x => dist x v)
    let c : ℕ := (coneFamily v).ncard
    (∀ A ∈ AdmissibleSet X, A ⊆ Av → ∃ n : ℕ, edgeRank A = (n : ENat) ∧ (n : ℝ) ≤ (c : ℝ) / 2) ∧
    ({A : Set (Sym2 X) | A ∈ AdmissibleSet X ∧ A ⊆ Av ∧ edgeRank A = 1}.Finite ∧
     {A : Set (Sym2 X) | A ∈ AdmissibleSet X ∧ A ⊆ Av ∧ edgeRank A = 1}.ncard ≤ 2 ^ (c - 1) - 1)

theorem prove_claim_21 : claim_21 := by
  intro X _ v hCfin
  haveI : Nonempty X := ⟨v⟩
  let Av : Set (Sym2 X) := edgeSet (fun x => dist x v)
  have hdvE : (fun x : X => dist x v) ∈ ExtremalPrimeSet X :=
    ⟨(dist_fun_mem_extremal v).1, fun x => ⟨v, by simp [dist_self]⟩⟩
  have hdv0 : edgeRank Av = 0 := by
    rw [edgeRank_eq_mk_evenComp]
    have hemp : IsEmpty (EvenComp Av) := by
      refine ⟨fun c => ?_⟩
      let u := Quotient.out c
      have huv : s(u.1, v) ∈ Av := by simp [Av, dist_self]
      have hvv : s(v, v) ∈ Av := by simp [Av, dist_self]
      have hodd : IsOddVertex Av u.1 := by
        have p1 : APathParity Av u.1 v true := APathParity.step (APathParity.refl u.1) huv
        have p2 : APathParity Av v v true := APathParity.step (APathParity.refl v) hvv
        have p3 : APathParity Av v u.1 true := APathParity.step (APathParity.refl v) (by rwa [Sym2.eq_swap])
        simpa [IsOddVertex] using aPathParity_trans (aPathParity_trans p1 p2) p3
      exact u.2 hodd
    simp [Cardinal.mk_eq_zero]
  -- Core fact: if A ∈ AdmissibleSet X with A ⊆ Av, and C(x, v) = C(x', v), then x and x' are connected by an even A-path of length 2!
  have hsame_cone : ∀ {A : Set (Sym2 X)}, A ∈ AdmissibleSet X → A ⊆ Av →
      ∀ x x' : X, metricCone x v = metricCone x' v → APathParity A x x' false := by
    intro A hA hAsub x x' hceq
    obtain ⟨g, hgE, rfl⟩ := hA
    obtain ⟨y, hy⟩ := hgE.2 x
    obtain ⟨y', hy'⟩ := hgE.2 x'
    have hvy : v ∈ metricInterval x y := by
      have : dist x v + dist y v = dist x y := hAsub hy
      rw [dist_comm y v] at this; exact this
    have hvy' : v ∈ metricInterval x' y' := by
      have : dist x' v + dist y' v = dist x' y' := hAsub hy'
      rw [dist_comm y' v] at this; exact this
    have hcross := prove_claim_18 X g x y x' y' hgE.1 hy hy' (Or.inr (Or.inr (Or.inr ⟨v, ⟨hvy, hvy'⟩, hceq⟩)))
    have p1 : APathParity (edgeSet g) x y' true := APathParity.step (APathParity.refl x) hcross.1
    have p2 : APathParity (edgeSet g) y' x' true := APathParity.step (APathParity.refl y') (by rwa [Sym2.eq_swap])
    simpa using aPathParity_trans p1 p2
  constructor
  · intro A hA hAsub
    obtain ⟨g, hgE, rfl⟩ := hA
    let uRep : EvenComp (edgeSet g) → X := fun c => (Quotient.out c).1
    have huEven : ∀ c : EvenComp (edgeSet g), ¬ IsOddVertex (edgeSet g) (uRep c) :=
      fun c => (Quotient.out c).2
    choose wRep hwRep using (fun c : EvenComp (edgeSet g) => hgE.2 (uRep c))
    let pt : EvenComp (edgeSet g) × Bool → X := fun p => if p.2 then wRep p.1 else uRep p.1
    let φ : EvenComp (edgeSet g) × Bool → coneFamily v := fun p => ⟨metricCone (pt p) v, ⟨pt p, rfl⟩⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨c1, b1⟩ ⟨c2, b2⟩ heq
      have hceq : metricCone (pt (c1, b1)) v = metricCone (pt (c2, b2)) v := congrArg Subtype.val heq
      have hpath : APathParity (edgeSet g) (pt (c1, b1)) (pt (c2, b2)) false :=
        hsame_cone ⟨g, hgE, rfl⟩ hAsub _ _ hceq
      by_cases hc : c1 = c2
      · subst hc
        cases b1 <;> cases b2
        · rfl
        · exfalso
          have h1 : APathParity (edgeSet g) (uRep c1) (wRep c1) false := hpath
          have h2 : APathParity (edgeSet g) (wRep c1) (uRep c1) true :=
            APathParity.step (APathParity.refl _) (by rw [Sym2.eq_swap]; exact hwRep c1)
          exact huEven c1 (by simpa [IsOddVertex] using aPathParity_trans h1 h2)
        · exfalso
          have h1 : APathParity (edgeSet g) (wRep c1) (uRep c1) false := hpath
          have h2 : APathParity (edgeSet g) (uRep c1) (wRep c1) true :=
            APathParity.step (APathParity.refl _) (hwRep c1)
          exact huEven c1 (by simpa [IsOddVertex] using aPathParity_trans h2 h1)
        · rfl
      · exfalso
        have hconn1 : AConnected (edgeSet g) (uRep c1) (pt (c1, b1)) := by
          cases b1
          · exact aConnected_refl _ _
          · exact ⟨true, APathParity.step (APathParity.refl _) (hwRep c1)⟩
        have hconn2 : AConnected (edgeSet g) (pt (c2, b2)) (uRep c2) := by
          cases b2
          · exact aConnected_refl _ _
          · exact ⟨true, APathParity.step (APathParity.refl _) (by
              change s(wRep c2, uRep c2) ∈ edgeSet g
              rw [Sym2.eq_swap]; exact hwRep c2)⟩
        have hconn := aConnected_trans hconn1 (aConnected_trans ⟨false, hpath⟩ hconn2)
        have : c1 = c2 := by rw [← Quotient.out_eq c1, ← Quotient.out_eq c2]; exact Quotient.sound hconn
        exact hc this
    haveI : Fintype (coneFamily v) := hCfin.fintype
    haveI : Finite (EvenComp (edgeSet g) × Bool) := Finite.of_injective φ hφ_inj
    haveI : Finite (EvenComp (edgeSet g)) :=
      Finite.of_injective (fun c => (c, false)) (fun _ _ h => (Prod.mk.inj h).1)
    haveI : Fintype (EvenComp (edgeSet g)) := Fintype.ofFinite _
    have hcard : Fintype.card (EvenComp (edgeSet g) × Bool) ≤ Fintype.card (coneFamily v) :=
      Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_prod, Fintype.card_bool] at hcard
    have hncard : Fintype.card (coneFamily v) = (coneFamily v).ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [hncard] at hcard
    refine ⟨Fintype.card (EvenComp (edgeSet g)), ?_, ?_⟩
    · rw [edgeRank_eq_mk_evenComp, Cardinal.mk_fintype, map_natCast]
    · have hle : (2 * Fintype.card (EvenComp (edgeSet g)) : ℝ) ≤ ((coneFamily v).ncard : ℝ) := by
        exact_mod_cast (by omega : 2 * Fintype.card (EvenComp (edgeSet g)) ≤ (coneFamily v).ncard)
      linarith
  · -- Part (2): at most 2^(|C(v)| - 1) - 1 sets A <= Av with rk(A) = 1
    let A1Set : Set (Set (Sym2 X)) := {A | A ∈ AdmissibleSet X ∧ A ⊆ Av ∧ edgeRank A = 1}
    let Csub : Set (Set X) := coneFamily v \ {metricCone v v}
    have hCsub_fin : Csub.Finite := hCfin.subset Set.diff_subset
    have hvv_mem : metricCone v v ∈ coneFamily v := ⟨v, rfl⟩
    have hCsub_card : Csub.ncard = (coneFamily v).ncard - 1 := by
      have hins : insert (metricCone v v) Csub = coneFamily v := by
        ext S; by_cases hS : S = metricCone v v <;> simp [Csub, hS, hvv_mem]
      have hnot : metricCone v v ∉ Csub := fun h => h.2 rfl
      have hcard := Set.ncard_insert_of_notMem hnot hCsub_fin
      rw [hins] at hcard
      omega
    -- Target set: non-empty subsets of Csub
    let Target : Set (Set (Set X)) := {T | T ⊆ Csub ∧ T.Nonempty}
    have hTarget_fin : Target.Finite := (hCsub_fin.powerset).subset (fun _ h => h.1)
    have hTarget_card : Target.ncard = 2 ^ Csub.ncard - 1 := by
      have hins : insert (∅ : Set (Set X)) Target = Set.powerset Csub := by
        ext T; by_cases hT : T = ∅ <;> simp [Target, hT, Set.nonempty_iff_ne_empty]
      have hnot : (∅ : Set (Set X)) ∉ Target := fun h => h.2.ne_empty rfl
      have hcard := Set.ncard_insert_of_notMem hnot hTarget_fin
      rw [hins] at hcard
      have hpow : (Set.powerset Csub).ncard = 2 ^ Csub.ncard := by
        haveI : Fintype Csub := hCsub_fin.fintype
        haveI : Fintype (Set.powerset Csub) := hCsub_fin.powerset.fintype
        let e : Set.powerset Csub ≃ Set Csub :=
          { toFun := fun s => {c : Csub | c.1 ∈ s.1}
            invFun := fun t => ⟨Subtype.val '' t, by rintro _ ⟨c, _, rfl⟩; exact c.2⟩
            left_inv := fun s => Subtype.ext (by
              ext a
              constructor
              · rintro ⟨c, hc, rfl⟩; exact hc
              · intro ha; exact ⟨⟨a, s.2 ha⟩, ha, rfl⟩)
            right_inv := fun t => by ext c; simp }
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
            ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
            Fintype.card_congr e, Fintype.card_set]
      omega
    -- Construct injection S : A1Set -> Target
    have hpart : ∀ A : A1Set, ∃ (X1 Xm1 : Set X),
        X1.Nonempty ∧ Xm1.Nonempty ∧ Disjoint X1 Xm1 ∧
        (∀ x ∈ X1, ¬ IsOddVertex A.1 x) ∧
        (∀ x ∈ Xm1, ¬ IsOddVertex A.1 x) ∧
        (∀ x : X, ¬ IsOddVertex A.1 x → x ∈ X1 ∨ x ∈ Xm1) ∧
        (∀ x ∈ X1, ∀ y ∈ X1, s(x, y) ∉ A.1) ∧
        (∀ x ∈ Xm1, ∀ y ∈ Xm1, s(x, y) ∉ A.1) ∧
        (∀ (g : X → ℝ) (hgE : g ∈ ExtremalPrimeSet X), edgeSet g = A.1 →
          let gE : ExtremalSpace X := ⟨g, extremalPrime_subset_extremal hgE⟩
          let dvE : ExtremalSpace X := ⟨fun x => dist x v, dist_fun_mem_extremal v⟩
          let r : ℝ := dist gE dvE
          0 < r ∧
          (∀ x ∈ X1, g x = dist x v + r) ∧
          (∀ x ∈ Xm1, g x = dist x v - r) ∧
          (∀ x : X, x ∉ X1 → x ∉ Xm1 → g x = dist x v)) :=
      fun A => rank1_partition_unique hdvE hdv0 A.2.1 A.2.2.1 A.2.2.2
    choose X1 Xm1 hX1ne hXm1ne hDisj hX1ev hXm1ev hCov hNoX1 hNoXm1 hEval using hpart
    let Smap : A1Set → Set (Set X) := fun A => {U | ∃ x ∈ Xm1 A, U = metricCone x v}
    have hSmap_mem : ∀ A : A1Set, Smap A ∈ Target := by
      intro A
      obtain ⟨g, hgE, hgA⟩ := A.2.1
      have hEv := hEval A g hgE hgA
      have hv_in_X1 : v ∈ X1 A := by
        -- g(v) = ||g - d_v||_infty = r > 0 = d_v(v) + r!
        let gE : ExtremalSpace X := ⟨g, extremalPrime_subset_extremal hgE⟩
        let dvE : ExtremalSpace X := ⟨fun x => dist x v, dist_fun_mem_extremal v⟩
        have hgv : g v = dist gE dvE := (dist_extremal_embedX gE v).symm
        by_contra hvnot
        by_cases hvm : v ∈ Xm1 A
        · have := hEv.2.2.1 v hvm; rw [dist_self, zero_sub] at this; linarith [hEv.1]
        · have := hEv.2.2.2 v hvnot hvm; rw [dist_self] at this; linarith [hEv.1]
      refine ⟨?_, ?_⟩
      · rintro U ⟨x, hx, rfl⟩
        refine ⟨⟨x, rfl⟩, ?_⟩
        intro hvv
        have hpath := hsame_cone A.2.1 A.2.2.1 x v hvv
        -- Even path between x ∈ Xm1 A and v ∈ X1 A is impossible!
        have hg_dir := affineH_sub_mem_dirH (g := g) (h := fun z => dist z v)
          (by rw [← hgA]; exact show edgeSet g ⊆ edgeSet g from subset_rfl) A.2.2.1
        have heq := dirH_eval_of_path hg_dir hpath
        simp only [Bool.false_eq_true, ↓reduceIte] at heq
        have h1 := hEv.2.1 v hv_in_X1
        have h2 := hEv.2.2.1 x hx
        linarith [hEv.1]
      · obtain ⟨x, hx⟩ := hXm1ne A
        exact ⟨metricCone x v, x, hx, rfl⟩
    have hSmap_inj : Function.Injective Smap := by
      intro A B hAB
      obtain ⟨gA, hgAE, hgAA⟩ := A.2.1
      obtain ⟨gB, hgBE, hgBA⟩ := B.2.1
      have hEvA := hEval A gA hgAE hgAA
      have hEvB := hEval B gB hgBE hgBA
      have hXm1_char : ∀ (C : A1Set) (x : X), x ∈ Xm1 C ↔ metricCone x v ∈ Smap C := by
        intro C x
        constructor
        · intro hx; exact ⟨x, hx, rfl⟩
        · rintro ⟨x', hx', hceq⟩
          have hpath := hsame_cone C.2.1 C.2.2.1 x x' hceq
          obtain ⟨gC, hgCE, hgCA⟩ := C.2.1
          have hEvC := hEval C gC hgCE hgCA
          have hg_dir := affineH_sub_mem_dirH (g := gC) (h := fun z => dist z v)
            (by rw [← hgCA]; exact show edgeSet gC ⊆ edgeSet gC from subset_rfl) C.2.2.1
          have heq := dirH_eval_of_path hg_dir hpath
          simp only [Bool.false_eq_true, ↓reduceIte] at heq
          have h2 := hEvC.2.2.1 x' hx'
          by_contra hxnot
          by_cases hx1 : x ∈ X1 C
          · have h1 := hEvC.2.1 x hx1; linarith [hEvC.1]
          · have h1 := hEvC.2.2.2 x hx1 hxnot; linarith [hEvC.1]
      have hXm1_eq : Xm1 A = Xm1 B := by
        ext x; rw [hXm1_char A x, hXm1_char B x, hAB]
      have hX1_char : ∀ (C : A1Set) (y : X), y ∈ X1 C ↔ ∃ x ∈ Xm1 C, s(x, y) ∈ Av := by
        intro C y
        obtain ⟨gC, hgCE, hgCA⟩ := C.2.1
        have hEvC := hEval C gC hgCE hgCA
        constructor
        · intro hy
          obtain ⟨x, hx⟩ := hgCE.2 y
          rw [hgCA] at hx
          have hx_even : ¬ IsOddVertex C.1 x := fun hox =>
            hX1ev C y hy (isOddVertex_of_connected ⟨true, APathParity.step (APathParity.refl x) (by rwa [Sym2.eq_swap])⟩ hox)
          have hxm1 : x ∈ Xm1 C := by
            rcases hCov C x hx_even with hx1 | hxm
            · exact (hNoX1 C x hx1 y hy (by rwa [Sym2.eq_swap])).elim
            · exact hxm
          exact ⟨x, hxm1, C.2.2.1 (by rwa [Sym2.eq_swap])⟩
        · rintro ⟨x, hx, hxyAv⟩
          have hd : dist x v + dist y v = dist x y := hxyAv
          have hgxy : dist x y ≤ gC x + gC y := hgCE.1 x y
          have hgx := hEvC.2.2.1 x hx
          by_contra hynot
          by_cases hym : y ∈ Xm1 C
          · have hgy := hEvC.2.2.1 y hym; linarith [hEvC.1]
          · have hgy := hEvC.2.2.2 y hynot hym; linarith [hEvC.1]
      have hX1_eq : X1 A = X1 B := by
        ext y; rw [hX1_char A y, hX1_char B y, hXm1_eq]
      -- Recover A = B from X1 and Xm1
      have hEdge_char : ∀ (C : A1Set) (x y : X), s(x, y) ∈ C.1 ↔
          s(x, y) ∈ Av ∧ ((x ∈ X1 C ∧ y ∈ Xm1 C) ∨ (x ∈ Xm1 C ∧ y ∈ X1 C) ∨
            (x ∉ X1 C ∧ x ∉ Xm1 C ∧ y ∉ X1 C ∧ y ∉ Xm1 C)) := by
        intro C x y
        obtain ⟨gC, hgCE, hgCA⟩ := C.2.1
        have hEvC := hEval C gC hgCE hgCA
        constructor
        · intro hxy
          refine ⟨C.2.2.1 hxy, ?_⟩
          have hge : gC x + gC y = dist x y := by rw [← hgCA] at hxy; exact hxy
          have hdv : dist x v + dist y v = dist x y := C.2.2.1 hxy
          by_cases hx1 : x ∈ X1 C <;> by_cases hxm : x ∈ Xm1 C <;>
          by_cases hy1 : y ∈ X1 C <;> by_cases hym : y ∈ Xm1 C
          all_goals
            try (exfalso; exact Set.disjoint_left.mp (hDisj C) hx1 hxm)
            try (exfalso; exact Set.disjoint_left.mp (hDisj C) hy1 hym)
          · exfalso; linarith [hEvC.1, hEvC.2.1 x hx1, hEvC.2.1 y hy1]
          · exact Or.inl ⟨hx1, hym⟩
          · exfalso; linarith [hEvC.1, hEvC.2.1 x hx1, hEvC.2.2.2 y hy1 hym]
          · exact Or.inr (Or.inl ⟨hxm, hy1⟩)
          · exfalso; linarith [hEvC.1, hEvC.2.2.1 x hxm, hEvC.2.2.1 y hym]
          · exfalso; linarith [hEvC.1, hEvC.2.2.1 x hxm, hEvC.2.2.2 y hy1 hym]
          · exfalso; linarith [hEvC.1, hEvC.2.2.2 x hx1 hxm, hEvC.2.1 y hy1]
          · exfalso; linarith [hEvC.1, hEvC.2.2.2 x hx1 hxm, hEvC.2.2.1 y hym]
          · exact Or.inr (Or.inr ⟨hx1, hxm, hy1, hym⟩)
        · rintro ⟨hxyAv, hcases⟩
          have hdv : dist x v + dist y v = dist x y := hxyAv
          rw [← hgCA, mem_edgeSet_iff]
          rcases hcases with ⟨hx1, hym⟩ | ⟨hxm, hy1⟩ | ⟨hx1, hxm, hy1, hym⟩
          · linarith [hEvC.2.1 x hx1, hEvC.2.2.1 y hym]
          · linarith [hEvC.2.2.1 x hxm, hEvC.2.1 y hy1]
          · linarith [hEvC.2.2.2 x hx1 hxm, hEvC.2.2.2 y hy1 hym]
      apply Subtype.ext
      ext e
      induction e using Sym2.ind with
      | _ x y => rw [hEdge_char A x y, hEdge_char B x y, hX1_eq, hXm1_eq]
    let Sfun : A1Set → Target := fun A => ⟨Smap A, hSmap_mem A⟩
    have hSfun_inj : Function.Injective Sfun := fun A B h => hSmap_inj (congrArg Subtype.val h)
    haveI : Fintype Target := hTarget_fin.fintype
    haveI : Finite A1Set := Finite.of_injective Sfun hSfun_inj
    have hA1_fin : A1Set.Finite := Set.finite_coe_iff.mp ‹Finite A1Set›
    refine ⟨hA1_fin, ?_⟩
    haveI : Fintype A1Set := hA1_fin.fintype
    have hcard := Fintype.card_le_of_injective Sfun hSfun_inj
    have h1 : Fintype.card A1Set = A1Set.ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have h2 : Fintype.card Target = Target.ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [h1, h2, hTarget_card, hCsub_card] at hcard
    exact hcard

/-!
Helper for discretely geodesic spaces with beta-stable intervals: existence of close point in interval.
-/

lemma exists_in_interval_of_beta_stable {X : Type} [MetricSpace X] {β : ℝ}
    (hDG : IsDiscretelyGeodesic X) (hStab : HasBetaStableIntervals X β)
    {x y y' v : X} (hdyy' : dist y y' = 1) (hv : v ∈ metricInterval x y) :
    ∃ v' ∈ metricInterval x y', dist v v' ≤ β := by
  have hH := hStab.2 x y y' hdyy'
  have hinf : Metric.infEDist v (metricInterval x y') ≤ ENNReal.ofReal β :=
    le_trans (Metric.infEDist_le_hausdorffEDist_of_mem hv) hH
  -- Since metric is integer-valued and metricInterval x y' is nonempty (contains y'), minimum distance is attained!
  let S : Set ℕ := {n | ∃ v' ∈ metricInterval x y', dist v v' = (n : ℝ)}
  have hSne : S.Nonempty := by
    obtain ⟨n, _, hdn, _⟩ := hDG.2 v y'
    refine ⟨n, y', ?_, hdn⟩
    simp [metricInterval, dist_self]
  classical
  let nmin : ℕ := Nat.find hSne
  obtain ⟨v', hv'I, hv'd⟩ := Nat.find_spec hSne
  refine ⟨v', hv'I, ?_⟩
  have hle_inf : ENNReal.ofReal (nmin : ℝ) ≤ Metric.infEDist v (metricInterval x y') := by
    rw [Metric.le_infEDist]
    intro w hw
    obtain ⟨nw, _, hnw, _⟩ := hDG.2 v w
    have hmin_le : nmin ≤ nw := Nat.find_min' hSne ⟨w, hw, hnw⟩
    rw [edist_dist, hnw]
    exact ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr hmin_le)
  have hle_beta : ENNReal.ofReal (nmin : ℝ) ≤ ENNReal.ofReal β := le_trans hle_inf hinf
  rw [hv'd]
  exact (ENNReal.ofReal_le_ofReal_iff hStab.1).mp hle_beta

/-!
Claim 22 (Lemma 5.8)
-/
def claim_22 : Prop :=
  ∀ (X : Type) [MetricSpace X] (β : ℝ),
    IsDiscretelyGeodesic X → HasBetaStableIntervals X β →
    ∀ x x' v : X,
      ((∀ u ∈ Metric.closedBall v β, dist x u - dist x v ≤ dist x' u - dist x' v) →
        metricCone x v ⊆ metricCone x' v) ∧
      ((∀ u ∈ Metric.closedBall v β, dist x u - dist x v = dist x' u - dist x' v) →
        metricCone x v = metricCone x' v)

theorem prove_claim_22 : claim_22 := by
  intro X _ β hDG hStab x x' v
  have hsub : ∀ a b : X,
      (∀ u ∈ Metric.closedBall v β, dist a u - dist a v ≤ dist b u - dist b v) →
      metricCone a v ⊆ metricCone b v := by
    intro a b hF
    have hind : ∀ l : ℕ, ∀ y : X, dist v y = (l : ℝ) → y ∈ metricCone a v → y ∈ metricCone b v := by
      intro l
      induction l with
      | zero =>
        intro y hy _
        have heq : v = y := eq_of_dist_eq_zero (by simpa using hy)
        subst heq
        simp [metricCone, metricInterval, dist_self]
      | succ k ih =>
        intro y hy hyC
        obtain ⟨n, γ, hdn, hγ0, hγn, hγIso⟩ := hDG.2 v y
        have hnk : n = k + 1 := Nat.cast_injective (by rw [← hdn, hy])
        subst hnk
        let y' : X := γ ⟨k, (Nat.lt_succ_self (k + 1)).trans_le' (Nat.le_succ k)⟩
        have hdy' : dist v y' = (k : ℝ) := by
          calc dist v y' = dist (γ ⟨0, Nat.zero_lt_succ _⟩) (γ ⟨k, _⟩) := by rw [hγ0]
            _ = |(0 : ℝ) - (k : ℝ)| := by simpa using hγIso ⟨0, Nat.zero_lt_succ _⟩ ⟨k, _⟩
            _ = (k : ℝ) := by rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
        have hdy'y : dist y' y = 1 := by
          calc dist y' y = dist (γ ⟨k, _⟩) (γ ⟨k + 1, Nat.lt_succ_self _⟩) := by rw [hγn]
            _ = |(k : ℝ) - ((k + 1 : ℕ) : ℝ)| := by simpa using hγIso ⟨k, _⟩ ⟨k + 1, Nat.lt_succ_self _⟩
            _ = 1 := by push_cast; ring_nf; norm_num
        have hy'C : y' ∈ metricCone a v := by
          have h1 : dist a v + dist v y = dist a y := hyC
          have h2 : dist a y ≤ dist a y' + dist y' y := dist_triangle a y' y
          have h3 : dist a y' ≤ dist a v + dist v y' := dist_triangle a v y'
          change dist a v + dist v y' = dist a y'
          push_cast at hy
          linarith
        have hy'C' : y' ∈ metricCone b v := ih y' hdy' hy'C
        obtain ⟨u, huI, huv⟩ := exists_in_interval_of_beta_stable hDG hStab hdy'y hy'C'
        have huB : u ∈ Metric.closedBall v β := by
          rw [Metric.mem_closedBall, dist_comm]; exact huv
        have hFu := hF u huB
        have htri : dist a y ≤ dist a u + dist u y := dist_triangle a u y
        have htri' : dist b y ≤ dist b v + dist v y := dist_triangle b v y
        have huI' : dist b u + dist u y = dist b y := huI
        have hxv : dist a v + dist v y = dist a y := hyC
        change dist b v + dist v y = dist b y
        linarith
    intro y hyC
    obtain ⟨l, _, hdl, _⟩ := hDG.2 v y
    exact hind l y hdl hyC
  refine ⟨hsub x x', ?_⟩
  intro heq
  exact Set.Subset.antisymm
    (hsub x x' (fun u hu => le_of_eq (heq u hu)))
    (hsub x' x (fun u hu => le_of_eq (heq u hu).symm))

/-!
Claim 23 (Lemma 5.11)
-/
def claim_23 : Prop :=
  ∀ (X : Type) [MetricSpace X] (β : ℝ),
    IsDiscretelyGeodesic X → HasBetaStableIntervals X β →
    ∀ x y z : X, ∃ v ∈ metricInterval x y, dist z v ≤ β * (2 * Metric.gromovProduct z x y)

theorem prove_claim_23 : claim_23 := by
  intro X _ β hDG hStab x y z
  have hind : ∀ N : ℕ, ∀ z : X, dist z x + dist z y - dist x y = (N : ℝ) →
      ∃ v ∈ metricInterval x y, dist z v ≤ β * (N : ℝ) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro z hN
      by_cases hN0 : N = 0
      · subst hN0
        refine ⟨z, ?_, ?_⟩
        · change dist x z + dist z y = dist x y
          rw [dist_comm x z]
          simp only [Nat.cast_zero] at hN
          linarith
        · simp [dist_self]
      · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
        obtain ⟨m, γ, hdm, hγ0, hγm, hγIso⟩ := hDG.2 z y
        -- Find largest k ≤ m such that z ∈ metricInterval x (γ k)
        let good : ℕ → Prop := fun k => ∃ hk : k ≤ m, z ∈ metricInterval x (γ ⟨k, Nat.lt_succ_of_le hk⟩)
        have hgood0 : good 0 := ⟨Nat.zero_le m, by
          change dist x z + dist z (γ ⟨0, _⟩) = dist x (γ ⟨0, _⟩)
          rw [hγ0, dist_self, add_zero]⟩
        have hnotgoodm : ¬ good m := by
          rintro ⟨_, hzm⟩
          change dist x z + dist z (γ ⟨m, _⟩) = dist x (γ ⟨m, _⟩) at hzm
          rw [hγm, dist_comm x z] at hzm
          have hNr : (N : ℝ) = 0 := by linarith
          exact hN0 (Nat.cast_eq_zero.mp hNr)
        -- Take maximum k in Finset.range (m + 1) satisfying good k
        classical
        let Sfin : Finset ℕ := (Finset.range (m + 1)).filter good
        have hSfin_ne : Sfin.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m), hgood0⟩⟩
        let k : ℕ := Sfin.max' hSfin_ne
        have hk_mem : k ∈ Sfin := Finset.max'_mem Sfin hSfin_ne
        have hk_good : good k := (Finset.mem_filter.mp hk_mem).2
        obtain ⟨hkm, hzk⟩ := hk_good
        have hk_lt_m : k < m := lt_of_le_of_ne hkm (fun heq => hnotgoodm (heq ▸ ⟨hkm, hzk⟩))
        have hk1_le : k + 1 ≤ m := hk_lt_m
        have hk1_not : ¬ good (k + 1) := by
          intro hgk1
          have hmem1 : k + 1 ∈ Sfin := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk1_le), hgk1⟩
          have hle1 : k + 1 ≤ k := Finset.le_max' Sfin (k + 1) hmem1
          omega
        let y0 : X := γ ⟨k, Nat.lt_succ_of_le hkm⟩
        let y' : X := γ ⟨k + 1, Nat.lt_succ_of_le hk1_le⟩
        have hdy0y' : dist y0 y' = 1 := by
          simpa [y0, y'] using hγIso ⟨k, Nat.lt_succ_of_le hkm⟩ ⟨k + 1, Nat.lt_succ_of_le hk1_le⟩ |>.trans (by push_cast; norm_num)
        obtain ⟨z', hz'I, hzz'⟩ := exists_in_interval_of_beta_stable hDG hStab hdy0y' hzk
        have hz_not_y' : z ∉ metricInterval x y' := fun h => hk1_not ⟨hk1_le, h⟩
        have hstrict : dist x y' < dist x z + dist z y' :=
          lt_of_le_of_ne (dist_triangle x z y') (fun heq => hz_not_y' heq.symm)
        obtain ⟨a1, _, ha1, _⟩ := hDG.2 x y'
        obtain ⟨a2, _, ha2, _⟩ := hDG.2 x z
        obtain ⟨a3, _, ha3, _⟩ := hDG.2 z y'
        have hstep1 : dist x y' ≤ dist x z + dist z y' - 1 := by
          have hint_lt : a1 < a2 + a3 := by
            have : (a1 : ℝ) < ((a2 + a3 : ℕ) : ℝ) := by push_cast; linarith
            exact Nat.cast_lt.mp this
          have : ((a1 + 1 : ℕ) : ℝ) ≤ ((a2 + a3 : ℕ) : ℝ) := Nat.cast_le.mpr hint_lt
          push_cast at this
          linarith
        have hdy'y : dist z y' + dist y' y = dist z y := by
          have h1 : dist z y' = ((k + 1 : ℕ) : ℝ) := by
            calc dist z y' = dist (γ ⟨0, Nat.zero_lt_succ m⟩) (γ ⟨k + 1, Nat.lt_succ_of_le hk1_le⟩) := by rw [hγ0]
              _ = |(0 : ℝ) - ((k + 1 : ℕ) : ℝ)| := by
                    simpa using hγIso ⟨0, Nat.zero_lt_succ m⟩ ⟨k + 1, Nat.lt_succ_of_le hk1_le⟩
              _ = ((k + 1 : ℕ) : ℝ) := by rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
          have h2 : dist y' y = (m : ℝ) - ((k + 1 : ℕ) : ℝ) := by
            calc dist y' y = dist (γ ⟨k + 1, Nat.lt_succ_of_le hk1_le⟩) (γ ⟨m, Nat.lt_succ_self m⟩) := by rw [hγm]
              _ = |((k + 1 : ℕ) : ℝ) - (m : ℝ)| := by
                    simpa using hγIso ⟨k + 1, Nat.lt_succ_of_le hk1_le⟩ ⟨m, Nat.lt_succ_self m⟩
              _ = (m : ℝ) - ((k + 1 : ℕ) : ℝ) := by
                    have hle : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk1_le
                    rw [abs_of_nonpos (by linarith)]; ring
          linarith
        have hz'I' : dist x z' + dist z' y' = dist x y' := hz'I
        have htri_z' : dist z' y ≤ dist z' y' + dist y' y := dist_triangle z' y' y
        obtain ⟨b1, _, hb1, _⟩ := hDG.2 z' x
        obtain ⟨b2, _, hb2, _⟩ := hDG.2 z' y
        obtain ⟨b3, _, hb3, _⟩ := hDG.2 x y
        have htri_b : b3 ≤ b1 + b2 := by
          have : (b3 : ℝ) ≤ ((b1 + b2 : ℕ) : ℝ) := by
            push_cast; rw [← hb1, ← hb2, ← hb3, dist_comm z' x]; exact dist_triangle x z' y
          exact Nat.cast_le.mp this
        let N' : ℕ := b1 + b2 - b3
        have hN'_eq : dist z' x + dist z' y - dist x y = (N' : ℝ) := by
          rw [hb1, hb2, hb3, Nat.cast_sub htri_b, Nat.cast_add]
        have hN'_le : (N' : ℝ) ≤ (N : ℝ) - 1 := by
          rw [dist_comm x z'] at hz'I'
          rw [dist_comm x z] at hstep1
          linarith
        have hN'_lt : N' < N := by
          have : ((N' + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
          exact Nat.lt_of_succ_le (Nat.cast_le.mp this)
        obtain ⟨v, hvI, hvz'⟩ := ih N' hN'_lt z' hN'_eq
        refine ⟨v, hvI, ?_⟩
        have htri_v : dist z v ≤ dist z z' + dist z' v := dist_triangle z z' v
        have hβ0 : 0 ≤ β := hStab.1
        nlinarith
  obtain ⟨c1, _, hc1, _⟩ := hDG.2 z x
  obtain ⟨c2, _, hc2, _⟩ := hDG.2 z y
  obtain ⟨c3, _, hc3, _⟩ := hDG.2 x y
  have htri : c3 ≤ c1 + c2 := by
    have : (c3 : ℝ) ≤ ((c1 + c2 : ℕ) : ℝ) := by
      push_cast; rw [← hc1, ← hc2, ← hc3, dist_comm z x]; exact dist_triangle x z y
    exact Nat.cast_le.mp this
  let N : ℕ := c1 + c2 - c3
  have hN_eq : dist z x + dist z y - dist x y = (N : ℝ) := by
    rw [hc1, hc2, hc3, Nat.cast_sub htri, Nat.cast_add]
  obtain ⟨v, hvI, hvz⟩ := hind N z hN_eq
  refine ⟨v, hvI, ?_⟩
  have hgp : 2 * Metric.gromovProduct z x y = (N : ℝ) := by
    rw [Metric.gromovProduct_eq, ← hN_eq]; ring
  rw [hgp]
  exact hvz

/-!
Claim 24 (Proposition 5.12)
-/
def claim_24 : Prop :=
  ∀ (X : Type) [MetricSpace X] (β : ℝ),
    IsDiscretelyGeodesic X → HasBetaStableIntervals X β →
    (∀ S : Set X, Bornology.IsBounded S → S.Finite) →
    ∀ (z : X) (α : ℝ), 0 < α →
    let B : Set X := Metric.closedBall z (2 * α * β)
    let CB : Set (X × Set X) := pointedConeFamily B
    CB.Finite ∧
    (∀ f ∈ ExtremalPrimeSet X, f z ≤ α →
      ∃ n : ℕ, edgeRank (edgeSet f) = (n : ENat) ∧ (n : ℝ) ≤ (CB.ncard : ℝ) / 2) ∧
    (∀ f ∈ ExtremalPrimeSet X, f z ≤ α → edgeRank (edgeSet f) = 0 →
      let S : Set (Set (Sym2 X)) := {A | A ∈ AdmissibleSet X ∧ A ⊆ edgeSet f ∧ edgeRank A = 1}
      S.Finite ∧ S.ncard ≤ 2 ^ CB.ncard)

theorem prove_claim_24 : claim_24 := by
  intro X _ β hDG hStab hBddFin z α hα
  haveI : Nonempty X := ⟨z⟩
  let B : Set X := Metric.closedBall z (2 * α * β)
  let CB : Set (X × Set X) := pointedConeFamily B
  have hB_fin : B.Finite := hBddFin B Metric.isBounded_closedBall
  -- First show coneFamily v is finite for every v ∈ X using Lemma 5.8
  have hCv_fin : ∀ v : X, (coneFamily v).Finite := by
    intro v
    let Bv : Set X := Metric.closedBall v β
    have hBv_fin : Bv.Finite := hBddFin Bv Metric.isBounded_closedBall
    haveI : Fintype Bv := hBv_fin.fintype
    -- Values F_{xv}(u) = d(x, u) - d(x, v) are integers in [-floor(β), floor(β)]
    let K : ℕ := Nat.floor β
    let Ival : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
    -- Map cone S = C(x, v) to the function u ↦ d(x, u) - d(x, v) on Bv with values in Ival
    choose xOf hxOf using (fun S : coneFamily v => S.2)
    have hF_int : ∀ (x : X) (u : Bv), ∃ k ∈ Ival, dist x u.1 - dist x v = (k : ℝ) := by
      intro x u
      obtain ⟨d1, _, hd1, _⟩ := hDG.2 x u.1
      obtain ⟨d2, _, hd2, _⟩ := hDG.2 x v
      let k : ℤ := (d1 : ℤ) - (d2 : ℤ)
      have hk_eq : dist x u.1 - dist x v = (k : ℝ) := by
        rw [hd1, hd2]; simp [k]
      have habs : |(k : ℝ)| ≤ β := by
        rw [← hk_eq]
        have h1 : |dist x u.1 - dist x v| ≤ dist u.1 v := by
          rw [dist_comm x u.1, dist_comm x v]; exact abs_dist_sub_le u.1 v x
        exact le_trans h1 (Metric.mem_closedBall.mp u.2)
      have hK_le : |k| ≤ (K : ℤ) := by
        have h1 : (Int.natAbs k : ℝ) ≤ β := by
          have : (Int.natAbs k : ℝ) = |(k : ℝ)| := by
            rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
          rw [this]; exact habs
        have h2 : Int.natAbs k ≤ K := Nat.le_floor h1
        have h3 : (Int.natAbs k : ℤ) ≤ (K : ℤ) := Int.ofNat_le.mpr h2
        simpa [Int.natCast_natAbs] using h3
      have hk_mem : k ∈ Ival := Finset.mem_Icc.mpr (abs_le.mp hK_le)
      exact ⟨k, hk_mem, hk_eq⟩
    choose kOf hkOf_mem hkOf_eq using hF_int
    let φ : coneFamily v → (Bv → Ival) := fun S u => ⟨kOf (xOf S) u, hkOf_mem (xOf S) u⟩
    have hφ_inj : Function.Injective φ := by
      intro S1 S2 h12
      apply Subtype.ext
      rw [hxOf S1, hxOf S2]
      apply (prove_claim_22 X β hDG hStab (xOf S1) (xOf S2) v).2
      intro u hu
      have hu_eq : kOf (xOf S1) ⟨u, hu⟩ = kOf (xOf S2) ⟨u, hu⟩ :=
        congrArg Subtype.val (congrFun h12 ⟨u, hu⟩)
      rw [hkOf_eq (xOf S1) ⟨u, hu⟩, hkOf_eq (xOf S2) ⟨u, hu⟩, hu_eq]
    haveI : Finite (coneFamily v) := Finite.of_injective φ hφ_inj
    exact Set.finite_coe_iff.mp ‹Finite (coneFamily v)›
  have hCB_fin : CB.Finite := by
    have hEq : CB = ⋃ v ∈ B, (fun S => (v, S)) '' coneFamily v := by
      ext ⟨v, S⟩
      simp only [CB, pointedConeFamily, coneFamily, Set.mem_setOf_eq, Set.mem_iUnion,
        Set.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hvB, x, rfl⟩
        exact ⟨v, hvB, metricCone x v, ⟨x, rfl⟩, rfl, rfl⟩
      · rintro ⟨v', hv'B, S', ⟨x, rfl⟩, rfl, rfl⟩
        exact ⟨hv'B, x, rfl⟩
    rw [hEq]
    exact hB_fin.biUnion (fun v _ => (hCv_fin v).image _)
  haveI : Fintype CB := hCB_fin.fintype
  -- Helper: for any f ∈ E'(X) with f z ≤ α and any {x, y} ∈ A(f), there exists v ∈ I(x, y) ∩ B
  have hex_v : ∀ {f : X → ℝ}, f ∈ ExtremalPrimeSet X → f z ≤ α →
      ∀ x y : X, s(x, y) ∈ edgeSet f → ∃ v ∈ metricInterval x y, v ∈ B := by
    intro f hfE hfz x y hxy
    obtain ⟨v, hvI, hvz⟩ := prove_claim_23 X β hDG hStab x y z
    have hgp : 2 * Metric.gromovProduct z x y ≤ 2 * f z := by
      rw [Metric.gromovProduct_eq]
      have h1 : dist z x ≤ f z + f x := hfE.1 z x
      have h2 : dist z y ≤ f z + f y := hfE.1 z y
      have h3 : f x + f y = dist x y := hxy
      linarith
    refine ⟨v, hvI, ?_⟩
    rw [Metric.mem_closedBall, dist_comm]
    have hβ0 : 0 ≤ β := hStab.1
    nlinarith
  refine ⟨hCB_fin, ?_, ?_⟩
  · -- Part (1)
    intro f hfE hfz
    have hex_edge_v : ∀ p : {p : X × X // s(p.1, p.2) ∈ edgeSet f}, ∃ v ∈ metricInterval p.1.1 p.1.2, v ∈ B :=
      fun p => hex_v hfE hfz p.1.1 p.1.2 p.2
    choose vOf hvOfI hvOfB using hex_edge_v
    let uRep : EvenComp (edgeSet f) → X := fun c => (Quotient.out c).1
    have huEven : ∀ c : EvenComp (edgeSet f), ¬ IsOddVertex (edgeSet f) (uRep c) :=
      fun c => (Quotient.out c).2
    choose wRep hwRep using (fun c : EvenComp (edgeSet f) => hfE.2 (uRep c))
    let xPt : EvenComp (edgeSet f) × Bool → X := fun p => if p.2 then wRep p.1 else uRep p.1
    let yPt : EvenComp (edgeSet f) × Bool → X := fun p => if p.2 then uRep p.1 else wRep p.1
    have hxy_mem : ∀ p : EvenComp (edgeSet f) × Bool, s(xPt p, yPt p) ∈ edgeSet f := by
      rintro ⟨c, b⟩
      cases b
      · exact hwRep c
      · simpa [xPt, yPt, Sym2.eq_swap] using hwRep c
    let φ : EvenComp (edgeSet f) × Bool → CB := fun p =>
      let v := vOf ⟨(xPt p, yPt p), hxy_mem p⟩
      ⟨(v, metricCone (xPt p) v), hvOfB ⟨(xPt p, yPt p), hxy_mem p⟩, xPt p, rfl⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨c1, b1⟩ ⟨c2, b2⟩ heq
      have hpair := congrArg Subtype.val heq
      have hv_eq : vOf ⟨(xPt (c1, b1), yPt (c1, b1)), hxy_mem (c1, b1)⟩ =
                   vOf ⟨(xPt (c2, b2), yPt (c2, b2)), hxy_mem (c2, b2)⟩ := congrArg Prod.fst hpair
      have hc_eq : metricCone (xPt (c1, b1)) (vOf ⟨(xPt (c1, b1), yPt (c1, b1)), hxy_mem (c1, b1)⟩) =
                   metricCone (xPt (c2, b2)) (vOf ⟨(xPt (c2, b2), yPt (c2, b2)), hxy_mem (c2, b2)⟩) :=
        congrArg Prod.snd hpair
      let v := vOf ⟨(xPt (c1, b1), yPt (c1, b1)), hxy_mem (c1, b1)⟩
      have hv1 : v ∈ metricInterval (xPt (c1, b1)) (yPt (c1, b1)) := hvOfI _
      have hv2 : v ∈ metricInterval (xPt (c2, b2)) (yPt (c2, b2)) := by
        dsimp only [v]; rw [hv_eq]; exact hvOfI _
      have hceq : metricCone (xPt (c1, b1)) v = metricCone (xPt (c2, b2)) v := by
        simpa [v, hv_eq] using hc_eq
      have hcross := prove_claim_18 X f (xPt (c1, b1)) (yPt (c1, b1)) (xPt (c2, b2)) (yPt (c2, b2))
        hfE.1 (hxy_mem (c1, b1)) (hxy_mem (c2, b2)) (Or.inr (Or.inr (Or.inr ⟨v, ⟨hv1, hv2⟩, hceq⟩)))
      have hpath : APathParity (edgeSet f) (xPt (c1, b1)) (xPt (c2, b2)) false := by
        have p1 := APathParity.step (APathParity.refl (xPt (c1, b1))) hcross.1
        have h2e : s(yPt (c2, b2), xPt (c2, b2)) ∈ edgeSet f := by
          rw [Sym2.eq_swap]; exact hxy_mem (c2, b2)
        have p2 := APathParity.step (APathParity.refl (yPt (c2, b2))) h2e
        simpa using aPathParity_trans p1 p2
      by_cases hc : c1 = c2
      · subst hc
        cases b1 <;> cases b2
        · rfl
        · exfalso
          have h1 : APathParity (edgeSet f) (uRep c1) (wRep c1) false := hpath
          have h2 : APathParity (edgeSet f) (wRep c1) (uRep c1) true :=
            APathParity.step (APathParity.refl _) (by rw [Sym2.eq_swap]; exact hwRep c1)
          exact huEven c1 (by simpa [IsOddVertex] using aPathParity_trans h1 h2)
        · exfalso
          have h1 : APathParity (edgeSet f) (wRep c1) (uRep c1) false := hpath
          have h2 : APathParity (edgeSet f) (uRep c1) (wRep c1) true :=
            APathParity.step (APathParity.refl _) (hwRep c1)
          exact huEven c1 (by simpa [IsOddVertex] using aPathParity_trans h2 h1)
        · rfl
      · exfalso
        have hconn1 : AConnected (edgeSet f) (uRep c1) (xPt (c1, b1)) := by
          cases b1
          · exact aConnected_refl _ _
          · exact ⟨true, APathParity.step (APathParity.refl _) (hwRep c1)⟩
        have hconn2 : AConnected (edgeSet f) (xPt (c2, b2)) (uRep c2) := by
          cases b2
          · exact aConnected_refl _ _
          · exact ⟨true, APathParity.step (APathParity.refl _) (by
              change s(wRep c2, uRep c2) ∈ edgeSet f
              rw [Sym2.eq_swap]; exact hwRep c2)⟩
        have hconn := aConnected_trans hconn1 (aConnected_trans ⟨false, hpath⟩ hconn2)
        have : c1 = c2 := by rw [← Quotient.out_eq c1, ← Quotient.out_eq c2]; exact Quotient.sound hconn
        exact hc this
    haveI : Finite (EvenComp (edgeSet f) × Bool) := Finite.of_injective φ hφ_inj
    haveI : Finite (EvenComp (edgeSet f)) :=
      Finite.of_injective (fun c => (c, false)) (fun _ _ h => (Prod.mk.inj h).1)
    haveI : Fintype (EvenComp (edgeSet f)) := Fintype.ofFinite _
    have hcard := Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_prod, Fintype.card_bool] at hcard
    have hncard : Fintype.card CB = CB.ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [hncard] at hcard
    refine ⟨Fintype.card (EvenComp (edgeSet f)), ?_, ?_⟩
    · rw [edgeRank_eq_mk_evenComp, Cardinal.mk_fintype, map_natCast]
    · have hle : (2 * Fintype.card (EvenComp (edgeSet f)) : ℝ) ≤ (CB.ncard : ℝ) := by
        exact_mod_cast (by omega : 2 * Fintype.card (EvenComp (edgeSet f)) ≤ CB.ncard)
      linarith
  · -- Part (2)
    intro f hfE hfz hf0
    let Sset : Set (Set (Sym2 X)) := {A | A ∈ AdmissibleSet X ∧ A ⊆ edgeSet f ∧ edgeRank A = 1}
    have hex_edge_v : ∀ p : {p : X × X // s(p.1, p.2) ∈ edgeSet f}, ∃ v ∈ metricInterval p.1.1 p.1.2, v ∈ B :=
      fun p => hex_v hfE hfz p.1.1 p.1.2 p.2
    choose vOf hvOfI hvOfB using hex_edge_v
    let hatC : ∀ (x y : X), s(x, y) ∈ edgeSet f → CB := fun x y hxy =>
      let v := vOf ⟨(x, y), hxy⟩
      ⟨(v, metricCone x v), hvOfB ⟨(x, y), hxy⟩, x, rfl⟩
    have hpart : ∀ A : Sset, ∃ (X1 Xm1 : Set X),
        X1.Nonempty ∧ Xm1.Nonempty ∧ Disjoint X1 Xm1 ∧
        (∀ x ∈ X1, ¬ IsOddVertex A.1 x) ∧
        (∀ x ∈ Xm1, ¬ IsOddVertex A.1 x) ∧
        (∀ x : X, ¬ IsOddVertex A.1 x → x ∈ X1 ∨ x ∈ Xm1) ∧
        (∀ x ∈ X1, ∀ y ∈ X1, s(x, y) ∉ A.1) ∧
        (∀ x ∈ Xm1, ∀ y ∈ Xm1, s(x, y) ∉ A.1) ∧
        (∀ (g : X → ℝ) (hgE : g ∈ ExtremalPrimeSet X), edgeSet g = A.1 →
          let gE : ExtremalSpace X := ⟨g, extremalPrime_subset_extremal hgE⟩
          let fE : ExtremalSpace X := ⟨f, extremalPrime_subset_extremal hfE⟩
          let r : ℝ := dist gE fE
          0 < r ∧
          (∀ x ∈ X1, g x = f x + r) ∧
          (∀ x ∈ Xm1, g x = f x - r) ∧
          (∀ x : X, x ∉ X1 → x ∉ Xm1 → g x = f x)) :=
      fun A => rank1_partition_unique hfE hf0 A.2.1 A.2.2.1 A.2.2.2
    choose X1 Xm1 hX1ne hXm1ne hDisj hX1ev hXm1ev hCov hNoX1 hNoXm1 hEval using hpart
    let Smap : Sset → Set CB := fun A =>
      {c | ∃ (x y : X) (hxy : s(x, y) ∈ A.1), x ∈ Xm1 A ∧ y ∈ X1 A ∧ c = hatC x y (A.2.2.1 hxy)}
    have hSmap_inj : Function.Injective Smap := by
      intro A B hAB
      have hXm1_char : ∀ (C : Sset) (x : X), x ∈ Xm1 C ↔
          ∀ (y : X) (hxy : s(x, y) ∈ edgeSet f), hatC x y hxy ∈ Smap C := by
        intro C x
        obtain ⟨gC, hgCE, hgCA⟩ := C.2.1
        have hEvC := hEval C gC hgCE hgCA
        constructor
        · intro hx y hxy
          have hfx : f x + f y = dist x y := hxy
          have hgxy : dist x y ≤ gC x + gC y := hgCE.1 x y
          have hgx := hEvC.2.2.1 x hx
          have hy1 : y ∈ X1 C := by
            by_contra hynot
            by_cases hym : y ∈ Xm1 C
            · linarith [hEvC.1, hEvC.2.2.1 y hym]
            · linarith [hEvC.1, hEvC.2.2.2 y hynot hym]
          have hxyC : s(x, y) ∈ C.1 := by
            rw [← hgCA, mem_edgeSet_iff]
            linarith [hEvC.2.1 y hy1]
          exact ⟨x, y, hxyC, hx, hy1, rfl⟩
        · intro hall
          obtain ⟨y', hy'C⟩ := hgCE.2 x
          rw [hgCA] at hy'C
          have hmem := hall y' (C.2.2.1 hy'C)
          obtain ⟨x0, y0, hx0y0C, hx0m1, hy01, hceq⟩ := hmem
          have hpair := congrArg Subtype.val hceq
          have hv_eq : vOf ⟨(x, y'), C.2.2.1 hy'C⟩ = vOf ⟨(x0, y0), C.2.2.1 hx0y0C⟩ :=
            congrArg Prod.fst hpair
          have hcone_eq : metricCone x (vOf ⟨(x, y'), C.2.2.1 hy'C⟩) =
                          metricCone x0 (vOf ⟨(x0, y0), C.2.2.1 hx0y0C⟩) :=
            congrArg Prod.snd hpair
          let v := vOf ⟨(x, y'), C.2.2.1 hy'C⟩
          have hv1 : v ∈ metricInterval x y' := hvOfI _
          have hv2 : v ∈ metricInterval x0 y0 := by dsimp only [v]; rw [hv_eq]; exact hvOfI _
          have hcone_eq' : metricCone x v = metricCone x0 v := by simpa [v, hv_eq] using hcone_eq
          have hcross := prove_claim_18 X gC x y' x0 y0 hgCE.1
            (by rwa [hgCA]) (by rwa [hgCA]) (Or.inr (Or.inr (Or.inr ⟨v, ⟨hv1, hv2⟩, hcone_eq'⟩)))
          have hpath : APathParity C.1 x x0 false := by
            have h1e : s(x, y0) ∈ C.1 := by rw [← hgCA]; exact hcross.1
            have p1 : APathParity C.1 x y0 true := APathParity.step (APathParity.refl x) h1e
            have p2 : APathParity C.1 y0 x0 true := APathParity.step (APathParity.refl y0) (by rwa [Sym2.eq_swap])
            simpa using aPathParity_trans p1 p2
          have hg_dir := affineH_sub_mem_dirH (g := gC) (h := f)
            (by rw [← hgCA]; exact show edgeSet gC ⊆ edgeSet gC from subset_rfl) C.2.2.1
          have heq := dirH_eval_of_path hg_dir hpath
          simp only [Bool.false_eq_true, ↓reduceIte] at heq
          have hx0_eval := hEvC.2.2.1 x0 hx0m1
          by_contra hxnot
          by_cases hx1 : x ∈ X1 C
          · linarith [hEvC.1, hEvC.2.1 x hx1]
          · linarith [hEvC.1, hEvC.2.2.2 x hx1 hxnot]
      have hXm1_eq : Xm1 A = Xm1 B := by
        ext x; rw [hXm1_char A x, hXm1_char B x, hAB]
      have hX1_char : ∀ (C : Sset) (y : X), y ∈ X1 C ↔ ∃ x ∈ Xm1 C, s(x, y) ∈ edgeSet f := by
        intro C y
        obtain ⟨gC, hgCE, hgCA⟩ := C.2.1
        have hEvC := hEval C gC hgCE hgCA
        constructor
        · intro hy
          obtain ⟨x, hx⟩ := hgCE.2 y
          rw [hgCA] at hx
          have hx_even : ¬ IsOddVertex C.1 x := fun hox =>
            hX1ev C y hy (isOddVertex_of_connected ⟨true, APathParity.step (APathParity.refl x) (by rwa [Sym2.eq_swap])⟩ hox)
          have hxm1 : x ∈ Xm1 C := by
            rcases hCov C x hx_even with hx1 | hxm
            · exact (hNoX1 C x hx1 y hy (by rwa [Sym2.eq_swap])).elim
            · exact hxm
          exact ⟨x, hxm1, C.2.2.1 (by rwa [Sym2.eq_swap])⟩
        · rintro ⟨x, hx, hxyf⟩
          have hfxy : f x + f y = dist x y := hxyf
          have hgxy : dist x y ≤ gC x + gC y := hgCE.1 x y
          have hgx := hEvC.2.2.1 x hx
          by_contra hynot
          by_cases hym : y ∈ Xm1 C
          · linarith [hEvC.1, hEvC.2.2.1 y hym]
          · linarith [hEvC.1, hEvC.2.2.2 y hynot hym]
      have hX1_eq : X1 A = X1 B := by
        ext y; rw [hX1_char A y, hX1_char B y, hXm1_eq]
      have hEdge_char : ∀ (C : Sset) (x y : X), s(x, y) ∈ C.1 ↔
          s(x, y) ∈ edgeSet f ∧ ((x ∈ X1 C ∧ y ∈ Xm1 C) ∨ (x ∈ Xm1 C ∧ y ∈ X1 C) ∨
            (x ∉ X1 C ∧ x ∉ Xm1 C ∧ y ∉ X1 C ∧ y ∉ Xm1 C)) := by
        intro C x y
        obtain ⟨gC, hgCE, hgCA⟩ := C.2.1
        have hEvC := hEval C gC hgCE hgCA
        constructor
        · intro hxy
          refine ⟨C.2.2.1 hxy, ?_⟩
          have hge : gC x + gC y = dist x y := by rw [← hgCA] at hxy; exact hxy
          have hfe : f x + f y = dist x y := C.2.2.1 hxy
          by_cases hx1 : x ∈ X1 C <;> by_cases hxm : x ∈ Xm1 C <;>
          by_cases hy1 : y ∈ X1 C <;> by_cases hym : y ∈ Xm1 C
          all_goals
            try (exfalso; exact Set.disjoint_left.mp (hDisj C) hx1 hxm)
            try (exfalso; exact Set.disjoint_left.mp (hDisj C) hy1 hym)
          · exfalso; linarith [hEvC.1, hEvC.2.1 x hx1, hEvC.2.1 y hy1]
          · exact Or.inl ⟨hx1, hym⟩
          · exfalso; linarith [hEvC.1, hEvC.2.1 x hx1, hEvC.2.2.2 y hy1 hym]
          · exact Or.inr (Or.inl ⟨hxm, hy1⟩)
          · exfalso; linarith [hEvC.1, hEvC.2.2.1 x hxm, hEvC.2.2.1 y hym]
          · exfalso; linarith [hEvC.1, hEvC.2.2.1 x hxm, hEvC.2.2.2 y hy1 hym]
          · exfalso; linarith [hEvC.1, hEvC.2.2.2 x hx1 hxm, hEvC.2.1 y hy1]
          · exfalso; linarith [hEvC.1, hEvC.2.2.2 x hx1 hxm, hEvC.2.2.1 y hym]
          · exact Or.inr (Or.inr ⟨hx1, hxm, hy1, hym⟩)
        · rintro ⟨hxyf, hcases⟩
          have hfe : f x + f y = dist x y := hxyf
          rw [← hgCA, mem_edgeSet_iff]
          rcases hcases with ⟨hx1, hym⟩ | ⟨hxm, hy1⟩ | ⟨hx1, hxm, hy1, hym⟩
          · linarith [hEvC.2.1 x hx1, hEvC.2.2.1 y hym]
          · linarith [hEvC.2.2.1 x hxm, hEvC.2.1 y hy1]
          · linarith [hEvC.2.2.2 x hx1 hxm, hEvC.2.2.2 y hy1 hym]
      apply Subtype.ext
      ext e
      induction e using Sym2.ind with
      | _ x y => rw [hEdge_char A x y, hEdge_char B x y, hX1_eq, hXm1_eq]
    haveI : Finite Sset := Finite.of_injective Smap hSmap_inj
    have hS_fin : Sset.Finite := Set.finite_coe_iff.mp ‹Finite Sset›
    refine ⟨hS_fin, ?_⟩
    haveI : Fintype Sset := hS_fin.fintype
    have hcard := Fintype.card_le_of_injective Smap hSmap_inj
    rw [Fintype.card_set] at hcard
    have h1 : Fintype.card Sset = Sset.ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have h2 : Fintype.card CB = CB.ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [h1, h2] at hcard
    exact hcard

end Audit.A2824
