import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450

open scoped BigOperators Pointwise
open Polynomial

noncomputable def innerProd {X : Type*} [Fintype X] (f g : X → ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x : X, f x * g x

noncomputable def avg {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ a ∈ s, f a

noncomputable def L1Norm {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x : X, |f x|

noncomputable def LInfNorm {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x => |f x|)

noncomputable def fnPosPart {X : Type*} (f : X → ℝ) : X → ℝ :=
  fun x => max (f x) 0

noncomputable def maxFun {X : Type*} (r : ℕ) (hr : 0 < r) (φ : Fin r → X → ℝ) : X → ℝ :=
  fun x => Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)) (fun i => φ i x)

noncomputable def dualNorm {X : Type*} [Fintype X] (N : Seminorm ℝ (X → ℝ)) (φ : X → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ f : X → ℝ, N f ≤ 1 ∧ r = |innerProd f φ| }

def S_j {X : Type*} [DecidableEq X] {k : ℕ} (S : Finset (Fin k → X)) (j : Fin k) (x : X) :
    Finset (Fin k → X) :=
  S.filter (fun s => s j = x)

def IsHomogeneous {X : Type*} [DecidableEq X] {k : ℕ} (S : Finset (Fin k → X)) : Prop :=
  ∀ (j : Fin k) (x y : X), (S_j S j x).card = (S_j S j y).card

noncomputable def conv {X : Type*} [DecidableEq X] {k : ℕ} (S : Finset (Fin k → X))
    (j : Fin k) (h : Fin k → X → ℝ) (x : X) : ℝ :=
  avg (S_j S j x) (fun s => ∏ i ∈ Finset.univ.erase j, h i (s i))

noncomputable def cappedConv {X : Type*} [DecidableEq X] {k : ℕ} (S : Finset (Fin k → X))
    (j : Fin k) (h : Fin k → X → ℝ) (x : X) : ℝ :=
  min (conv S j h x) 2

def basicAntiUniform {X : Type*} [DecidableEq X] {k m : ℕ}
    (S : Finset (Fin k → X)) (μ : Fin m → X → ℝ) : Set (X → ℝ) :=
  { φ | ∃ (j : Fin k) (idx : Fin k → Fin m) (g : X → ℝ) (f : Fin k → X → ℝ),
      (∀ a b : Fin k, j < a → j < b → a ≠ b → idx a ≠ idx b) ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∀ a : Fin k, j < a → ∀ x, 0 ≤ f a x ∧ f a x ≤ μ (idx a) x) ∧
      φ = cappedConv S j (fun a => if a < j then g else f a) }

noncomputable def normOfSet {X : Type*} [Fintype X] (Φ : Set (X → ℝ)) (f : X → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ φ ∈ Φ, r = |innerProd f φ| }

noncomputable def dualNormOfSet {X : Type*} [Fintype X] (Φ : Set (X → ℝ)) (ψ : X → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ f : X → ℝ, normOfSet Φ f ≤ 1 ∧ r = |innerProd f ψ| }

def signedProducts {X : Type*} (Ψ : Set (X → ℝ)) (d : ℕ) : Set (X → ℝ) :=
  { g | ∃ (s : Bool) (j : ℕ), j ≤ d ∧ ∃ (φ : Fin j → X → ℝ),
      (∀ i, φ i ∈ Ψ) ∧ g = (if s then (1 : ℝ) else -1) • (fun x => ∏ i : Fin j, φ i x) }

noncomputable def assocMeas {X : Type*} [DecidableEq X] (p : ℝ) (U : Finset X) (x : X) : ℝ :=
  if x ∈ U then p⁻¹ else 0

noncomputable def binomProb {X : Type*} [Fintype X] (p : ℝ) (E : Finset X → Prop) : ℝ :=
  open Classical in
  ∑ U : Finset X, if E U then p ^ U.card * (1 - p) ^ (Fintype.card X - U.card) else 0

/-! ### Helper lemmas for innerProd, norms, and Hahn-Banach -/

lemma innerProd_comm {X : Type*} [Fintype X] (f g : X → ℝ) : innerProd f g = innerProd g f := by
  simp [innerProd, mul_comm]

lemma innerProd_add_left {X : Type*} [Fintype X] (f₁ f₂ g : X → ℝ) :
    innerProd (f₁ + f₂) g = innerProd f₁ g + innerProd f₂ g := by
  simp [innerProd, add_mul, Finset.sum_add_distrib, mul_add]

lemma innerProd_sub_left {X : Type*} [Fintype X] (f₁ f₂ g : X → ℝ) :
    innerProd (f₁ - f₂) g = innerProd f₁ g - innerProd f₂ g := by
  simp [innerProd, sub_mul, Finset.sum_sub_distrib, mul_sub]

lemma innerProd_add_right {X : Type*} [Fintype X] (f g₁ g₂ : X → ℝ) :
    innerProd f (g₁ + g₂) = innerProd f g₁ + innerProd f g₂ := by
  rw [innerProd_comm, innerProd_add_left, innerProd_comm g₁, innerProd_comm g₂]

lemma innerProd_sub_right {X : Type*} [Fintype X] (f g₁ g₂ : X → ℝ) :
    innerProd f (g₁ - g₂) = innerProd f g₁ - innerProd f g₂ := by
  rw [innerProd_comm, innerProd_sub_left, innerProd_comm g₁, innerProd_comm g₂]

lemma innerProd_smul_left {X : Type*} [Fintype X] (c : ℝ) (f g : X → ℝ) :
    innerProd (c • f) g = c * innerProd f g := by
  simp only [innerProd, Pi.smul_apply, smul_eq_mul]
  rw [show (∑ x : X, c * f x * g x) = c * ∑ x : X, f x * g x by
    rw [Finset.mul_sum]; congr 1; ext x; ring]
  ring

lemma innerProd_smul_right {X : Type*} [Fintype X] (c : ℝ) (f g : X → ℝ) :
    innerProd f (c • g) = c * innerProd f g := by
  rw [innerProd_comm, innerProd_smul_left, innerProd_comm]

lemma innerProd_zero_left {X : Type*} [Fintype X] (g : X → ℝ) : innerProd 0 g = 0 := by
  simp [innerProd]

lemma innerProd_zero_right {X : Type*} [Fintype X] (f : X → ℝ) : innerProd f 0 = 0 := by
  simp [innerProd]

lemma innerProd_neg_left {X : Type*} [Fintype X] (f g : X → ℝ) :
    innerProd (-f) g = -innerProd f g := by
  simp [innerProd]

lemma innerProd_neg_right {X : Type*} [Fintype X] (f g : X → ℝ) :
    innerProd f (-g) = -innerProd f g := by
  simp [innerProd]

lemma innerProd_mono_right {X : Type*} [Fintype X] {f g₁ g₂ : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (h : ∀ x, g₁ x ≤ g₂ x) : innerProd f g₁ ≤ innerProd f g₂ := by
  unfold innerProd
  apply mul_le_mul_of_nonneg_left
  · exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (hf x))
  · positivity

lemma innerProd_mono_left {X : Type*} [Fintype X] {f₁ f₂ g : X → ℝ}
    (hg : ∀ x, 0 ≤ g x) (h : ∀ x, f₁ x ≤ f₂ x) : innerProd f₁ g ≤ innerProd f₂ g := by
  rw [innerProd_comm f₁, innerProd_comm f₂]
  exact innerProd_mono_right hg h

lemma abs_innerProd_le_L1_mul_bound {X : Type*} [Fintype X] (f g : X → ℝ) (B : ℝ)
    (hB : ∀ x, |g x| ≤ B) : |innerProd f g| ≤ L1Norm f * B := by
  unfold innerProd L1Norm
  rw [abs_mul, abs_inv, Nat.abs_cast]
  have h1 : |∑ x : X, f x * g x| ≤ ∑ x : X, |f x| * B := by
    calc |∑ x : X, f x * g x| ≤ ∑ x : X, |f x * g x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : X, |f x| * |g x| := by simp [abs_mul]
      _ ≤ ∑ x : X, |f x| * B := Finset.sum_le_sum (fun x _ =>
            mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _))
  calc (Fintype.card X : ℝ)⁻¹ * |∑ x : X, f x * g x|
      ≤ (Fintype.card X : ℝ)⁻¹ * ∑ x : X, |f x| * B :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((Fintype.card X : ℝ)⁻¹ * ∑ x : X, |f x|) * B := by
        rw [← Finset.sum_mul]; ring

lemma linearFunctional_repr_innerProd {Y : Type*} [Fintype Y] [Nonempty Y]
    (L : (Y → ℝ) →ₗ[ℝ] ℝ) : ∃ φ : Y → ℝ, ∀ f : Y → ℝ, L f = innerProd f φ := by
  classical
  refine ⟨fun y => (Fintype.card Y : ℝ) * L (Pi.single y 1), ?_⟩
  intro f
  have hcard : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hf : f = ∑ y : Y, f y • Pi.single y (1 : ℝ) := by
    ext x
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hf]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, innerProd]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  field_simp [hcard]

lemma seminorm_sum_le {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : Seminorm ℝ E) (s : Finset ι) (f : ι → E) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add N _ _).trans (add_le_add (le_refl _) ih)

lemma finset_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hle a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hps (hfa.trans hga)

lemma finset_prod_le_one {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  calc ∏ i ∈ s, f i ≤ ∏ _i ∈ s, (1 : ℝ) := finset_prod_le_prod hf0 h1
    _ = 1 := by simp

lemma continuous_seminorm_fin {X : Type*} [Fintype X] (N : Seminorm ℝ (X → ℝ)) :
    Continuous N := by
  classical
  let C : ℝ := ∑ x : X, N (Pi.single x 1)
  have hle : ∀ f : X → ℝ, N f ≤ C * ‖f‖ := by
    intro f
    have hf : f = ∑ x : X, f x • Pi.single x (1 : ℝ) := by
      ext y; simp [Finset.sum_apply, Pi.single_apply]
    calc N f = N (∑ x : X, f x • Pi.single x 1) := by rw [← hf]
      _ ≤ ∑ x : X, N (f x • Pi.single x 1) := seminorm_sum_le N _ _
      _ = ∑ x : X, ‖f x‖ * N (Pi.single x 1) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [map_smul_eq_mul]
      _ ≤ ∑ x : X, ‖f‖ * N (Pi.single x 1) := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (norm_le_pi_norm f x) (apply_nonneg N _)
      _ = C * ‖f‖ := by rw [← Finset.mul_sum]; ring
  refine Metric.continuous_iff.mpr fun f ε hε => ?_
  refine ⟨ε / (C + 1), by positivity, fun g hg => ?_⟩
  rw [Real.dist_eq]
  have hdiff : |N g - N f| ≤ N (g - f) := by
    rw [abs_sub_le_iff]
    constructor
    · have := map_add_le_add N (g - f) f
      simpa using sub_le_iff_le_add.mpr this
    · have := map_add_le_add N (f - g) g
      rw [sub_add_cancel, ← neg_sub g f, map_neg_eq_map] at this
      linarith
  have hC : 0 ≤ C := Finset.sum_nonneg fun x _ => apply_nonneg N _
  have hdist : ‖g - f‖ < ε / (C + 1) := by rwa [dist_eq_norm] at hg
  calc |N g - N f| ≤ N (g - f) := hdiff
    _ ≤ C * ‖g - f‖ := hle (g - f)
    _ ≤ (C + 1) * ‖g - f‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

lemma exists_pos_le_norm_fin {X : Type*} [Fintype X] [Nonempty X]
    (N : Seminorm ℝ (X → ℝ)) (hN : ∀ h, N h = 0 → h = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : X → ℝ, c * ‖f‖ ≤ N f := by
  let S : Set (X → ℝ) := Metric.sphere (0 : X → ℝ) 1
  have hScomp : IsCompact S := isCompact_sphere 0 1
  have hSne : S.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨fun _ => 1, ?_⟩
    simp [S, Metric.mem_sphere, dist_zero_right, pi_norm_const]
  obtain ⟨u, huS, huMin⟩ := hScomp.exists_isMinOn hSne (continuous_seminorm_fin N).continuousOn
  have hu_norm : ‖u‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using huS
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
  have hpos : 0 < N u := lt_of_le_of_ne (apply_nonneg N u) (fun h => hu_ne (hN u h.symm))
  refine ⟨N u, hpos, fun f => ?_⟩
  by_cases hf : f = 0
  · simp [hf]
  · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
    have hmem : (‖f‖⁻¹ • f) ∈ S := by
      simp [S, Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos (inv_pos.mpr hfn),
        inv_mul_cancel₀ hfn.ne']
    have h1 : N u ≤ N (‖f‖⁻¹ • f) := huMin hmem
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hfn)] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 hfn.le
    rw [mul_right_comm, inv_mul_cancel₀ hfn.ne', one_mul] at h2
    exact h2

lemma dualNorm_le_iff {X : Type*} [Fintype X] [Nonempty X]
    (N : Seminorm ℝ (X → ℝ)) (hN : ∀ h, N h = 0 → h = 0) (φ : X → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    dualNorm N φ ≤ b ↔ ∀ f : X → ℝ, N f ≤ 1 → |innerProd f φ| ≤ b := by
  obtain ⟨c, hc, hcle⟩ := exists_pos_le_norm_fin N hN
  have hbdd : BddAbove { r : ℝ | ∃ f : X → ℝ, N f ≤ 1 ∧ r = |innerProd f φ| } := by
    refine ⟨c⁻¹ * ‖φ‖, ?_⟩
    rintro r ⟨f, hf, rfl⟩
    have hfn : ‖f‖ ≤ c⁻¹ := by
      have := hcle f
      have h1 : c * ‖f‖ ≤ 1 := this.trans hf
      calc ‖f‖ = c⁻¹ * (c * ‖f‖) := by field_simp [hc.ne']
        _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
        _ = c⁻¹ := mul_one _
    calc |innerProd f φ| ≤ L1Norm f * ‖φ‖ :=
          abs_innerProd_le_L1_mul_bound f φ ‖φ‖ (fun x => norm_le_pi_norm φ x)
      _ ≤ ‖f‖ * ‖φ‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          unfold L1Norm
          have hcard : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
          calc (Fintype.card X : ℝ)⁻¹ * ∑ x : X, |f x|
              ≤ (Fintype.card X : ℝ)⁻¹ * ∑ _x : X, ‖f‖ :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun x _ => norm_le_pi_norm f x) (by positivity)
            _ = ‖f‖ := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
                  inv_mul_cancel₀ hcard.ne', one_mul]
      _ ≤ c⁻¹ * ‖φ‖ := mul_le_mul_of_nonneg_right hfn (norm_nonneg _)
  have hne : { r : ℝ | ∃ f : X → ℝ, N f ≤ 1 ∧ r = |innerProd f φ| }.Nonempty :=
    ⟨0, 0, by simp, by simp [innerProd_zero_left]⟩
  unfold dualNorm
  rw [csSup_le_iff hbdd hne]
  constructor
  · intro h f hf; exact h |innerProd f φ| ⟨f, hf, rfl⟩
  · rintro h r ⟨f, hf, rfl⟩; exact h f hf

/-! ### Claim 1: Lemma 2.3 (hb:real) -/

def claim_1 : Prop :=
  ∀ (n : ℕ) (K : Set (Fin n → ℝ)) (v : Fin n → ℝ),
    IsClosed K → Convex ℝ K → v ∉ K →
    ∃ (t : ℝ) (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ), φ v > t ∧ ∀ w ∈ K, φ w ≤ t

theorem prove_claim_1 : claim_1 := by
  intro n K v hclosed hconv hv
  rcases K.eq_empty_or_nonempty with rfl | hne
  · refine ⟨-1, 0, by norm_num, by simp⟩
  · obtain ⟨φ, t, hK, hv'⟩ := geometric_hahn_banach_closed_point hconv hclosed hv
    exact ⟨t, φ.toLinearMap, hv', fun w hw => (hK w hw).le⟩

/-! ### Claim 2 & 3: Lemma 2.4 (2convexsets:real) -/

def claim_2 : Prop :=
  ∀ (Y : Type) [Fintype Y] (K L : Set (Y → ℝ)) (f : Y → ℝ),
    IsClosed K → Convex ℝ K → (0 : Y → ℝ) ∈ K →
    IsClosed L → Convex ℝ L → (0 : Y → ℝ) ∈ L →
    f ∉ K + L →
    ∃ φ : Y → ℝ, innerProd f φ > 1 ∧
      (∀ g ∈ K, innerProd g φ ≤ 1) ∧ (∀ h ∈ L, innerProd h φ ≤ 1)

theorem refute_claim_2 : ¬ claim_2 := by
  intro hmain
  let K : Set (Fin 2 → ℝ) := { g | g 1 = 0 }
  let L : Set (Fin 2 → ℝ) := { h | -1 ≤ h 0 ∧ -1 ≤ h 1 ∧ 1 ≤ (h 0 + 1) * (h 1 + 1) }
  let f : Fin 2 → ℝ := fun i => if i = 0 then 0 else -1
  have hKcl : IsClosed K := isClosed_eq (continuous_apply 1) continuous_const
  have hKcv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    show a * x 1 + b * y 1 = 0
    rw [hx, hy]; ring
  have hK0 : (0 : Fin 2 → ℝ) ∈ K := rfl
  have hLcl : IsClosed L := by
    have h1 : IsClosed { h : Fin 2 → ℝ | -1 ≤ h 0 } :=
      isClosed_le continuous_const (continuous_apply 0)
    have h2 : IsClosed { h : Fin 2 → ℝ | -1 ≤ h 1 } :=
      isClosed_le continuous_const (continuous_apply 1)
    have h3 : IsClosed { h : Fin 2 → ℝ | 1 ≤ (h 0 + 1) * (h 1 + 1) } :=
      isClosed_le continuous_const
        (((continuous_apply 0).add continuous_const).mul ((continuous_apply 1).add continuous_const))
    exact h1.inter (h2.inter h3)
  have hLcv : Convex ℝ L := by
    rintro x ⟨hx0, hx1, hxp⟩ y ⟨hy0, hy1, hyp⟩ a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · show -1 ≤ a * x 0 + b * y 0; nlinarith
    · show -1 ≤ a * x 1 + b * y 1; nlinarith
    · show 1 ≤ (a * x 0 + b * y 0 + 1) * (a * x 1 + b * y 1 + 1)
      have hx0' : 0 ≤ x 0 + 1 := by linarith
      have hx1' : 0 ≤ x 1 + 1 := by linarith
      have hy0' : 0 ≤ y 0 + 1 := by linarith
      have hy1' : 0 ≤ y 1 + 1 := by linarith
      have hcross : 2 ≤ (x 0 + 1) * (y 1 + 1) + (y 0 + 1) * (x 1 + 1) := by
        have hsq : 0 ≤ ((x 0 + 1) * (y 1 + 1) - (y 0 + 1) * (x 1 + 1)) ^ 2 := sq_nonneg _
        have hprod : 1 ≤ ((x 0 + 1) * (y 1 + 1)) * ((y 0 + 1) * (x 1 + 1)) := by
          have : ((x 0 + 1) * (y 1 + 1)) * ((y 0 + 1) * (x 1 + 1)) =
              ((x 0 + 1) * (x 1 + 1)) * ((y 0 + 1) * (y 1 + 1)) := by ring
          rw [this]; nlinarith
        have hsum_nn : 0 ≤ (x 0 + 1) * (y 1 + 1) + (y 0 + 1) * (x 1 + 1) := by positivity
        nlinarith
      have hrew : (a * x 0 + b * y 0 + 1) * (a * x 1 + b * y 1 + 1) =
          a ^ 2 * ((x 0 + 1) * (x 1 + 1)) + b ^ 2 * ((y 0 + 1) * (y 1 + 1)) +
          a * b * ((x 0 + 1) * (y 1 + 1) + (y 0 + 1) * (x 1 + 1)) := by
        have h1 : a * x 0 + b * y 0 + 1 = a * (x 0 + 1) + b * (y 0 + 1) := by nlinarith
        have h2 : a * x 1 + b * y 1 + 1 = a * (x 1 + 1) + b * (y 1 + 1) := by nlinarith
        rw [h1, h2]; ring
      rw [hrew]
      have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
      nlinarith [sq_nonneg a, sq_nonneg b]
  have hL0 : (0 : Fin 2 → ℝ) ∈ L := by simp [L]
  have hfnot : f ∉ K + L := by
    rintro ⟨g, hg, h, ⟨_, _, hhp⟩, hgh⟩
    have h1 : g 1 + h 1 = f 1 := congr_fun hgh 1
    have hg1 : g 1 = 0 := hg
    have hf1 : f 1 = -1 := by simp [f]
    rw [hg1, zero_add, hf1] at h1
    rw [h1] at hhp
    norm_num at hhp
  obtain ⟨φ, hφf, hφK, hφL⟩ := hmain (Fin 2) K L f hKcl hKcv hK0 hLcl hLcv hL0 hfnot
  have hinner : ∀ u : Fin 2 → ℝ, innerProd u φ = (u 0 * φ 0 + u 1 * φ 1) / 2 := by
    intro u
    simp [innerProd, Fin.sum_univ_two]
    ring
  have hφ0 : φ 0 = 0 := by
    by_contra hne
    let g : Fin 2 → ℝ := fun i => if i = 0 then 4 / φ 0 else 0
    have hgK : g ∈ K := by simp [K, g]
    have hg1 := hφK g hgK
    rw [hinner] at hg1
    have : g 0 = 4 / φ 0 := by simp [g]
    have : g 1 = 0 := by simp [g]
    rw [‹g 0 = _›, ‹g 1 = _›, div_mul_cancel₀ _ hne] at hg1
    linarith
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [hinner] at hφf
  simp only [f, hφ0, mul_zero, zero_add, h10, ite_false, neg_one_mul] at hφf
  have hφ1_lt : φ 1 < -2 := by linarith
  let ε : ℝ := (-φ 1 - 2) / (2 * (-φ 1))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    apply div_pos <;> linarith
  let h : Fin 2 → ℝ := fun i => if i = 0 then ε⁻¹ - 1 else -1 + ε
  have hhL : h ∈ L := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [h, ite_true]; linarith [inv_pos.mpr hε_pos]
    · simp only [h, h10, ite_false]; linarith
    · simp only [h, ite_true, h10, ite_false]
      have : (ε⁻¹ - 1 + 1) * (-1 + ε + 1) = ε⁻¹ * ε := by ring
      rw [this, inv_mul_cancel₀ hε_pos.ne']
  have hbad := hφL h hhL
  rw [hinner] at hbad
  simp only [h, hφ0, mul_zero, zero_add, h10, ite_false] at hbad
  have hval : (-1 + ε) * φ 1 / 2 = 1 + (-φ 1 - 2) / 4 := by
    dsimp [ε]
    have hne : φ 1 ≠ 0 := by linarith
    field_simp [hne]
    ring
  linarith

lemma sep_two_convex_compact
    (Y : Type) [Fintype Y] [Nonempty Y] (K L : Set (Y → ℝ)) (f : Y → ℝ)
    (hKcl : IsClosed K) (hKcv : Convex ℝ K) (hK0 : (0 : Y → ℝ) ∈ K)
    (hLcl : IsClosed L) (hLcv : Convex ℝ L) (hL0 : (0 : Y → ℝ) ∈ L)
    (hcomp : IsCompact K ∨ IsCompact L)
    (hfnot : f ∉ K + L) :
    ∃ φ : Y → ℝ, innerProd f φ > 1 ∧
      (∀ g ∈ K, innerProd g φ ≤ 1) ∧ (∀ h ∈ L, innerProd h φ ≤ 1) := by
  have hKLcl : IsClosed (K + L) := by
    rcases hcomp with hKc | hLc
    · exact hLcl.add_left_of_isCompact hKc
    · rw [add_comm]; exact hKcl.add_left_of_isCompact hLc
  have hKLcv : Convex ℝ (K + L) := hKcv.add hLcv
  obtain ⟨ψ, t, hKL, hft⟩ := geometric_hahn_banach_closed_point hKLcv hKLcl hfnot
  obtain ⟨φ, hφ⟩ := linearFunctional_repr_innerProd ψ.toLinearMap
  have hKL' : ∀ w ∈ K + L, innerProd w φ < t := fun w hw => by rw [← hφ]; exact hKL w hw
  have hft' : t < innerProd f φ := by rw [← hφ]; exact hft
  have h0in : (0 : Y → ℝ) ∈ K + L := ⟨0, hK0, 0, hL0, add_zero 0⟩
  have ht_pos : 0 < t := by simpa [innerProd_zero_left] using hKL' 0 h0in
  refine ⟨t⁻¹ • φ, ?_, ?_, ?_⟩
  · rw [innerProd_smul_right]
    have : 1 = t⁻¹ * t := (inv_mul_cancel₀ ht_pos.ne').symm
    rw [this]
    exact mul_lt_mul_of_pos_left hft' (inv_pos.mpr ht_pos)
  · intro g hg
    rw [innerProd_smul_right]
    have hgin : g ∈ K + L := ⟨g, hg, 0, hL0, add_zero g⟩
    have hlt := (hKL' g hgin).le
    calc t⁻¹ * innerProd g φ ≤ t⁻¹ * t := mul_le_mul_of_nonneg_left hlt (inv_nonneg.mpr ht_pos.le)
      _ = 1 := inv_mul_cancel₀ ht_pos.ne'
  · intro h hh
    rw [innerProd_smul_right]
    have hhin : h ∈ K + L := ⟨0, hK0, h, hh, zero_add h⟩
    have hlt := (hKL' h hhin).le
    calc t⁻¹ * innerProd h φ ≤ t⁻¹ * t := mul_le_mul_of_nonneg_left hlt (inv_nonneg.mpr ht_pos.le)
      _ = 1 := inv_mul_cancel₀ ht_pos.ne'

/-! ### Claim 3: Lemma 2.5 (transfer:density) -/

def claim_3 : Prop :=
  ∀ (X : Type) [Fintype X] (ε η : ℝ), 0 < ε → 0 < η →
    ∀ (μ ν : X → ℝ), (∀ x, 0 ≤ μ x) → (∀ x, 0 ≤ ν x) →
    ∀ (N : Seminorm ℝ (X → ℝ)), (∀ h, N h = 0 → h = 0) →
    (∀ φ : X → ℝ, dualNorm N φ ≤ η⁻¹ → innerProd (μ - ν) (fnPosPart φ) ≤ ε) →
    ∀ f : X → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ μ x) →
    ∃ g : X → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ ν x) ∧ N ((1 + ε)⁻¹ • f - g) ≤ η

theorem prove_claim_3 : claim_3 := by
  intro X _ ε η hε hη μ ν hμ hν N hN hhyp f hf
  by_cases hXne : Nonempty X
  · haveI : Nonempty X := hXne
    by_contra hno
    push_neg at hno
    let K : Set (X → ℝ) := { g | ∀ x, 0 ≤ g x ∧ g x ≤ ν x }
    let L : Set (X → ℝ) := { h | N h ≤ η }
    have hKeq : K = Set.pi Set.univ (fun x => Set.Icc 0 (ν x)) := by
      ext g; simp only [K, Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Icc]
    have hKcomp : IsCompact K := by
      rw [hKeq]; exact isCompact_univ_pi fun x => isCompact_Icc
    have hKcl : IsClosed K := hKcomp.isClosed
    have hKcv : Convex ℝ K := by
      intro g₁ hg₁ g₂ hg₂ a b ha hb hab x
      constructor
      · exact add_nonneg (mul_nonneg ha (hg₁ x).1) (mul_nonneg hb (hg₂ x).1)
      · calc a * g₁ x + b * g₂ x ≤ a * ν x + b * ν x :=
              add_le_add (mul_le_mul_of_nonneg_left (hg₁ x).2 ha)
                (mul_le_mul_of_nonneg_left (hg₂ x).2 hb)
          _ = ν x := by rw [← add_mul, hab, one_mul]
    have hK0 : (0 : X → ℝ) ∈ K := fun x => ⟨le_refl 0, hν x⟩
    have hLcl : IsClosed L := isClosed_le (continuous_seminorm_fin N) continuous_const
    have hLcv : Convex ℝ L := by
      intro h₁ hh₁ h₂ hh₂ a b ha hb hab
      show N (a • h₁ + b • h₂) ≤ η
      calc N (a • h₁ + b • h₂) ≤ N (a • h₁) + N (b • h₂) := map_add_le_add N _ _
        _ = |a| * N h₁ + |b| * N h₂ := by simp [map_smul_eq_mul]
        _ = a * N h₁ + b * N h₂ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * η + b * η := add_le_add (mul_le_mul_of_nonneg_left hh₁ ha)
              (mul_le_mul_of_nonneg_left hh₂ hb)
        _ = η := by rw [← add_mul, hab, one_mul]
    have hL0 : (0 : X → ℝ) ∈ L := by simp [L, hη.le]
    have hfnot : (1 + ε)⁻¹ • f ∉ K + L := by
      rintro ⟨g, hg, h, hh, hgh⟩
      have : (1 + ε)⁻¹ • f - g = h := by rw [← hgh, add_sub_cancel_left]
      have hlt := hno g hg
      rw [this] at hlt
      change N h ≤ η at hh
      linarith
    obtain ⟨φ, hφf, hφK, hφL⟩ :=
      sep_two_convex_compact X K L ((1 + ε)⁻¹ • f) hKcl hKcv hK0 hLcl hLcv hL0 (Or.inl hKcomp) hfnot
    have h1 : 1 + ε < innerProd f φ := by
      rw [innerProd_smul_left] at hφf
      have hpos : 0 < 1 + ε := by linarith
      have := mul_lt_mul_of_pos_left hφf hpos
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] at this
      exact this
    have h2 : innerProd ν (fnPosPart φ) ≤ 1 := by
      classical
      let g : X → ℝ := fun x => if 0 ≤ φ x then ν x else 0
      have hgK : g ∈ K := fun x => by
        dsimp [g]; split_ifs
        · exact ⟨hν x, le_refl _⟩
        · exact ⟨le_refl 0, hν x⟩
      have hge : innerProd g φ = innerProd ν (fnPosPart φ) := by
        unfold innerProd fnPosPart
        congr 1; refine Finset.sum_congr rfl fun x _ => ?_
        dsimp [g]; split_ifs with hx
        · rw [max_eq_left hx]
        · push_neg at hx; rw [max_eq_right hx.le]; ring
      rw [← hge]; exact hφK g hgK
    have h3 : dualNorm N φ ≤ η⁻¹ := by
      rw [dualNorm_le_iff N hN φ (inv_nonneg.mpr hη.le)]
      intro u hu
      have hηu1 : η • u ∈ L := by
        show N (η • u) ≤ η
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hη]
        calc η * N u ≤ η * 1 := mul_le_mul_of_nonneg_left hu hη.le
          _ = η := mul_one η
      have hηu2 : -(η • u) ∈ L := by
        show N (-(η • u)) ≤ η
        rw [map_neg_eq_map]; exact hηu1
      have hle1 := hφL (η • u) hηu1
      have hle2 := hφL (-(η • u)) hηu2
      rw [innerProd_smul_left] at hle1
      rw [innerProd_neg_left, innerProd_smul_left] at hle2
      rw [abs_le]
      constructor
      · have := mul_le_mul_of_nonneg_left hle2 (inv_nonneg.mpr hη.le)
        have hne : η ≠ 0 := hη.ne'
        have hsimp : η⁻¹ * -(η * innerProd u φ) = -innerProd u φ := by field_simp [hne]
        rw [hsimp, mul_one] at this; linarith
      · have := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hη.le)
        rw [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul, mul_one] at this; exact this
    have h4 := hhyp φ h3
    rw [innerProd_sub_left] at h4
    have h5 : innerProd f φ ≤ innerProd f (fnPosPart φ) :=
      innerProd_mono_right (fun x => (hf x).1) (fun x => le_max_left _ _)
    have h6 : innerProd f (fnPosPart φ) ≤ innerProd μ (fnPosPart φ) :=
      innerProd_mono_left (fun x => le_max_right _ _) (fun x => (hf x).2)
    linarith
  · haveI : IsEmpty X := not_nonempty_iff.mp hXne
    refine ⟨0, fun x => isEmptyElim x, ?_⟩
    have h0 : (1 + ε)⁻¹ • f - (0 : X → ℝ) = 0 := funext fun x => isEmptyElim x
    rw [h0, map_zero]; exact hη.le

/-! ### Claim 4: Lemma 2.6 (transfer:colouring) -/

def claim_4 : Prop :=
  ∀ (X : Type) [Fintype X] (ε η : ℝ) (r : ℕ) (hr : 0 < r),
    0 < ε → 0 < η →
    ∀ (μ ν : X → ℝ), (∀ x, 0 ≤ μ x) → (∀ x, 0 ≤ ν x) →
    ∀ (N : Seminorm ℝ (X → ℝ)), (∀ h, N h = 0 → h = 0) →
    (∀ φ : Fin r → X → ℝ, (∀ i, dualNorm N (φ i) ≤ η⁻¹) →
      innerProd (μ - ν) (fnPosPart (maxFun r hr φ)) ≤ ε) →
    ∀ f : Fin r → X → ℝ, (∀ i x, 0 ≤ f i x) → (∀ x, ∑ i, f i x ≤ μ x) →
    ∃ g : Fin r → X → ℝ, (∀ i x, 0 ≤ g i x) ∧ (∀ x, ∑ i, g i x ≤ ν x) ∧
      ∀ i, N ((1 + ε)⁻¹ • f i - g i) ≤ η

theorem prove_claim_4 : claim_4 := by
  intro X _ ε η r hr hε hη μ ν hμ hν N hN hhyp f hf0 hfsum
  classical
  haveI : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  by_cases hXne : Nonempty X
  · haveI : Nonempty X := hXne
    by_contra hno
    push_neg at hno
    let K : Set (Fin r × X → ℝ) :=
      { g | (∀ p, 0 ≤ g p) ∧ ∀ x, ∑ i : Fin r, g (i, x) ≤ ν x }
    let L : Set (Fin r × X → ℝ) :=
      { h | ∀ i : Fin r, N (fun x => h (i, x)) ≤ η }
    let fFlat : Fin r × X → ℝ := fun p => f p.1 p.2
    have hKcl : IsClosed K := by
      have h1 : IsClosed { g : Fin r × X → ℝ | ∀ p, 0 ≤ g p } := by
        rw [Set.setOf_forall]
        exact isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)
      have h2 : IsClosed { g : Fin r × X → ℝ | ∀ x, ∑ i : Fin r, g (i, x) ≤ ν x } := by
        rw [Set.setOf_forall]
        exact isClosed_iInter fun x =>
          isClosed_le (by fun_prop) continuous_const
      exact h1.inter h2
    have hKcomp : IsCompact K := by
      have hsub : K ⊆ Set.pi Set.univ (fun p : Fin r × X => Set.Icc 0 (ν p.2)) := by
        rintro g ⟨hg0, hgsum⟩ ⟨i, x⟩ _
        refine ⟨hg0 (i, x), ?_⟩
        calc g (i, x) ≤ ∑ j : Fin r, g (j, x) :=
              Finset.single_le_sum (fun j _ => hg0 (j, x)) (Finset.mem_univ i)
          _ ≤ ν x := hgsum x
      exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hKcl hsub
    have hKcv : Convex ℝ K := by
      rintro g₁ ⟨hg₁0, hg₁s⟩ g₂ ⟨hg₂0, hg₂s⟩ a b ha hb hab
      refine ⟨fun p => add_nonneg (mul_nonneg ha (hg₁0 p)) (mul_nonneg hb (hg₂0 p)), fun x => ?_⟩
      show ∑ i : Fin r, (a * g₁ (i, x) + b * g₂ (i, x)) ≤ ν x
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      calc a * ∑ i, g₁ (i, x) + b * ∑ i, g₂ (i, x) ≤ a * ν x + b * ν x :=
            add_le_add (mul_le_mul_of_nonneg_left (hg₁s x) ha)
              (mul_le_mul_of_nonneg_left (hg₂s x) hb)
        _ = ν x := by rw [← add_mul, hab, one_mul]
    have hK0 : (0 : Fin r × X → ℝ) ∈ K := ⟨fun _ => le_refl 0, fun x => by simp [hν x]⟩
    have hLcl : IsClosed L := by
      show IsClosed { h : Fin r × X → ℝ | ∀ i : Fin r, N (fun x => h (i, x)) ≤ η }
      rw [Set.setOf_forall]
      refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
      exact (continuous_seminorm_fin N).comp (continuous_pi fun x => continuous_apply (i, x))
    have hLcv : Convex ℝ L := by
      intro h₁ hh₁ h₂ hh₂ a b ha hb hab i
      show N (a • (fun x => h₁ (i, x)) + b • (fun x => h₂ (i, x))) ≤ η
      calc N (a • (fun x => h₁ (i, x)) + b • (fun x => h₂ (i, x)))
          ≤ N (a • (fun x => h₁ (i, x))) + N (b • (fun x => h₂ (i, x))) := map_add_le_add N _ _
        _ = a * N (fun x => h₁ (i, x)) + b * N (fun x => h₂ (i, x)) := by
            simp [map_smul_eq_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * η + b * η := add_le_add (mul_le_mul_of_nonneg_left (hh₁ i) ha)
              (mul_le_mul_of_nonneg_left (hh₂ i) hb)
        _ = η := by rw [← add_mul, hab, one_mul]
    have hL0 : (0 : Fin r × X → ℝ) ∈ L := fun _ => by
      show N (0 : X → ℝ) ≤ η
      rw [map_zero]; exact hη.le
    have hfnot : (1 + ε)⁻¹ • fFlat ∉ K + L := by
      rintro ⟨g, ⟨hg0, hgs⟩, h, hh, hgh⟩
      obtain ⟨i, hi⟩ := hno (fun i x => g (i, x)) (fun i x => hg0 (i, x)) hgs
      have heq : (1 + ε)⁻¹ • f i - (fun x => g (i, x)) = (fun x => h (i, x)) := by
        ext x
        have hx := congr_fun hgh (i, x)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fFlat] at hx
        show (1 + ε)⁻¹ * f i x - g (i, x) = h (i, x)
        linarith
      rw [heq] at hi
      linarith [hh i]
    obtain ⟨φFlat, hφf, hφK, hφL⟩ :=
      sep_two_convex_compact (Fin r × X) K L ((1 + ε)⁻¹ • fFlat) hKcl hKcv hK0 hLcl hLcv hL0
        (Or.inl hKcomp) hfnot
    let φ : Fin r → X → ℝ := fun i x => (r : ℝ)⁻¹ * φFlat (i, x)
    have hsum_inner : ∀ u : Fin r × X → ℝ,
        innerProd u φFlat = ∑ i : Fin r, innerProd (fun x => u (i, x)) (φ i) := by
      intro u
      unfold innerProd
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_inv,
        Fintype.sum_prod_type]
      simp only [φ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    have h1 : 1 + ε < ∑ i : Fin r, innerProd (f i) (φ i) := by
      rw [innerProd_smul_left, hsum_inner] at hφf
      have hpos : 0 < 1 + ε := by linarith
      have := mul_lt_mul_of_pos_left hφf hpos
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] at this
      exact this
    have h2 : innerProd ν (fnPosPart (maxFun r hr φ)) ≤ 1 := by
      have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)
      have hex : ∀ x : X, ∃ i₀ : Fin r, φ i₀ x = maxFun r hr φ x := fun x => by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i => φ i x)
        exact ⟨i₀, hi₀.symm⟩
      choose i₀ hi₀ using hex
      let g : Fin r × X → ℝ := fun p =>
        if p.1 = i₀ p.2 ∧ 0 ≤ φ p.1 p.2 then ν p.2 else 0
      have hgK : g ∈ K := by
        refine ⟨fun p => ?_, fun x => ?_⟩
        · dsimp [g]; split_ifs
          · exact hν p.2
          · exact le_refl 0
        · calc ∑ i : Fin r, g (i, x)
              ≤ ∑ i : Fin r, if i = i₀ x then ν x else 0 := by
                refine Finset.sum_le_sum fun i _ => ?_
                dsimp [g]; split_ifs with h1 h2
                · exact le_refl _
                · exact absurd h1.1 h2
                · exact hν x
                · exact le_refl (0 : ℝ)
            _ = ν x := by simp
      have hge : innerProd g φFlat = innerProd ν (fnPosPart (maxFun r hr φ)) := by
        rw [hsum_inner]
        unfold innerProd
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        have hterm : ∑ i : Fin r, g (i, x) * φ i x =
            (if 0 ≤ φ (i₀ x) x then ν x * φ (i₀ x) x else 0) := by
          rw [Finset.sum_eq_single (i₀ x)]
          · dsimp [g]; by_cases hx0 : 0 ≤ φ (i₀ x) x <;> simp [hx0]
          · intro i _ hne
            dsimp [g]; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hterm, hi₀ x]
        unfold fnPosPart
        split_ifs with hx
        · rw [max_eq_left hx]
        · push_neg at hx; rw [max_eq_right hx.le, mul_zero]
      rw [← hge]; exact hφK g hgK
    have h3 : ∀ i : Fin r, dualNorm N (φ i) ≤ η⁻¹ := by
      intro i
      rw [dualNorm_le_iff N hN (φ i) (inv_nonneg.mpr hη.le)]
      intro u hu
      let hpos : Fin r × X → ℝ := fun p => if p.1 = i then η * u p.2 else 0
      let hneg : Fin r × X → ℝ := fun p => if p.1 = i then -(η * u p.2) else 0
      have hhposL : hpos ∈ L := by
        intro j
        by_cases hj : j = i
        · subst hj
          have : (fun x => hpos (j, x)) = η • u := by ext x; simp [hpos]
          rw [this, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hη]
          calc η * N u ≤ η * 1 := mul_le_mul_of_nonneg_left hu hη.le
            _ = η := mul_one η
        · have : (fun x => hpos (j, x)) = 0 := by ext x; simp [hpos, hj]
          rw [this, map_zero]; exact hη.le
      have hhnegL : hneg ∈ L := by
        intro j
        by_cases hj : j = i
        · subst hj
          have : (fun x => hneg (j, x)) = -(η • u) := by ext x; simp [hneg]
          rw [this, map_neg_eq_map, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hη]
          calc η * N u ≤ η * 1 := mul_le_mul_of_nonneg_left hu hη.le
            _ = η := mul_one η
        · have : (fun x => hneg (j, x)) = 0 := by ext x; simp [hneg, hj]
          rw [this, map_zero]; exact hη.le
      have hle1 := hφL hpos hhposL
      have hle2 := hφL hneg hhnegL
      rw [hsum_inner] at hle1 hle2
      have heq1 : ∑ j : Fin r, innerProd (fun x => hpos (j, x)) (φ j) = η * innerProd u (φ i) := by
        rw [Finset.sum_eq_single i]
        · have : (fun x => hpos (i, x)) = η • u := by ext x; simp [hpos]
          rw [this, innerProd_smul_left]
        · intro j _ hj
          have : (fun x => hpos (j, x)) = 0 := by ext x; simp [hpos, hj]
          rw [this, innerProd_zero_left]
        · intro h; exact absurd (Finset.mem_univ _) h
      have heq2 : ∑ j : Fin r, innerProd (fun x => hneg (j, x)) (φ j) = -(η * innerProd u (φ i)) := by
        rw [Finset.sum_eq_single i]
        · have : (fun x => hneg (i, x)) = -(η • u) := by ext x; simp [hneg]
          rw [this, innerProd_neg_left, innerProd_smul_left]
        · intro j _ hj
          have : (fun x => hneg (j, x)) = 0 := by ext x; simp [hneg, hj]
          rw [this, innerProd_zero_left]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [heq1] at hle1
      rw [heq2] at hle2
      rw [abs_le]
      constructor
      · have := mul_le_mul_of_nonneg_left hle2 (inv_nonneg.mpr hη.le)
        have hsimp : η⁻¹ * -(η * innerProd u (φ i)) = -innerProd u (φ i) := by field_simp [hη.ne']
        rw [hsimp, mul_one] at this; linarith
      · have := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hη.le)
        rw [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul, mul_one] at this; exact this
    have h4 := hhyp φ h3
    rw [innerProd_sub_left] at h4
    have h5 : ∑ i : Fin r, innerProd (f i) (φ i) ≤
        ∑ i : Fin r, innerProd (f i) (fnPosPart (maxFun r hr φ)) := by
      refine Finset.sum_le_sum fun i _ => innerProd_mono_right (hf0 i) fun x => ?_
      exact le_trans (Finset.le_sup' (fun j => φ j x) (Finset.mem_univ i)) (le_max_left _ _)
    have h6 : ∑ i : Fin r, innerProd (f i) (fnPosPart (maxFun r hr φ)) =
        innerProd (fun x => ∑ i, f i x) (fnPosPart (maxFun r hr φ)) := by
      unfold innerProd
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    have h7 : innerProd (fun x => ∑ i, f i x) (fnPosPart (maxFun r hr φ)) ≤
        innerProd μ (fnPosPart (maxFun r hr φ)) :=
      innerProd_mono_left (fun x => le_max_right _ _) hfsum
    linarith
  · haveI : IsEmpty X := not_nonempty_iff.mp hXne
    refine ⟨0, fun _ x => isEmptyElim x, fun x => isEmptyElim x, fun i => ?_⟩
    have h0 : (1 + ε)⁻¹ • f i - (0 : Fin r → X → ℝ) i = 0 := funext fun x => isEmptyElim x
    rw [h0, map_zero]; exact hη.le

/-! ### Helper lemmas for Section 3 (homogeneity & convolutions) -/

lemma card_S_eq_card_X_mul_S_j {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (S : Finset (Fin k → X)) (hS : IsHomogeneous S) (j : Fin k) (x₀ : X) :
    S.card = Fintype.card X * (S_j S j x₀).card := by
  have hpart : S.card = ∑ x : X, (S_j S j x).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext s; simp [S_j]
    · intro x _ y _ hxy
      exact Finset.disjoint_left.mpr fun s hsx hsy => by
        simp only [S_j, Finset.mem_filter] at hsx hsy
        exact hxy (hsx.2.symm.trans hsy.2)
  rw [hpart]
  calc ∑ x : X, (S_j S j x).card = ∑ _x : X, (S_j S j x₀).card :=
        Finset.sum_congr rfl fun x _ => hS j x x₀
    _ = Fintype.card X * (S_j S j x₀).card := by simp [Finset.sum_const]

lemma avg_prod_eq_innerProd_conv {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {k : ℕ}
    (S : Finset (Fin k → X)) (hSne : S.Nonempty) (hS : IsHomogeneous S)
    (j : Fin k) (h : Fin k → X → ℝ) :
    avg S (fun s => ∏ i : Fin k, h i (s i)) = innerProd (h j) (conv S j h) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hcard := card_S_eq_card_X_mul_S_j S hS j x₀
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hSjpos : ∀ x : X, (S_j S j x).card = (S_j S j x₀).card := fun x => hS j x x₀
  unfold conv avg innerProd
  have hsum : ∑ s ∈ S, ∏ i : Fin k, h i (s i) =
      ∑ x : X, h j x * ∑ s ∈ S_j S j x, ∏ i ∈ Finset.univ.erase j, h i (s i) := by
    have hbi : S = Finset.univ.biUnion (fun x : X => S_j S j x) := by
      ext s; simp [S_j]
    conv_lhs => rw [hbi]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      simp only [S_j, Finset.mem_filter] at hs
      rw [← Finset.mul_prod_erase Finset.univ (fun i => h i (s i)) (Finset.mem_univ j), hs.2]
    · intro x _ y _ hxy
      exact Finset.disjoint_left.mpr fun s hsx hsy => by
        simp only [S_j, Finset.mem_filter] at hsx hsy
        exact hxy (hsx.2.symm.trans hsy.2)
  rw [hsum, hcard, Nat.cast_mul, mul_inv]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  rw [hSjpos x]; ring

lemma prod_sub_prod_telescope {k : ℕ} (a b : Fin k → ℝ) :
    (∏ i : Fin k, a i) - (∏ i : Fin k, b i) =
      ∑ j : Fin k, (a j - b j) *
        ∏ i ∈ Finset.univ.erase j, (if i < j then b i else a i) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hsplit : ∀ f : Fin (n + 1) → ℝ,
        ∏ i : Fin (n + 1), f i = (∏ i : Fin n, f i.castSucc) * f (Fin.last n) :=
      fun f => Fin.prod_univ_castSucc f
    rw [hsplit a, hsplit b, Fin.sum_univ_castSucc]
    have hlast : (∏ i ∈ Finset.univ.erase (Fin.last n),
        (if i < Fin.last n then b i else a i)) = ∏ i : Fin n, b i.castSucc := by
      have hsub : Finset.univ.erase (Fin.last n) = Finset.univ.map (Fin.castSuccEmb) := by
        ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
          Fin.castSuccEmb_apply, true_and]
        constructor
        · intro hi; exact ⟨i.castPred hi, Fin.castSucc_castPred i hi⟩
        · rintro ⟨j, rfl⟩; exact Fin.castSucc_ne_last j
      rw [hsub, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Fin.castSucc_lt_last]
    have hcast : ∀ j : Fin n,
        (∏ i ∈ Finset.univ.erase j.castSucc,
          (if i < j.castSucc then b i else a i)) =
        (∏ i ∈ Finset.univ.erase j, (if i < j then b i.castSucc else a i.castSucc)) *
          a (Fin.last n) := by
      intro j
      have hmem : Fin.last n ∈ Finset.univ.erase j.castSucc :=
        Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last j).symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hmem]
      have hnotlt : ¬ (Fin.last n < j.castSucc) := not_lt.mpr (Fin.le_last _)
      rw [if_neg hnotlt, mul_comm]
      congr 1
      have hmap : (Finset.univ.erase j.castSucc).erase (Fin.last n) =
          (Finset.univ.erase j).map Fin.castSuccEmb := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
          Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨i.castPred h1, ?_, Fin.castSucc_castPred i h1⟩
          intro heq; apply h2
          rw [← Fin.castSucc_castPred i h1, heq]
        · rintro ⟨l, hl, rfl⟩
          exact ⟨Fin.castSucc_ne_last l, fun h => hl (Fin.castSucc_injective _ h)⟩
      rw [hmap, Finset.prod_map]
      refine Finset.prod_congr rfl fun l _ => ?_
      simp [Fin.castSucc_lt_castSucc_iff]
    simp_rw [hcast, hlast]
    have hih := ih (fun i => a i.castSucc) (fun i => b i.castSucc)
    have hmul : ∑ x : Fin n,
        (a x.castSucc - b x.castSucc) *
          ((∏ i ∈ Finset.univ.erase x, if i < x then b i.castSucc else a i.castSucc) *
            a (Fin.last n)) =
        ((∏ i : Fin n, a i.castSucc) - (∏ i : Fin n, b i.castSucc)) * a (Fin.last n) := by
      rw [hih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hmul]; ring

/-! ### Claim 5: Lemma 3.3 (uselesslemma) -/

def claim_5 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (k : ℕ) (S : Finset (Fin k → X)),
    IsHomogeneous S →
    ∀ f g : X → ℝ,
      |avg S (fun s => ∏ i : Fin k, f (s i)) - avg S (fun s => ∏ i : Fin k, g (s i))| ≤
        ∑ j : Fin k, |innerProd (f - g) (conv S j (fun i => if i < j then g else f))|

theorem prove_claim_5 : claim_5 := by
  intro X _ _ k S hS f g
  by_cases hSne : S.Nonempty
  · by_cases hXne : Nonempty X
    · haveI : Nonempty X := hXne
      have h1 : avg S (fun s => ∏ i : Fin k, f (s i)) - avg S (fun s => ∏ i : Fin k, g (s i)) =
          ∑ j : Fin k, innerProd (f - g) (conv S j (fun i => if i < j then g else f)) := by
        have hsub : avg S (fun s => ∏ i : Fin k, f (s i)) - avg S (fun s => ∏ i : Fin k, g (s i)) =
            avg S (fun s => (∏ i : Fin k, f (s i)) - (∏ i : Fin k, g (s i))) := by
          simp [avg, Finset.sum_sub_distrib, mul_sub]
        rw [hsub]
        have htel : avg S (fun s => (∏ i : Fin k, f (s i)) - (∏ i : Fin k, g (s i))) =
            ∑ j : Fin k, avg S (fun s => (f (s j) - g (s j)) *
              ∏ i ∈ Finset.univ.erase j, (if i < j then g (s i) else f (s i))) := by
          unfold avg
          have hpt : ∀ s : Fin k → X, (∏ i : Fin k, f (s i)) - (∏ i : Fin k, g (s i)) =
              ∑ j : Fin k, (f (s j) - g (s j)) *
                ∏ i ∈ Finset.univ.erase j, (if i < j then g (s i) else f (s i)) :=
            fun s => prod_sub_prod_telescope (fun i => f (s i)) (fun i => g (s i))
          simp_rw [hpt]
          rw [Finset.sum_comm, Finset.mul_sum]
        rw [htel]
        refine Finset.sum_congr rfl fun j _ => ?_
        let h : Fin k → X → ℝ := fun i => if i = j then f - g else if i < j then g else f
        have hprod : ∀ s : Fin k → X,
            (f (s j) - g (s j)) * ∏ i ∈ Finset.univ.erase j, (if i < j then g (s i) else f (s i)) =
            ∏ i : Fin k, h i (s i) := by
          intro s
          rw [← Finset.mul_prod_erase Finset.univ (fun i => h i (s i)) (Finset.mem_univ j)]
          congr 1
          · simp [h]
          · refine Finset.prod_congr rfl fun i hi => ?_
            have hne : i ≠ j := (Finset.mem_erase.mp hi).1
            simp only [h, if_neg hne]
            split_ifs <;> rfl
        simp_rw [hprod]
        rw [avg_prod_eq_innerProd_conv S hSne hS j h]
        have hhj : h j = f - g := by simp [h]
        have hconv : conv S j h = conv S j (fun i => if i < j then g else f) := by
          ext x; unfold conv avg; congr 1
          refine Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          simp only [h, if_neg hne]
        rw [hhj, hconv]
      rw [h1]
      exact Finset.abs_sum_le_sum_abs _ _
    · haveI : IsEmpty X := not_nonempty_iff.mp hXne
      have hk0 : k = 0 := by
        obtain ⟨s, _⟩ := hSne
        by_contra hk
        exact isEmptyElim (s ⟨0, Nat.pos_of_ne_zero hk⟩)
      subst hk0
      simp [avg]
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    subst hSne
    simp [avg]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-! ### Helper lemmas for Lemma 3.5 & Corollary 3.7 -/

lemma conv_nonneg {X : Type*} [DecidableEq X] {k : ℕ} (S : Finset (Fin k → X))
    (j : Fin k) (h : Fin k → X → ℝ) (hh : ∀ i x, 0 ≤ h i x) (x : X) :
    0 ≤ conv S j h x := by
  unfold conv avg
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ =>
    Finset.prod_nonneg fun i _ => hh i (s i))

lemma conv_mono {X : Type*} [DecidableEq X] {k : ℕ} (S : Finset (Fin k → X))
    (j : Fin k) {h₁ h₂ : Fin k → X → ℝ} (h₁0 : ∀ i x, 0 ≤ h₁ i x)
    (hle : ∀ i, i ≠ j → ∀ x, h₁ i x ≤ h₂ i x) (x : X) :
    conv S j h₁ x ≤ conv S j h₂ x := by
  unfold conv avg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun s _ => finset_prod_le_prod (fun i _ => h₁0 i (s i)) fun i hi =>
    hle i (Finset.mem_erase.mp hi).1 (s i)

lemma conv_le_one {X : Type*} [DecidableEq X] {k : ℕ} (S : Finset (Fin k → X))
    (j : Fin k) (h : Fin k → X → ℝ) (h0 : ∀ i x, 0 ≤ h i x) (h1 : ∀ i x, h i x ≤ 1) (x : X) :
    conv S j h x ≤ 1 := by
  unfold conv avg
  by_cases hc : (S_j S j x).card = 0
  · simp [hc]
  · have hpos : (0 : ℝ) < ((S_j S j x).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    calc ((S_j S j x).card : ℝ)⁻¹ * ∑ s ∈ S_j S j x, ∏ i ∈ Finset.univ.erase j, h i (s i)
        ≤ ((S_j S j x).card : ℝ)⁻¹ * ∑ _s ∈ S_j S j x, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
            finset_prod_le_one (fun i _ => h0 i (s i)) (fun i _ => h1 i (s i))) (by positivity)
      _ = 1 := by simp [Finset.sum_const, inv_mul_cancel₀ hpos.ne']

lemma conv_ones_eq_one {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {k : ℕ}
    (S : Finset (Fin k → X)) (hSne : S.Nonempty) (hS : IsHomogeneous S) (j : Fin k) (x : X) :
    conv S j (fun _ _ => 1) x = 1 := by
  have hcard := card_S_eq_card_X_mul_S_j S hS j x
  have hSjpos : (S_j S j x).card ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hcard; exact hSne.card_pos.ne' hcard
  unfold conv avg
  have hne : ((S_j S j x).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSjpos
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hne

lemma sub_min_mono {a b : ℝ} (h : a ≤ b) : a - min a 2 ≤ b - min b 2 := by
  rcases le_total a 2 with ha | ha <;> rcases le_total b 2 with hb | hb <;>
    simp [min_eq_left, min_eq_right, ha, hb] <;> linarith

lemma card_not_injective_fin_le {k m : ℕ} (hm : 0 < m) :
    ((Finset.univ.filter fun idx : Fin k → Fin m => ¬ Function.Injective idx).card : ℝ) ≤
      (k : ℝ) ^ 2 / 2 * (m : ℝ) ^ (k - 1) := by
  classical
  have hsub : (Finset.univ.filter fun idx : Fin k → Fin m => ¬ Function.Injective idx) ⊆
      (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).biUnion
        (fun p => Finset.univ.filter fun idx : Fin k → Fin m => idx p.1 = idx p.2) := by
    intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Injective, not_forall] at hidx
    obtain ⟨a, b, hab, hne⟩ := hidx
    rw [Finset.mem_biUnion]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(a, b), by simp [hlt], by simp [hab]⟩
    · exact ⟨(b, a), by simp [hgt], by simp [hab.symm]⟩
  have h1 : (Finset.univ.filter fun idx : Fin k → Fin m => ¬ Function.Injective idx).card ≤
      ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2),
        (Finset.univ.filter fun idx : Fin k → Fin m => idx p.1 = idx p.2).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hfib : ∀ p : Fin k × Fin k, p.1 < p.2 →
      (Finset.univ.filter fun idx : Fin k → Fin m => idx p.1 = idx p.2).card = m ^ (k - 1) := by
    intro ⟨a, b⟩ hab
    have hne : a ≠ b := hab.ne
    let e : { idx : Fin k → Fin m // idx a = idx b } ≃ ({ i : Fin k // i ≠ b } → Fin m) :=
      { toFun := fun f i => f.1 i.1
        invFun := fun g => ⟨fun i => if hi : i = b then g ⟨a, hne⟩ else g ⟨i, hi⟩,
          by simp [hne]⟩
        left_inv := fun ⟨f, hf⟩ => by
          ext i; dsimp; split_ifs with hi
          · rw [hi, hf]
          · rfl
        right_inv := fun g => by
          ext ⟨i, hi⟩; simp [hi] }
    have hcard1 : (Finset.univ.filter fun idx : Fin k → Fin m => idx a = idx b).card =
        Fintype.card { idx : Fin k → Fin m // idx a = idx b } :=
      (Fintype.card_subtype _).symm
    rw [hcard1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
    have hcard_sub : Fintype.card { i : Fin k // i ≠ b } = k - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [hcard_sub]
  have hpairs : ((Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).card : ℝ) ≤
      (k : ℝ) ^ 2 / 2 := by
    have h2 : 2 * (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).card ≤ k * k := by
      let A := Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2
      let B := Finset.univ.filter fun p : Fin k × Fin k => p.2 < p.1
      have hAB : A.card = B.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
        · intro p₁ _ p₂ _ h
          exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
        · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro p hA hB
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
        exact lt_asymm hA hB
      have hunion : (A ∪ B).card ≤ Fintype.card (Fin k × Fin k) := Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj, ← hAB, ← two_mul, Fintype.card_prod,
        Fintype.card_fin] at hunion
      exact hunion
    have h2' : (2 : ℝ) * ((Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).card : ℝ) ≤
        (k : ℝ) * (k : ℝ) := by exact_mod_cast h2
    nlinarith
  have hsum : (∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2),
      (Finset.univ.filter fun idx : Fin k → Fin m => idx p.1 = idx p.2).card) =
      (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).card * m ^ (k - 1) := by
    rw [Finset.sum_congr rfl fun p hp => hfib p (Finset.mem_filter.mp hp).2, Finset.sum_const,
      smul_eq_mul]
  rw [hsum] at h1
  calc ((Finset.univ.filter fun idx : Fin k → Fin m => ¬ Function.Injective idx).card : ℝ)
      ≤ ((Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).card : ℝ) *
          (m : ℝ) ^ (k - 1) := by exact_mod_cast h1
    _ ≤ (k : ℝ) ^ 2 / 2 * (m : ℝ) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right hpairs (by positivity)

lemma card_not_inj_on_gt_le {k m : ℕ} (hm : 0 < m) (j : Fin k) :
    ((Finset.univ.filter fun idx : Fin k → Fin m =>
        ¬ ∀ a b : Fin k, j < a → j < b → a ≠ b → idx a ≠ idx b).card : ℝ) ≤
      (k : ℝ) ^ 2 / 2 * (m : ℝ) ^ (k - 1) := by
  have hsub : (Finset.univ.filter fun idx : Fin k → Fin m =>
        ¬ ∀ a b : Fin k, j < a → j < b → a ≠ b → idx a ≠ idx b) ⊆
      (Finset.univ.filter fun idx : Fin k → Fin m => ¬ Function.Injective idx) := by
    intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
    intro hinj; apply hidx
    intro a b _ _ hab heq; exact hab (hinj heq)
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (card_not_injective_fin_le hm)

/-! ### Claim 6: Lemma 3.5 (precounting) -/

def claim_6 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (k : ℕ) (hk : 0 < k)
    (S : Finset (Fin k → X)), IsHomogeneous S →
    ∀ (η : ℝ) (m : ℕ), 0 < η → (2 * (k : ℝ) ^ 3 / η ≤ (m : ℝ)) →
    ∀ (μ : Fin m → X → ℝ),
      (∀ i x, 0 ≤ μ i x) →
      (∀ i, L1Norm (μ i) ≤ 2) →
      (∀ idx : Fin k → Fin m,
        (∀ a b : Fin k, ⟨0, hk⟩ < a → ⟨0, hk⟩ < b → a ≠ b → idx a ≠ idx b) →
        L1Norm (conv S ⟨0, hk⟩ (fun a => μ (idx a)) - cappedConv S ⟨0, hk⟩ (fun a => μ (idx a))) ≤ η) →
      (∀ (j : Fin k), ⟨0, hk⟩ < j → ∀ idx : Fin k → Fin m,
        (∀ a b : Fin k, j < a → j < b → a ≠ b → idx a ≠ idx b) →
        ∀ x, conv S j (fun a => if a < j then (fun _ => 1) else μ (idx a)) x ≤ 2) →
      ∀ (f : Fin m → X → ℝ), (∀ i x, 0 ≤ f i x ∧ f i x ≤ μ i x) →
      ∀ (g : X → ℝ), (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
      |(avg (Finset.univ : Finset (Fin k → Fin m))
          (fun idx => innerProd (f (idx ⟨0, hk⟩)) (cappedConv S ⟨0, hk⟩ (fun a => f (idx a)))) -
        innerProd g (conv S ⟨0, hk⟩ (fun _ => g))) -
       ∑ j : Fin k, innerProd ((fun x => avg Finset.univ (fun i => f i x)) - g)
          (fun x => avg (Finset.univ : Finset (Fin k → Fin m))
            (fun idx => cappedConv S j (fun a => if a < j then g else f (idx a)) x))| ≤ 2 * η

lemma prove_claim_6_aux
    (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (k : ℕ) (hk : 0 < k)
    (S : Finset (Fin k → X)) (hSne : S.Nonempty) (hS : IsHomogeneous S)
    (η : ℝ) (m : ℕ) (hη : 0 < η) (hm : 2 * (k : ℝ) ^ 3 / η ≤ (m : ℝ))
    (μ : Fin m → X → ℝ) (hμ0 : ∀ i x, 0 ≤ μ i x) (hμ1 : ∀ i, L1Norm (μ i) ≤ 2)
    (hP1 : ∀ idx : Fin k → Fin m,
      (∀ a b : Fin k, ⟨0, hk⟩ < a → ⟨0, hk⟩ < b → a ≠ b → idx a ≠ idx b) →
      L1Norm (conv S ⟨0, hk⟩ (fun a => μ (idx a)) - cappedConv S ⟨0, hk⟩ (fun a => μ (idx a))) ≤ η)
    (hP2 : ∀ (j : Fin k), ⟨0, hk⟩ < j → ∀ idx : Fin k → Fin m,
      (∀ a b : Fin k, j < a → j < b → a ≠ b → idx a ≠ idx b) →
      ∀ x, conv S j (fun a => if a < j then (fun _ => 1) else μ (idx a)) x ≤ 2)
    (f : Fin m → X → ℝ) (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ μ i x)
    (g : X → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    |(avg (Finset.univ : Finset (Fin k → Fin m))
        (fun idx => innerProd (f (idx ⟨0, hk⟩)) (cappedConv S ⟨0, hk⟩ (fun a => f (idx a)))) -
      innerProd g (conv S ⟨0, hk⟩ (fun _ => g))) -
     ∑ j : Fin k, innerProd ((fun x => avg Finset.univ (fun i => f i x)) - g)
        (fun x => avg (Finset.univ : Finset (Fin k → Fin m))
          (fun idx => cappedConv S j (fun a => if a < j then g else f (idx a)) x))| ≤ 2 * η := by
  classical
  have hm_pos : 0 < m := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hpos : (0 : ℝ) < 2 * (k : ℝ) ^ 3 / η := by positivity
    have : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hpos hm
    exact Nat.cast_pos.mp this
  haveI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
  let fbar : X → ℝ := fun x => avg Finset.univ (fun i : Fin m => f i x)
  let j0 : Fin k := ⟨0, hk⟩
  have havg_indep : ∀ (j : Fin k),
      avg (Finset.univ : Finset (Fin k → Fin m))
        (fun idx => innerProd (f (idx j) - g)
          (cappedConv S j (fun a => if a < j then g else f (idx a)))) =
      innerProd (fbar - g) (fun x => avg (Finset.univ : Finset (Fin k → Fin m))
        (fun idx => cappedConv S j (fun a => if a < j then g else f (idx a)) x)) := by
    intro j
    have hcard_all : ((Finset.univ : Finset (Fin k → Fin m)).card : ℝ) = (m : ℝ) ^ k := by
      simp
    unfold avg innerProd
    simp only [Pi.sub_apply, fbar, avg, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow]
    have hswap : ∑ idx : Fin k → Fin m, (Fintype.card X : ℝ)⁻¹ *
        ∑ x : X, (f (idx j) x - g x) *
          cappedConv S j (fun a => if a < j then g else f (idx a)) x =
        (Fintype.card X : ℝ)⁻¹ * ∑ x : X, ∑ idx : Fin k → Fin m,
          (f (idx j) x - g x) *
            cappedConv S j (fun a => if a < j then g else f (idx a)) x := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hswap, ← mul_assoc, mul_comm ((m : ℝ) ^ k)⁻¹, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hfact : ∀ x : X,
        ∑ idx : Fin k → Fin m, (f (idx j) x - g x) *
          cappedConv S j (fun a => if a < j then g else f (idx a)) x =
        ((m : ℝ)⁻¹ * ∑ i : Fin m, f i x - g x) *
          ∑ idx : Fin k → Fin m,
            cappedConv S j (fun a => if a < j then g else f (idx a)) x := by
      intro x
      let e : (Fin k → Fin m) ≃ Fin m × ({ a : Fin k // a ≠ j } → Fin m) :=
        { toFun := fun idx => (idx j, fun a => idx a.1)
          invFun := fun p a => if ha : a = j then p.1 else p.2 ⟨a, ha⟩
          left_inv := fun idx => by
            ext a; dsimp; split_ifs with ha
            · rw [ha]
            · rfl
          right_inv := fun ⟨i, r⟩ => by
            apply Prod.ext
            · simp
            · ext ⟨a, ha⟩; simp [ha] }
      have hcc_indep : ∀ (i₁ i₂ : Fin m) (r : { a : Fin k // a ≠ j } → Fin m),
          cappedConv S j (fun a => if a < j then g else f (e.symm (i₁, r) a)) x =
          cappedConv S j (fun a => if a < j then g else f (e.symm (i₂, r) a)) x := by
        intro i₁ i₂ r
        unfold cappedConv conv avg
        congr 2; refine Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun a ha => ?_
        have hne : a ≠ j := (Finset.mem_erase.mp ha).1
        simp [e, hne]
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hlhs : ∑ i : Fin m, ∑ r : { a : Fin k // a ≠ j } → Fin m,
          (f (e.symm (i, r) j) x - g x) *
            cappedConv S j (fun a => if a < j then g else f (e.symm (i, r) a)) x =
          (∑ i : Fin m, (f i x - g x)) *
            ∑ r : { a : Fin k // a ≠ j } → Fin m,
              cappedConv S j (fun a => if a < j then g else f (e.symm (⟨0, hm_pos⟩, r) a)) x := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hjval : e.symm (i, r) j = i := by simp [e]
        rw [hjval, hcc_indep i ⟨0, hm_pos⟩ r]
      have hrhs : ∑ idx : Fin k → Fin m,
            cappedConv S j (fun a => if a < j then g else f (idx a)) x =
          (m : ℝ) * ∑ r : { a : Fin k // a ≠ j } → Fin m,
            cappedConv S j (fun a => if a < j then g else f (e.symm (⟨0, hm_pos⟩, r) a)) x := by
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        calc ∑ i : Fin m, ∑ r : { a : Fin k // a ≠ j } → Fin m,
              cappedConv S j (fun a => if a < j then g else f (e.symm (i, r) a)) x
            = ∑ _i : Fin m, ∑ r : { a : Fin k // a ≠ j } → Fin m,
              cappedConv S j (fun a => if a < j then g else f (e.symm (⟨0, hm_pos⟩, r) a)) x :=
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
                  hcc_indep i ⟨0, hm_pos⟩ r
          _ = (m : ℝ) * _ := by simp [Finset.sum_const]
      rw [hlhs, hrhs]
      have hsum_sub : ∑ i : Fin m, (f i x - g x) = (∑ i : Fin m, f i x) - (m : ℝ) * g x := by
        simp [Finset.sum_sub_distrib]
      rw [hsum_sub]
      have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      field_simp [hmne]
    rw [hfact x]
    ring
  have hdiff_eq :
      (avg (Finset.univ : Finset (Fin k → Fin m))
          (fun idx => innerProd (f (idx j0)) (cappedConv S j0 (fun a => f (idx a)))) -
        innerProd g (conv S j0 (fun _ => g))) -
       ∑ j : Fin k, innerProd (fbar - g)
          (fun x => avg (Finset.univ : Finset (Fin k → Fin m))
            (fun idx => cappedConv S j (fun a => if a < j then g else f (idx a)) x)) =
      avg (Finset.univ : Finset (Fin k → Fin m)) (fun idx =>
        (innerProd g (cappedConv S j0 (fun a => f (idx a))) -
         innerProd g (conv S j0 (fun _ => g))) -
        ∑ j ∈ Finset.univ.erase j0,
          innerProd (f (idx j) - g)
            (cappedConv S j (fun a => if a < j then g else f (idx a)))) := by
    simp_rw [← havg_indep]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
    have h0_eq : ∀ idx : Fin k → Fin m,
        cappedConv S j0 (fun a => if a < j0 then g else f (idx a)) =
        cappedConv S j0 (fun a => f (idx a)) := fun idx => by
      have hfun : (fun a : Fin k => if a < j0 then g else f (idx a)) = fun a => f (idx a) := by
        funext a
        have hnot : ¬ a < j0 := not_lt.mpr (Nat.zero_le a.1)
        rw [if_neg hnot]
      rw [hfun]
    simp_rw [h0_eq]
    unfold avg
    have hcard_pos : (0 : ℝ) < ((Finset.univ : Finset (Fin k → Fin m)).card : ℝ) := by
      simp [hm_pos]
    have h1 : ((Finset.univ : Finset (Fin k → Fin m)).card : ℝ)⁻¹ *
        ∑ _idx : Fin k → Fin m, innerProd g (conv S j0 (fun _ => g)) =
        innerProd g (conv S j0 (fun _ => g)) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
    conv_lhs => rw [← h1]
    simp only [Finset.sum_sub_distrib, mul_sub]
    have hpeel : ∀ idx : Fin k → Fin m,
        innerProd (f (idx j0)) (cappedConv S j0 (fun a => f (idx a))) -
        innerProd (f (idx j0) - g) (cappedConv S j0 (fun a => f (idx a))) =
        innerProd g (cappedConv S j0 (fun a => f (idx a))) := by
      intro idx; rw [innerProd_sub_left]; ring
    have hpeel_sum :
        ((Finset.univ : Finset (Fin k → Fin m)).card : ℝ)⁻¹ *
          ∑ idx : Fin k → Fin m, innerProd (f (idx j0)) (cappedConv S j0 (fun a => f (idx a))) -
        ((Finset.univ : Finset (Fin k → Fin m)).card : ℝ)⁻¹ *
          ∑ idx : Fin k → Fin m, innerProd (f (idx j0) - g) (cappedConv S j0 (fun a => f (idx a))) =
        ((Finset.univ : Finset (Fin k → Fin m)).card : ℝ)⁻¹ *
          ∑ idx : Fin k → Fin m, innerProd g (cappedConv S j0 (fun a => f (idx a))) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun idx _ => hpeel idx
    have hmul_sum :
        ((Finset.univ : Finset (Fin k → Fin m)).card : ℝ)⁻¹ *
          ∑ x : Fin k → Fin m, ∑ j ∈ Finset.univ.erase j0,
            innerProd (f (x j) - g) (cappedConv S j (fun a => if a < j then g else f (x a))) =
        ∑ j ∈ Finset.univ.erase j0, ((Finset.univ : Finset (Fin k → Fin m)).card : ℝ)⁻¹ *
          ∑ x : Fin k → Fin m,
            innerProd (f (x j) - g) (cappedConv S j (fun a => if a < j then g else f (x a))) := by
      rw [Finset.sum_comm, Finset.mul_sum]
    linarith [hpeel_sum, hmul_sum]
  rw [hdiff_eq]
  let D : (Fin k → Fin m) → ℝ := fun idx =>
    (innerProd g (cappedConv S j0 (fun a => f (idx a))) -
     innerProd g (conv S j0 (fun _ => g))) -
    ∑ j ∈ Finset.univ.erase j0,
      innerProd (f (idx j) - g)
        (cappedConv S j (fun a => if a < j then g else f (idx a)))
  have hD_inj : ∀ idx : Fin k → Fin m, Function.Injective idx → |D idx| ≤ η := by
    intro idx hinj
    have hconv_eq : ∀ j : Fin k, j0 < j →
        cappedConv S j (fun a => if a < j then g else f (idx a)) =
        conv S j (fun a => if a < j then g else f (idx a)) := by
      intro j hj
      ext x; unfold cappedConv
      apply min_eq_left
      have hle := conv_mono S j
        (h₁ := fun a => if a < j then g else f (idx a))
        (h₂ := fun a => if a < j then (fun _ => 1) else μ (idx a))
        (fun a y => by split_ifs; exact (hg y).1; exact (hf (idx a) y).1)
        (fun a _ y => by split_ifs; exact (hg y).2; exact (hf (idx a) y).2) x
      exact hle.trans (hP2 j hj idx (fun a b _ _ hab => hinj.ne hab) x)
    have htel : innerProd g (conv S j0 (fun a => f (idx a))) -
        innerProd g (conv S j0 (fun _ => g)) =
        ∑ j ∈ Finset.univ.erase j0,
          innerProd (f (idx j) - g)
            (conv S j (fun a => if a < j then g else f (idx a))) := by
      let h1 : Fin k → X → ℝ := fun a => if a = j0 then g else f (idx a)
      have hlhs1 : innerProd g (conv S j0 (fun a => f (idx a))) =
          avg S (fun s => ∏ a : Fin k, h1 a (s a)) := by
        rw [avg_prod_eq_innerProd_conv S hSne hS j0 h1]
        have h1j0 : h1 j0 = g := by simp [h1]
        have hc1 : conv S j0 h1 = conv S j0 (fun a => f (idx a)) := by
          ext x; unfold conv avg; congr 1
          refine Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun a ha => ?_
          simp [h1, (Finset.mem_erase.mp ha).1]
        rw [h1j0, hc1]
      have hlhs2 : innerProd g (conv S j0 (fun _ => g)) =
          avg S (fun s => ∏ a : Fin k, g (s a)) :=
        (avg_prod_eq_innerProd_conv S hSne hS j0 (fun _ => g)).symm
      rw [hlhs1, hlhs2]
      have hsub : avg S (fun s => ∏ a : Fin k, h1 a (s a)) -
          avg S (fun s => ∏ a : Fin k, g (s a)) =
          avg S (fun s => (∏ a : Fin k, h1 a (s a)) - (∏ a : Fin k, g (s a))) := by
        simp [avg, Finset.sum_sub_distrib, mul_sub]
      rw [hsub]
      have hpt : ∀ s : Fin k → X, (∏ a : Fin k, h1 a (s a)) - (∏ a : Fin k, g (s a)) =
          ∑ j : Fin k, (h1 j (s j) - g (s j)) *
            ∏ a ∈ Finset.univ.erase j, (if a < j then g (s a) else h1 a (s a)) :=
        fun s => prod_sub_prod_telescope (fun a => h1 a (s a)) (fun a => g (s a))
      simp_rw [hpt]
      have hsw : avg S (fun s => ∑ j : Fin k, (h1 j (s j) - g (s j)) *
          ∏ a ∈ Finset.univ.erase j, (if a < j then g (s a) else h1 a (s a))) =
          ∑ j : Fin k, avg S (fun s => (h1 j (s j) - g (s j)) *
            ∏ a ∈ Finset.univ.erase j, (if a < j then g (s a) else h1 a (s a))) := by
        unfold avg; rw [Finset.sum_comm, Finset.mul_sum]
      rw [hsw, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      have h0zero : avg S (fun s => (h1 j0 (s j0) - g (s j0)) *
          ∏ a ∈ Finset.univ.erase j0, (if a < j0 then g (s a) else h1 a (s a))) = 0 := by
        simp [avg, h1]
      rw [h0zero, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjne : j ≠ j0 := (Finset.mem_erase.mp hj).1
      let hjf : Fin k → X → ℝ :=
        fun a => if a = j then f (idx j) - g else if a < j then g else f (idx a)
      have hpeq : ∀ s : Fin k → X,
          (h1 j (s j) - g (s j)) *
            ∏ a ∈ Finset.univ.erase j, (if a < j then g (s a) else h1 a (s a)) =
          ∏ a : Fin k, hjf a (s a) := by
        intro s
        rw [← Finset.mul_prod_erase Finset.univ (fun a => hjf a (s a)) (Finset.mem_univ j)]
        congr 1
        · simp [h1, hjf, hjne]
        · refine Finset.prod_congr rfl fun a ha => ?_
          have hane : a ≠ j := (Finset.mem_erase.mp ha).1
          simp only [hjf, if_neg hane]
          by_cases hlt : a < j
          · simp [hlt]
          · have ha_ne0 : a ≠ j0 := by
              intro ha0; apply hlt; rw [ha0]
              change 0 < j.1
              exact Nat.pos_of_ne_zero fun h0 => hjne (Fin.ext h0)
            simp [hlt, h1, ha_ne0]
      simp_rw [hpeq]
      rw [avg_prod_eq_innerProd_conv S hSne hS j hjf]
      have hjj : hjf j = f (idx j) - g := by simp [hjf]
      have hcj : conv S j hjf = conv S j (fun a => if a < j then g else f (idx a)) := by
        ext x; unfold conv avg; congr 1
        refine Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun a ha => ?_
        simp [hjf, (Finset.mem_erase.mp ha).1]
      rw [hjj, hcj]
    have hD_simp : D idx =
        -(innerProd g (conv S j0 (fun a => f (idx a)) -
          cappedConv S j0 (fun a => f (idx a)))) := by
      dsimp [D]
      have hsum_eq : ∑ j ∈ Finset.univ.erase j0,
          innerProd (f (idx j) - g) (cappedConv S j (fun a => if a < j then g else f (idx a))) =
          ∑ j ∈ Finset.univ.erase j0,
          innerProd (f (idx j) - g) (conv S j (fun a => if a < j then g else f (idx a))) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjpos : j0 < j := by
          change 0 < j.1
          exact Nat.pos_of_ne_zero fun h0 => (Finset.mem_erase.mp hj).1 (Fin.ext h0)
        rw [hconv_eq j hjpos]
      rw [hsum_eq, ← htel, innerProd_sub_right]
      ring
    rw [hD_simp, abs_neg]
    have hnn : ∀ x, 0 ≤ conv S j0 (fun a => f (idx a)) x -
        cappedConv S j0 (fun a => f (idx a)) x := fun x => sub_nonneg.mpr (min_le_left _ _)
    have hle_mu : ∀ x, conv S j0 (fun a => f (idx a)) x -
        cappedConv S j0 (fun a => f (idx a)) x ≤
        conv S j0 (fun a => μ (idx a)) x - cappedConv S j0 (fun a => μ (idx a)) x := by
      intro x
      exact sub_min_mono (conv_mono S j0 (fun a y => (hf (idx a) y).1)
        (fun a _ y => (hf (idx a) y).2) x)
    have hnonneg : 0 ≤ innerProd g (conv S j0 (fun a => f (idx a)) -
        cappedConv S j0 (fun a => f (idx a))) := by
      unfold innerProd
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
        mul_nonneg (hg x).1 (hnn x))
    rw [abs_of_nonneg hnonneg]
    calc innerProd g (conv S j0 (fun a => f (idx a)) - cappedConv S j0 (fun a => f (idx a)))
        ≤ innerProd (fun _ => 1) (conv S j0 (fun a => μ (idx a)) -
            cappedConv S j0 (fun a => μ (idx a))) := by
          unfold innerProd
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun x _ => ?_
          have h1 : g x * (conv S j0 (fun a => f (idx a)) x -
              cappedConv S j0 (fun a => f (idx a)) x) ≤
              1 * (conv S j0 (fun a => f (idx a)) x -
              cappedConv S j0 (fun a => f (idx a)) x) :=
            mul_le_mul_of_nonneg_right (hg x).2 (hnn x)
          exact h1.trans (by simpa using hle_mu x)
      _ = L1Norm (conv S j0 (fun a => μ (idx a)) - cappedConv S j0 (fun a => μ (idx a))) := by
          unfold innerProd L1Norm
          congr 1; refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Pi.sub_apply, one_mul]
          rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
      _ ≤ η := hP1 idx (fun a b _ _ hab => hinj.ne hab)
  have hD_all : ∀ idx : Fin k → Fin m, |D idx| ≤ 4 * (k : ℝ) := by
    intro idx
    have hcc_bd : ∀ (j : Fin k) (h : Fin k → X → ℝ),
        (∀ a x, 0 ≤ h a x) → ∀ x, 0 ≤ cappedConv S j h x ∧ cappedConv S j h x ≤ 2 := by
      intro j h hh x
      exact ⟨le_min (conv_nonneg S j h hh x) (by norm_num), min_le_right _ _⟩
    have h1 : |innerProd g (cappedConv S j0 (fun a => f (idx a))) -
        innerProd g (conv S j0 (fun _ => g))| ≤ 2 := by
      have ha1 : 0 ≤ innerProd g (cappedConv S j0 (fun a => f (idx a))) := by
        unfold innerProd
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
          mul_nonneg (hg x).1 (hcc_bd j0 _ (fun a y => (hf (idx a) y).1) x).1)
      have ha2 : innerProd g (cappedConv S j0 (fun a => f (idx a))) ≤ 2 := by
        unfold innerProd
        have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        calc (Fintype.card X : ℝ)⁻¹ * ∑ x : X, g x * cappedConv S j0 (fun a => f (idx a)) x
            ≤ (Fintype.card X : ℝ)⁻¹ * ∑ _x : X, (2 : ℝ) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              refine Finset.sum_le_sum fun x _ => ?_
              have hb := hcc_bd j0 _ (fun a y => (hf (idx a) y).1) x
              nlinarith [(hg x).1, (hg x).2]
          _ = 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hXpos.ne', one_mul]
      have hb1 : 0 ≤ innerProd g (conv S j0 (fun _ => g)) := by
        unfold innerProd
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
          mul_nonneg (hg x).1 (conv_nonneg S j0 _ (fun _ y => (hg y).1) x))
      have hb2 : innerProd g (conv S j0 (fun _ => g)) ≤ 1 := by
        unfold innerProd
        have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        calc (Fintype.card X : ℝ)⁻¹ * ∑ x : X, g x * conv S j0 (fun _ => g) x
            ≤ (Fintype.card X : ℝ)⁻¹ * ∑ _x : X, (1 : ℝ) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              refine Finset.sum_le_sum fun x _ => ?_
              have hc1 := conv_nonneg S j0 (fun _ => g) (fun _ y => (hg y).1) x
              have hc2 := conv_le_one S j0 (fun _ => g) (fun _ y => (hg y).1) (fun _ y => (hg y).2) x
              nlinarith [(hg x).1, (hg x).2]
          _ = 1 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                inv_mul_cancel₀ hXpos.ne']
      rw [abs_le]; constructor <;> linarith
    have h2 : ∀ j : Fin k,
        |innerProd (f (idx j) - g) (cappedConv S j (fun a => if a < j then g else f (idx a)))| ≤ 4 := by
      intro j
      have hcc := hcc_bd j (fun a => if a < j then g else f (idx a))
        (fun a y => by split_ifs; exact (hg y).1; exact (hf (idx a) y).1)
      have hsub : innerProd (f (idx j) - g)
          (cappedConv S j (fun a => if a < j then g else f (idx a))) =
          innerProd (f (idx j)) (cappedConv S j (fun a => if a < j then g else f (idx a))) -
          innerProd g (cappedConv S j (fun a => if a < j then g else f (idx a))) :=
        innerProd_sub_left _ _ _
      rw [hsub]
      have hf1 : 0 ≤ innerProd (f (idx j))
          (cappedConv S j (fun a => if a < j then g else f (idx a))) := by
        unfold innerProd
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
          mul_nonneg (hf (idx j) x).1 (hcc x).1)
      have hf2 : innerProd (f (idx j))
          (cappedConv S j (fun a => if a < j then g else f (idx a))) ≤ 4 := by
        have hle := abs_innerProd_le_L1_mul_bound (f (idx j))
          (cappedConv S j (fun a => if a < j then g else f (idx a))) 2
          (fun x => by rw [abs_of_nonneg (hcc x).1]; exact (hcc x).2)
        have hL1 : L1Norm (f (idx j)) ≤ 2 := by
          calc L1Norm (f (idx j)) ≤ L1Norm (μ (idx j)) := by
                unfold L1Norm
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                refine Finset.sum_le_sum fun x _ => ?_
                rw [abs_of_nonneg (hf (idx j) x).1, abs_of_nonneg (hμ0 (idx j) x)]
                exact (hf (idx j) x).2
            _ ≤ 2 := hμ1 (idx j)
        linarith [le_abs_self (innerProd (f (idx j))
          (cappedConv S j (fun a => if a < j then g else f (idx a))))]
      have hg1 : 0 ≤ innerProd g
          (cappedConv S j (fun a => if a < j then g else f (idx a))) := by
        unfold innerProd
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
          mul_nonneg (hg x).1 (hcc x).1)
      have hg2 : innerProd g
          (cappedConv S j (fun a => if a < j then g else f (idx a))) ≤ 2 := by
        have hle := abs_innerProd_le_L1_mul_bound g
          (cappedConv S j (fun a => if a < j then g else f (idx a))) 2
          (fun x => by rw [abs_of_nonneg (hcc x).1]; exact (hcc x).2)
        have hL1 : L1Norm g ≤ 1 := by
          unfold L1Norm
          have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
          calc (Fintype.card X : ℝ)⁻¹ * ∑ x : X, |g x|
              ≤ (Fintype.card X : ℝ)⁻¹ * ∑ _x : X, (1 : ℝ) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => by
                  rw [abs_of_nonneg (hg x).1]; exact (hg x).2) (by positivity)
            _ = 1 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                inv_mul_cancel₀ hXpos.ne']
        linarith [le_abs_self (innerProd g
          (cappedConv S j (fun a => if a < j then g else f (idx a))))]
      rw [abs_le]; constructor <;> linarith
    have hcard_er : ((Finset.univ.erase j0).card : ℝ) = (k : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hk, Nat.cast_one]
    calc |D idx| ≤ |innerProd g (cappedConv S j0 (fun a => f (idx a))) -
            innerProd g (conv S j0 (fun _ => g))| +
          |∑ j ∈ Finset.univ.erase j0,
            innerProd (f (idx j) - g)
              (cappedConv S j (fun a => if a < j then g else f (idx a)))| := abs_sub _ _
      _ ≤ 2 + ∑ j ∈ Finset.univ.erase j0,
            |innerProd (f (idx j) - g)
              (cappedConv S j (fun a => if a < j then g else f (idx a)))| :=
          add_le_add h1 (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ 2 + ∑ _j ∈ Finset.univ.erase j0, (4 : ℝ) :=
          add_le_add (le_refl 2) (Finset.sum_le_sum fun j _ => h2 j)
      _ = 2 + ((Finset.univ.erase j0).card : ℝ) * 4 := by simp [Finset.sum_const]
      _ = 2 + ((k : ℝ) - 1) * 4 := by rw [hcard_er]
      _ ≤ 4 * (k : ℝ) := by linarith
  show |avg Finset.univ D| ≤ 2 * η
  unfold avg
  rw [abs_mul, abs_inv, Nat.abs_cast]
  have hmk : ((Finset.univ : Finset (Fin k → Fin m)).card : ℝ) = (m : ℝ) ^ k := by simp
  rw [hmk]
  let Good := Finset.univ.filter (fun idx : Fin k → Fin m => Function.Injective idx)
  let Bad := Finset.univ.filter (fun idx : Fin k → Fin m => ¬ Function.Injective idx)
  have hsplit : ∑ idx : Fin k → Fin m, |D idx| =
      (∑ idx ∈ Good, |D idx|) + (∑ idx ∈ Bad, |D idx|) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have hGood : ∑ idx ∈ Good, |D idx| ≤ (m : ℝ) ^ k * η := by
    calc ∑ idx ∈ Good, |D idx| ≤ ∑ _idx ∈ Good, η :=
          Finset.sum_le_sum fun idx hidx => hD_inj idx (Finset.mem_filter.mp hidx).2
      _ = (Good.card : ℝ) * η := by simp [Finset.sum_const]
      _ ≤ ((Finset.univ : Finset (Fin k → Fin m)).card : ℝ) * η :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) hη.le
      _ = (m : ℝ) ^ k * η := by rw [hmk]
  have hBad : ∑ idx ∈ Bad, |D idx| ≤ (m : ℝ) ^ k * η := by
    have hcard_bad := card_not_injective_fin_le (k := k) hm_pos
    have hpow : (m : ℝ) ^ k = (m : ℝ) * (m : ℝ) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ', mul_comm]
      rw [mul_comm]
    have h4k : (k : ℝ) ^ 2 / 2 * (4 * (k : ℝ)) ≤ (m : ℝ) * η := by
      have h1 : 2 * (k : ℝ) ^ 3 ≤ (m : ℝ) * η := (div_le_iff₀ hη).mp hm
      linarith
    calc ∑ idx ∈ Bad, |D idx| ≤ ∑ _idx ∈ Bad, (4 * (k : ℝ)) :=
          Finset.sum_le_sum fun idx _ => hD_all idx
      _ = (Bad.card : ℝ) * (4 * (k : ℝ)) := by simp [Finset.sum_const]
      _ ≤ ((k : ℝ) ^ 2 / 2 * (m : ℝ) ^ (k - 1)) * (4 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_bad (by positivity)
      _ = ((k : ℝ) ^ 2 / 2 * (4 * (k : ℝ))) * (m : ℝ) ^ (k - 1) := by ring
      _ ≤ ((m : ℝ) * η) * (m : ℝ) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right h4k (by positivity)
      _ = (m : ℝ) ^ k * η := by rw [hpow]; ring
  have hmk_pos : (0 : ℝ) < (m : ℝ) ^ k := by positivity
  calc ((m : ℝ) ^ k)⁻¹ * |∑ idx : Fin k → Fin m, D idx|
      ≤ ((m : ℝ) ^ k)⁻¹ * ∑ idx : Fin k → Fin m, |D idx| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = ((m : ℝ) ^ k)⁻¹ * ((∑ idx ∈ Good, |D idx|) + (∑ idx ∈ Bad, |D idx|)) := by rw [hsplit]
    _ ≤ ((m : ℝ) ^ k)⁻¹ * ((m : ℝ) ^ k * η + (m : ℝ) ^ k * η) :=
        mul_le_mul_of_nonneg_left (add_le_add hGood hBad) (by positivity)
    _ = 2 * η := by field_simp [hmk_pos.ne']; ring

theorem prove_claim_6 : claim_6 := by
  intro X _ _ k hk S hS η m hη hm μ hμ0 hμ1 hP1 hP2 f hf g hg
  by_cases hSne : S.Nonempty
  · by_cases hXne : Nonempty X
    · haveI : Nonempty X := hXne
      exact prove_claim_6_aux X k hk S hSne hS η m hη hm μ hμ0 hμ1 hP1 hP2 f hf g hg
    · haveI : IsEmpty X := not_nonempty_iff.mp hXne
      obtain ⟨s, _⟩ := hSne
      exact isEmptyElim (s ⟨0, hk⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    subst hSne
    have hconv0 : ∀ (j : Fin k) (h : Fin k → X → ℝ), conv ∅ j h = 0 := fun j h => by
      ext x; simp [conv, S_j, avg]
    have hcap0 : ∀ (j : Fin k) (h : Fin k → X → ℝ), cappedConv ∅ j h = 0 := fun j h => by
      ext x; simp [cappedConv, hconv0]
    have h0fn : (fun _ : X => (0 : ℝ)) = 0 := rfl
    simp only [hconv0, hcap0, Pi.zero_apply, avg, Finset.sum_const_zero, mul_zero,
      h0fn, innerProd_zero_right, sub_self, abs_zero]
    linarith

/-! ### Claim 7: Corollary 3.7 (counting) -/

def claim_7 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (k : ℕ) (hk : 0 < k)
    (S : Finset (Fin k → X)), S.Nonempty → IsHomogeneous S →
    ∀ (η : ℝ) (m : ℕ), 0 < η → (2 * (k : ℝ) ^ 3 / η ≤ (m : ℝ)) →
    ∀ (μ : Fin m → X → ℝ),
      (∀ i x, 0 ≤ μ i x) →
      (∀ i, L1Norm (μ i) ≤ 2) →
      (∀ idx : Fin k → Fin m,
        (∀ a b : Fin k, ⟨0, hk⟩ < a → ⟨0, hk⟩ < b → a ≠ b → idx a ≠ idx b) →
        L1Norm (conv S ⟨0, hk⟩ (fun a => μ (idx a)) - cappedConv S ⟨0, hk⟩ (fun a => μ (idx a))) ≤ η) →
      (∀ (j : Fin k), ⟨0, hk⟩ < j → ∀ idx : Fin k → Fin m,
        (∀ a b : Fin k, j < a → j < b → a ≠ b → idx a ≠ idx b) →
        ∀ x, conv S j (fun a => if a < j then (fun _ => 1) else μ (idx a)) x ≤ 2) →
      ∀ (f : Fin m → X → ℝ), (∀ i x, 0 ≤ f i x ∧ f i x ≤ μ i x) →
      ∀ (g : X → ℝ), (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
      (∀ φ ∈ basicAntiUniform S μ,
        |innerProd ((fun x => avg Finset.univ (fun i => f i x)) - g) φ| ≤ η / (k : ℝ)) →
      avg Finset.univ g ≥ avg Finset.univ (fun x => avg Finset.univ (fun i => f i x)) - η / (k : ℝ) ∧
      |avg (Finset.univ : Finset (Fin k → Fin m))
          (fun idx => innerProd (f (idx ⟨0, hk⟩)) (cappedConv S ⟨0, hk⟩ (fun a => f (idx a)))) -
        innerProd g (conv S ⟨0, hk⟩ (fun _ => g))| ≤ 4 * η

theorem prove_claim_7 : claim_7 := by
  intro X _ _ _ k hk S hSne hS η m hη hm μ hμ0 hμ1 hP1 hP2 f hf g hg hbau
  classical
  have hm_pos : 0 < m := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hpos : (0 : ℝ) < 2 * (k : ℝ) ^ 3 / η := by positivity
    exact Nat.cast_pos.mp (lt_of_lt_of_le hpos hm)
  haveI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
  let fbar : X → ℝ := fun x => avg Finset.univ (fun i : Fin m => f i x)
  constructor
  · let jlast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    have hone_mem : (fun _ : X => (1 : ℝ)) ∈ basicAntiUniform S μ := by
      refine ⟨jlast, fun _ => ⟨0, hm_pos⟩, fun _ => 1, fun _ _ => 0, ?_, ?_, ?_, ?_⟩
      · intro a b ha
        exfalso
        have : a.1 < k := a.2
        have : k - 1 < a.1 := ha
        omega
      · intro x; exact ⟨zero_le_one, le_refl 1⟩
      · intro a ha
        exfalso
        have : a.1 < k := a.2
        have : k - 1 < a.1 := ha
        omega
      · ext x
        have hconv1 : conv S jlast (fun a => if a < jlast then (fun _ => 1) else fun _ => 0) x = 1 := by
          have heq : conv S jlast (fun a => if a < jlast then (fun _ => 1) else fun _ => 0) x =
              conv S jlast (fun _ _ => 1) x := by
            unfold conv avg; congr 1
            refine Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun a ha => ?_
            have hne : a ≠ jlast := (Finset.mem_erase.mp ha).1
            have hlt : a < jlast := by
              have h1 : a.1 < k := a.2
              have h2 : a.1 ≠ k - 1 := fun h => hne (Fin.ext h)
              change a.1 < k - 1; omega
            simp [hlt]
          rw [heq, conv_ones_eq_one S hSne hS jlast x]
        unfold cappedConv
        rw [hconv1]; norm_num
    have h1 := hbau (fun _ => 1) hone_mem
    have hinner1 : innerProd (fbar - g) (fun _ => 1) = avg Finset.univ fbar - avg Finset.univ g := by
      simp [innerProd, avg, Finset.sum_sub_distrib, mul_sub]
    rw [hinner1, abs_le] at h1
    linarith
  · have hpre := prove_claim_6_aux X k hk S hSne hS η m hη hm μ hμ0 hμ1 hP1 hP2 f hf g hg
    have hsum_le : |∑ j : Fin k, innerProd (fbar - g)
        (fun x => avg (Finset.univ : Finset (Fin k → Fin m))
          (fun idx => cappedConv S j (fun a => if a < j then g else f (idx a)) x))| ≤ 2 * η := by
      have hterm : ∀ j : Fin k,
          |innerProd (fbar - g)
            (fun x => avg (Finset.univ : Finset (Fin k → Fin m))
              (fun idx => cappedConv S j (fun a => if a < j then g else f (idx a)) x))| ≤
          2 * η / (k : ℝ) := by
        intro j
        have hswap : innerProd (fbar - g)
            (fun x => avg (Finset.univ : Finset (Fin k → Fin m))
              (fun idx => cappedConv S j (fun a => if a < j then g else f (idx a)) x)) =
            avg (Finset.univ : Finset (Fin k → Fin m))
              (fun idx => innerProd (fbar - g)
                (cappedConv S j (fun a => if a < j then g else f (idx a)))) := by
          unfold innerProd avg
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun x _ => by ring
        rw [hswap]
        unfold avg
        rw [abs_mul, abs_inv, Nat.abs_cast]
        have hmk : ((Finset.univ : Finset (Fin k → Fin m)).card : ℝ) = (m : ℝ) ^ k := by simp
        rw [hmk]
        let Good := Finset.univ.filter fun idx : Fin k → Fin m =>
          ∀ a b : Fin k, j < a → j < b → a ≠ b → idx a ≠ idx b
        let Bad := Finset.univ.filter fun idx : Fin k → Fin m =>
          ¬ ∀ a b : Fin k, j < a → j < b → a ≠ b → idx a ≠ idx b
        have hsplit : ∑ idx : Fin k → Fin m,
            |innerProd (fbar - g) (cappedConv S j (fun a => if a < j then g else f (idx a)))| =
            (∑ idx ∈ Good, |innerProd (fbar - g) (cappedConv S j (fun a => if a < j then g else f (idx a)))|) +
            (∑ idx ∈ Bad, |innerProd (fbar - g) (cappedConv S j (fun a => if a < j then g else f (idx a)))|) :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
        have hGood : ∑ idx ∈ Good,
            |innerProd (fbar - g) (cappedConv S j (fun a => if a < j then g else f (idx a)))| ≤
            (m : ℝ) ^ k * (η / (k : ℝ)) := by
          calc ∑ idx ∈ Good, |innerProd (fbar - g)
                  (cappedConv S j (fun a => if a < j then g else f (idx a)))|
              ≤ ∑ _idx ∈ Good, (η / (k : ℝ)) := by
                refine Finset.sum_le_sum fun idx hidx => ?_
                apply hbau
                refine ⟨j, idx, g, fun a => f (idx a), (Finset.mem_filter.mp hidx).2, hg,
                  fun a _ x => hf (idx a) x, rfl⟩
            _ = (Good.card : ℝ) * (η / (k : ℝ)) := by simp [Finset.sum_const]
            _ ≤ ((Finset.univ : Finset (Fin k → Fin m)).card : ℝ) * (η / (k : ℝ)) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)
            _ = (m : ℝ) ^ k * (η / (k : ℝ)) := by rw [hmk]
        have hbd4 : ∀ idx : Fin k → Fin m,
            |innerProd (fbar - g) (cappedConv S j (fun a => if a < j then g else f (idx a)))| ≤ 4 := by
          intro idx
          have hcc : ∀ x, 0 ≤ cappedConv S j (fun a => if a < j then g else f (idx a)) x ∧
              cappedConv S j (fun a => if a < j then g else f (idx a)) x ≤ 2 := fun x =>
            ⟨le_min (conv_nonneg S j _ (fun a y => by split_ifs; exact (hg y).1; exact (hf (idx a) y).1) x)
              (by norm_num), min_le_right _ _⟩
          have hfbar0 : ∀ x, 0 ≤ fbar x := fun x => by
            unfold fbar avg
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hf i x).1)
          have hfbar1 : L1Norm fbar ≤ 2 := by
            unfold L1Norm fbar avg
            have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
            have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
            have hswapL1 : (Fintype.card X : ℝ)⁻¹ *
                ∑ x : X, |((Finset.univ : Finset (Fin m)).card : ℝ)⁻¹ * ∑ i : Fin m, f i x| =
                (m : ℝ)⁻¹ * ∑ i : Fin m, L1Norm (f i) := by
              simp only [Finset.card_univ, Fintype.card_fin, L1Norm]
              have habs : ∀ x : X, |(m : ℝ)⁻¹ * ∑ i : Fin m, f i x| =
                  (m : ℝ)⁻¹ * ∑ i : Fin m, |f i x| := fun x => by
                rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hf i x).1))]
                congr 1; refine Finset.sum_congr rfl fun i _ => (abs_of_nonneg (hf i x).1).symm
              simp_rw [habs]
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
            rw [hswapL1]
            calc (m : ℝ)⁻¹ * ∑ i : Fin m, L1Norm (f i)
                ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (2 : ℝ) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  refine Finset.sum_le_sum fun i _ => ?_
                  calc L1Norm (f i) ≤ L1Norm (μ i) := by
                        unfold L1Norm
                        apply mul_le_mul_of_nonneg_left _ (by positivity)
                        refine Finset.sum_le_sum fun x _ => by
                          rw [abs_of_nonneg (hf i x).1, abs_of_nonneg (hμ0 i x)]; exact (hf i x).2
                    _ ≤ 2 := hμ1 i
              _ = 2 := by simp [Finset.sum_const]; field_simp [hmne]
          have h1 := abs_innerProd_le_L1_mul_bound fbar
            (cappedConv S j (fun a => if a < j then g else f (idx a))) 2
            (fun x => by rw [abs_of_nonneg (hcc x).1]; exact (hcc x).2)
          have h2 := abs_innerProd_le_L1_mul_bound g
            (cappedConv S j (fun a => if a < j then g else f (idx a))) 2
            (fun x => by rw [abs_of_nonneg (hcc x).1]; exact (hcc x).2)
          have hfnn : 0 ≤ innerProd fbar
              (cappedConv S j (fun a => if a < j then g else f (idx a))) := by
            unfold innerProd
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
              mul_nonneg (hfbar0 x) (hcc x).1)
          have hgnn : 0 ≤ innerProd g
              (cappedConv S j (fun a => if a < j then g else f (idx a))) := by
            unfold innerProd
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
              mul_nonneg (hg x).1 (hcc x).1)
          have hgL1 : L1Norm g ≤ 1 := by
            unfold L1Norm
            have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
            calc (Fintype.card X : ℝ)⁻¹ * ∑ x : X, |g x|
                ≤ (Fintype.card X : ℝ)⁻¹ * ∑ _x : X, (1 : ℝ) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => by
                    rw [abs_of_nonneg (hg x).1]; exact (hg x).2) (by positivity)
              _ = 1 := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                  inv_mul_cancel₀ hXpos.ne']
          rw [innerProd_sub_left, abs_le]
          constructor
          · linarith [le_abs_self (innerProd g (cappedConv S j (fun a => if a < j then g else f (idx a))))]
          · linarith [le_abs_self (innerProd fbar (cappedConv S j (fun a => if a < j then g else f (idx a))))]
        have hBad : ∑ idx ∈ Bad,
            |innerProd (fbar - g) (cappedConv S j (fun a => if a < j then g else f (idx a)))| ≤
            (m : ℝ) ^ k * (η / (k : ℝ)) := by
          have hcard_bad := card_not_inj_on_gt_le (k := k) hm_pos j
          have hpow : (m : ℝ) ^ k = (m : ℝ) * (m : ℝ) ^ (k - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ', mul_comm]
            rw [mul_comm]
          have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
          have h4k : (k : ℝ) ^ 2 / 2 * 4 ≤ (m : ℝ) * (η / (k : ℝ)) := by
            have h1 : 2 * (k : ℝ) ^ 3 ≤ (m : ℝ) * η := (div_le_iff₀ hη).mp hm
            rw [mul_div_assoc', le_div_iff₀ hkpos]
            linarith
          calc ∑ idx ∈ Bad, |innerProd (fbar - g)
                  (cappedConv S j (fun a => if a < j then g else f (idx a)))|
              ≤ ∑ _idx ∈ Bad, (4 : ℝ) := Finset.sum_le_sum fun idx _ => hbd4 idx
            _ = (Bad.card : ℝ) * 4 := by simp [Finset.sum_const]
            _ ≤ ((k : ℝ) ^ 2 / 2 * (m : ℝ) ^ (k - 1)) * 4 :=
                mul_le_mul_of_nonneg_right hcard_bad (by norm_num)
            _ = ((k : ℝ) ^ 2 / 2 * 4) * (m : ℝ) ^ (k - 1) := by ring
            _ ≤ ((m : ℝ) * (η / (k : ℝ))) * (m : ℝ) ^ (k - 1) :=
                mul_le_mul_of_nonneg_right h4k (by positivity)
            _ = (m : ℝ) ^ k * (η / (k : ℝ)) := by rw [hpow]; ring
        have hmk_pos : (0 : ℝ) < (m : ℝ) ^ k := by positivity
        calc ((m : ℝ) ^ k)⁻¹ * |∑ idx : Fin k → Fin m,
                innerProd (fbar - g) (cappedConv S j (fun a => if a < j then g else f (idx a)))|
            ≤ ((m : ℝ) ^ k)⁻¹ * ∑ idx : Fin k → Fin m,
                |innerProd (fbar - g) (cappedConv S j (fun a => if a < j then g else f (idx a)))| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ = ((m : ℝ) ^ k)⁻¹ *
              ((∑ idx ∈ Good, |innerProd (fbar - g) (cappedConv S j (fun a => if a < j then g else f (idx a)))|) +
               (∑ idx ∈ Bad, |innerProd (fbar - g) (cappedConv S j (fun a => if a < j then g else f (idx a)))|)) := by
              rw [hsplit]
          _ ≤ ((m : ℝ) ^ k)⁻¹ * ((m : ℝ) ^ k * (η / (k : ℝ)) + (m : ℝ) ^ k * (η / (k : ℝ))) :=
              mul_le_mul_of_nonneg_left (add_le_add hGood hBad) (by positivity)
          _ = 2 * η / (k : ℝ) := by field_simp [hmk_pos.ne']; ring
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      calc |∑ j : Fin k, innerProd (fbar - g)
              (fun x => avg (Finset.univ : Finset (Fin k → Fin m))
                (fun idx => cappedConv S j (fun a => if a < j then g else f (idx a)) x))|
          ≤ ∑ j : Fin k, |innerProd (fbar - g)
              (fun x => avg (Finset.univ : Finset (Fin k → Fin m))
                (fun idx => cappedConv S j (fun a => if a < j then g else f (idx a)) x))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k, (2 * η / (k : ℝ)) := Finset.sum_le_sum fun j _ => hterm j
        _ = (k : ℝ) * (2 * η / (k : ℝ)) := by simp [Finset.sum_const]
        _ = 2 * η := mul_div_cancel₀ _ hkpos.ne'
    have htri := abs_sub_abs_le_abs_sub
      (avg (Finset.univ : Finset (Fin k → Fin m))
          (fun idx => innerProd (f (idx ⟨0, hk⟩)) (cappedConv S ⟨0, hk⟩ (fun a => f (idx a)))) -
        innerProd g (conv S ⟨0, hk⟩ (fun _ => g)))
      (∑ j : Fin k, innerProd (fbar - g)
          (fun x => avg (Finset.univ : Finset (Fin k → Fin m))
            (fun idx => cappedConv S j (fun a => if a < j then g else f (idx a)) x)))
    linarith

/-! ### Claim 8: Lemma 4.1 (duality) -/

def claim_8 : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (Φ : Set (X → ℝ)),
    Bornology.IsBounded Φ →
    Submodule.span ℝ Φ = ⊤ →
    ∀ ψ : X → ℝ, dualNormOfSet Φ ψ ≤ 1 ↔ ψ ∈ closure (convexHull ℝ (Φ ∪ (-Φ)))

theorem prove_claim_8 : claim_8 := by
  intro X _ _ Φ hΦbdd hΦspan ψ
  have hΦne : Φ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Submodule.span_empty] at hΦspan
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have h1 : (fun _ : X => (1 : ℝ)) ∈ (⊥ : Submodule ℝ (X → ℝ)) := by
      rw [hΦspan]; trivial
    rw [Submodule.mem_bot] at h1
    have := congr_fun h1 x₀
    norm_num at this
  obtain ⟨R, hR⟩ := hΦbdd.subset_closedBall (0 : X → ℝ)
  have hRnn : 0 ≤ R := by
    obtain ⟨φ₀, hφ₀⟩ := hΦne
    have h0 := hR hφ₀
    simp only [Metric.mem_closedBall, dist_zero_right] at h0
    exact (norm_nonneg φ₀).trans h0
  have hnorm_bdd : ∀ f : X → ℝ, BddAbove { r : ℝ | ∃ φ ∈ Φ, r = |innerProd f φ| } := by
    intro f
    refine ⟨L1Norm f * R, ?_⟩
    rintro r ⟨φ, hφ, rfl⟩
    have hφR : ‖φ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hφ
    exact abs_innerProd_le_L1_mul_bound f φ R fun x => (norm_le_pi_norm φ x).trans hφR
  have hnorm_le_iff : ∀ (f : X → ℝ) {b : ℝ}, 0 ≤ b →
      (normOfSet Φ f ≤ b ↔ ∀ φ ∈ Φ, |innerProd f φ| ≤ b) := by
    intro f b _
    obtain ⟨φ₀, hφ₀⟩ := hΦne
    have hne : { r : ℝ | ∃ φ ∈ Φ, r = |innerProd f φ| }.Nonempty := ⟨|innerProd f φ₀|, φ₀, hφ₀, rfl⟩
    unfold normOfSet
    rw [csSup_le_iff (hnorm_bdd f) hne]
    constructor
    · intro h φ hφ; exact h |innerProd f φ| ⟨φ, hφ, rfl⟩
    · rintro h r ⟨φ, hφ, rfl⟩; exact h φ hφ
  let N : Seminorm ℝ (X → ℝ) :=
    { toFun := normOfSet Φ
      map_zero' := by
        apply le_antisymm
        · rw [hnorm_le_iff 0 (le_refl 0)]; intro φ _; simp [innerProd_zero_left]
        · obtain ⟨φ₀, hφ₀⟩ := hΦne
          exact le_csSup (hnorm_bdd 0) ⟨φ₀, hφ₀, by simp [innerProd_zero_left]⟩
      add_le' := fun f g => by
        have hnn : 0 ≤ normOfSet Φ f + normOfSet Φ g := by
          obtain ⟨φ₀, hφ₀⟩ := hΦne
          have h1 : 0 ≤ normOfSet Φ f := le_trans (abs_nonneg _)
            (le_csSup (hnorm_bdd f) ⟨φ₀, hφ₀, rfl⟩)
          have h2 : 0 ≤ normOfSet Φ g := le_trans (abs_nonneg _)
            (le_csSup (hnorm_bdd g) ⟨φ₀, hφ₀, rfl⟩)
          linarith
        rw [hnorm_le_iff (f + g) hnn]
        intro φ hφ
        rw [innerProd_add_left]
        exact (abs_add_le _ _).trans (add_le_add
          (le_csSup (hnorm_bdd f) ⟨φ, hφ, rfl⟩)
          (le_csSup (hnorm_bdd g) ⟨φ, hφ, rfl⟩))
      neg' := fun f => by
        unfold normOfSet; congr 1; ext r
        simp [innerProd_neg_left, abs_neg]
      smul' := fun c f => by
        apply le_antisymm
        · have hnn : 0 ≤ ‖c‖ * normOfSet Φ f := by
            obtain ⟨φ₀, hφ₀⟩ := hΦne
            exact mul_nonneg (norm_nonneg c) (le_trans (abs_nonneg _)
              (le_csSup (hnorm_bdd f) ⟨φ₀, hφ₀, rfl⟩))
          rw [hnorm_le_iff (c • f) hnn]
          intro φ hφ
          rw [innerProd_smul_left, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (le_csSup (hnorm_bdd f) ⟨φ, hφ, rfl⟩) (abs_nonneg c)
        · by_cases hc : c = 0
          · subst hc; simp
            obtain ⟨φ₀, hφ₀⟩ := hΦne
            exact le_trans (abs_nonneg _) (le_csSup (hnorm_bdd 0) ⟨φ₀, hφ₀, rfl⟩)
          · have hcpos : 0 < |c| := abs_pos.mpr hc
            rw [Real.norm_eq_abs, ← le_div_iff₀' hcpos]
            have hnn : 0 ≤ normOfSet Φ (c • f) / |c| := by
              obtain ⟨φ₀, hφ₀⟩ := hΦne
              exact div_nonneg (le_trans (abs_nonneg _)
                (le_csSup (hnorm_bdd (c • f)) ⟨φ₀, hφ₀, rfl⟩)) hcpos.le
            rw [hnorm_le_iff f hnn]
            intro φ hφ
            rw [le_div_iff₀' hcpos, ← abs_mul, ← innerProd_smul_left]
            exact le_csSup (hnorm_bdd (c • f)) ⟨φ, hφ, rfl⟩ }
  have hN : ∀ f, N f = 0 → f = 0 := by
    intro f hf
    have h0 : ∀ φ ∈ Φ, innerProd f φ = 0 := by
      intro φ hφ
      have hle : |innerProd f φ| ≤ 0 := (hnorm_le_iff f (le_refl 0)).mp hf.le φ hφ
      exact abs_nonpos_iff.mp hle
    have hker : ∀ φ ∈ Submodule.span ℝ Φ, innerProd f φ = 0 := by
      intro φ hφ
      refine Submodule.span_induction (fun y hy => h0 y hy) (innerProd_zero_right f)
        (fun x y _ _ hx hy => by rw [innerProd_add_right, hx, hy, add_zero])
        (fun a x _ hx => by rw [innerProd_smul_right, hx, mul_zero]) hφ
    have hff : innerProd f f = 0 := hker f (by rw [hΦspan]; trivial)
    unfold innerProd at hff
    have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum0 : ∑ x : X, f x * f x = 0 := (mul_eq_zero.mp hff).resolve_left (inv_ne_zero hXpos.ne')
    ext x
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => mul_self_nonneg (f y)).mp hsum0 x
      (Finset.mem_univ x)
    exact mul_self_eq_zero.mp hsq
  have hdual_iff : dualNormOfSet Φ ψ ≤ 1 ↔ ∀ f : X → ℝ, normOfSet Φ f ≤ 1 → |innerProd f ψ| ≤ 1 :=
    dualNorm_le_iff N hN ψ zero_le_one
  let C : Set (X → ℝ) := closure (convexHull ℝ (Φ ∪ (-Φ)))
  rw [hdual_iff]
  constructor
  · intro hdual
    by_contra hnot
    have hCcl : IsClosed C := isClosed_closure
    have hCcv : Convex ℝ C := (convex_convexHull ℝ _).closure
    obtain ⟨L, t, hC, hψt⟩ := geometric_hahn_banach_closed_point hCcv hCcl hnot
    obtain ⟨f, hf⟩ := linearFunctional_repr_innerProd L.toLinearMap
    have hC' : ∀ w ∈ C, innerProd f w < t := fun w hw => by
      rw [innerProd_comm, ← hf]; exact hC w hw
    have hψ' : t < innerProd f ψ := by rw [innerProd_comm, ← hf]; exact hψt
    have h0C : (0 : X → ℝ) ∈ C := by
      obtain ⟨φ₀, hφ₀⟩ := hΦne
      apply subset_closure
      have h1 : φ₀ ∈ Φ ∪ (-Φ) := Or.inl hφ₀
      have h2 : -φ₀ ∈ Φ ∪ (-Φ) := Or.inr (by simp [hφ₀])
      have hmid : (1 / 2 : ℝ) • φ₀ + (1 / 2 : ℝ) • (-φ₀) ∈ convexHull ℝ (Φ ∪ (-Φ)) :=
        convex_convexHull ℝ _ (subset_convexHull ℝ _ h1) (subset_convexHull ℝ _ h2)
          (by norm_num) (by norm_num) (by norm_num)
      have : (1 / 2 : ℝ) • φ₀ + (1 / 2 : ℝ) • (-φ₀) = 0 := by ext x; simp
      rwa [this] at hmid
    have ht_pos : 0 < t := by simpa [innerProd_zero_right] using hC' 0 h0C
    have hnf : normOfSet Φ (t⁻¹ • f) ≤ 1 := by
      rw [hnorm_le_iff (t⁻¹ • f) zero_le_one]
      intro φ hφ
      have h1 : innerProd f φ < t := hC' φ (subset_closure (subset_convexHull ℝ _ (Or.inl hφ)))
      have h2 : innerProd f (-φ) < t :=
        hC' (-φ) (subset_closure (subset_convexHull ℝ _ (Or.inr (by simp [hφ]))))
      rw [innerProd_neg_right] at h2
      rw [innerProd_smul_left, abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
      have habs : |innerProd f φ| ≤ t := abs_le.mpr ⟨by linarith, h1.le⟩
      calc t⁻¹ * |innerProd f φ| ≤ t⁻¹ * t := mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr ht_pos.le)
        _ = 1 := inv_mul_cancel₀ ht_pos.ne'
    have hbd := hdual (t⁻¹ • f) hnf
    rw [innerProd_smul_left] at hbd
    have hgt : 1 < t⁻¹ * innerProd f ψ := by
      rw [← inv_mul_cancel₀ ht_pos.ne']
      exact mul_lt_mul_of_pos_left hψ' (inv_pos.mpr ht_pos)
    linarith [le_abs_self (t⁻¹ * innerProd f ψ)]
  · intro hψC f hf
    have hset_cl : IsClosed { χ : X → ℝ | |innerProd f χ| ≤ 1 } := by
      have hcont : Continuous fun χ : X → ℝ => innerProd f χ := by
        unfold innerProd; fun_prop
      exact isClosed_le hcont.abs continuous_const
    have hset_cv : Convex ℝ { χ : X → ℝ | |innerProd f χ| ≤ 1 } := by
      intro x hx y hy a b ha hb hab
      show |innerProd f (a • x + b • y)| ≤ 1
      rw [innerProd_add_right, innerProd_smul_right, innerProd_smul_right]
      calc |a * innerProd f x + b * innerProd f y|
          ≤ |a * innerProd f x| + |b * innerProd f y| := abs_add_le _ _
        _ = a * |innerProd f x| + b * |innerProd f y| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
              (mul_le_mul_of_nonneg_left hy hb)
        _ = 1 := by linarith
    have hsub : Φ ∪ (-Φ) ⊆ { χ : X → ℝ | |innerProd f χ| ≤ 1 } := by
      rintro χ (hχ | hχ)
      · exact (hnorm_le_iff f zero_le_one).mp hf χ hχ
      · have hneg : -χ ∈ Φ := by simpa using hχ
        have h1 := (hnorm_le_iff f zero_le_one).mp hf (-χ) hneg
        rwa [innerProd_neg_right, abs_neg] at h1
    exact (closure_minimal (convexHull_min hsub hset_cv) hset_cl) hψC

/-! ### Helper lemmas for Lemma 4.2 & 4.3 (polynomials & products) -/

lemma pow_mem_convexHull_products {X : Type*} {Ψ : Set (X → ℝ)} {ψ : X → ℝ}
    (hψ : ψ ∈ convexHull ℝ Ψ) (j : ℕ) :
    (fun x => (ψ x) ^ j) ∈ convexHull ℝ
      { g : X → ℝ | ∃ φ : Fin j → X → ℝ, (∀ i, φ i ∈ Ψ) ∧ g = fun x => ∏ i : Fin j, φ i x } := by
  classical
  rw [convexHull_eq] at hψ
  obtain ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩ := hψ
  let S : Finset (Fin j → ι) := Fintype.piFinset (fun _ : Fin j => t)
  let W : (Fin j → ι) → ℝ := fun f => ∏ i : Fin j, w (f i)
  let Z : (Fin j → ι) → (X → ℝ) := fun f x => ∏ i : Fin j, z (f i) x
  have hW0 : ∀ f ∈ S, 0 ≤ W f := fun f hf =>
    Finset.prod_nonneg fun i _ => hw0 _ (Fintype.mem_piFinset.mp hf i)
  have hW1 : ∑ f ∈ S, W f = 1 := by
    have h1 : ∑ f ∈ S, W f = ∏ _i : Fin j, ∑ a ∈ t, w a :=
      (Finset.prod_univ_sum (t := fun _ : Fin j => t) (f := fun _ a => w a)).symm
    rw [h1, Finset.prod_eq_one (fun _ _ => hw1)]
  have hZ : ∀ f ∈ S, Z f ∈ { g : X → ℝ | ∃ φ : Fin j → X → ℝ,
      (∀ i, φ i ∈ Ψ) ∧ g = fun x => ∏ i : Fin j, φ i x } := fun f hf =>
    ⟨fun i => z (f i), fun i => hz _ (Fintype.mem_piFinset.mp hf i), rfl⟩
  have heq : (fun x => (t.centerMass w z x) ^ j) = S.centerMass W Z := by
    ext x
    rw [t.centerMass_eq_of_sum_1 z hw1, S.centerMass_eq_of_sum_1 Z hW1]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, W, Z]
    have hpow : (∑ a ∈ t, w a * z a x) ^ j =
        ∏ _i : Fin j, ∑ a ∈ t, w a * z a x := by simp
    rw [hpow, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.prod_mul_distrib]
  rw [heq]
  exact Finset.centerMass_mem_convexHull S hW0 (by rw [hW1]; exact zero_lt_one) hZ

lemma mem_smul_convexHull_signedProducts_of_poly {X : Type*} {Ψ : Set (X → ℝ)} {ψ : X → ℝ}
    (hψ : ψ ∈ convexHull ℝ Ψ) (P : ℝ[X]) :
    (fun x => P.eval (ψ x)) ∈
      (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|) •
        convexHull ℝ (signedProducts Ψ P.natDegree) := by
  classical
  let M : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|
  have hMnn : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hM0 : M = 0
  · have hP0 : ∀ j ∈ Finset.range (P.natDegree + 1), P.coeff j = 0 := by
      intro j hj
      exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hM0 j hj)
    have heval0 : (fun x => P.eval (ψ x)) = 0 := by
      ext x
      rw [Polynomial.eval_eq_sum_range]
      exact Finset.sum_eq_zero fun j hj => by simp [hP0 j hj]
    change (fun x => P.eval (ψ x)) ∈ M • convexHull ℝ (signedProducts Ψ P.natDegree)
    rw [heval0, hM0]
    refine ⟨(fun _ => 1), ?_, by simp⟩
    apply subset_convexHull ℝ
    exact ⟨true, 0, Nat.zero_le _, Fin.elim0, fun i => i.elim0, by ext x; simp⟩
  · have hMpos : 0 < M := lt_of_le_of_ne hMnn (Ne.symm hM0)
    change (fun x => P.eval (ψ x)) ∈ M • convexHull ℝ (signedProducts Ψ P.natDegree)
    refine ⟨M⁻¹ • (fun x => P.eval (ψ x)), ?_, by
      show M • (M⁻¹ • fun x => P.eval (ψ x)) = _
      rw [smul_smul, mul_inv_cancel₀ hMpos.ne', one_smul]⟩
    have hdecomp : M⁻¹ • (fun x => P.eval (ψ x)) =
        (Finset.range (P.natDegree + 1)).centerMass
          (fun j => |P.coeff j| / M)
          (fun j => (if 0 ≤ P.coeff j then (1 : ℝ) else -1) • (fun x => (ψ x) ^ j)) := by
      have hw1 : ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| / M = 1 := by
        rw [← Finset.sum_div, div_self hMpos.ne']
      rw [Finset.centerMass, hw1, inv_one, one_smul]
      ext x
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Polynomial.eval_eq_sum_range]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hcj
      · rw [abs_of_nonneg hcj]; field_simp [hMpos.ne']
      · push_neg at hcj; rw [abs_of_neg hcj]; field_simp [hMpos.ne']
    rw [hdecomp]
    refine (convex_convexHull ℝ (signedProducts Ψ P.natDegree)).centerMass_mem
      (fun j _ => div_nonneg (abs_nonneg _) hMpos.le)
      (by rw [← Finset.sum_div, div_self hMpos.ne']; exact zero_lt_one) ?_
    intro j hj
    have hjd : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow := pow_mem_convexHull_products hψ j
    let s : Bool := decide (0 ≤ P.coeff j)
    have hsign : (if 0 ≤ P.coeff j then (1 : ℝ) else -1) = (if s then (1 : ℝ) else -1) := by
      simp [s]
    rw [hsign]
    have hmap : (fun x => (if s then (1 : ℝ) else -1) * (ψ x) ^ j) ∈
        (if s then (1 : ℝ) else -1) • convexHull ℝ
          { g : X → ℝ | ∃ φ : Fin j → X → ℝ,
              (∀ i, φ i ∈ Ψ) ∧ g = fun x => ∏ i : Fin j, φ i x } :=
      Set.smul_mem_smul_set hpow
    rw [← convexHull_smul] at hmap
    refine convexHull_mono ?_ hmap
    rintro g ⟨u, ⟨φ, hφ, rfl⟩, rfl⟩
    exact ⟨s, j, hjd, φ, hφ, rfl⟩

/-! ### Claim 9: Lemma 4.2 (products) -/

def claim_9 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (d : ℕ) (M : ℝ),
      ∀ (X : Type) [Fintype X] [Nonempty X] (Ψ : Set (X → ℝ)),
        (∀ φ ∈ Ψ, ∀ x, -2 ≤ φ x ∧ φ x ≤ 2) →
        ∀ ψ ∈ convexHull ℝ Ψ,
          ∃ ω ∈ M • convexHull ℝ (signedProducts Ψ d),
            LInfNorm (fnPosPart ψ - ω) < ε

theorem prove_claim_9 : claim_9 := by
  intro ε hε
  have hcont : ContinuousOn (fun x : ℝ => max x 0) (Set.Icc (-2) 2) :=
    (continuous_id.max continuous_const).continuousOn
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-2) 2 (fun x => max x 0) hcont ε hε
  refine ⟨P.natDegree, ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|, ?_⟩
  intro X _ _ Ψ hΨ ψ hψ
  refine ⟨fun x => P.eval (ψ x), mem_smul_convexHull_signedProducts_of_poly hψ P, ?_⟩
  have hψ_bd : ∀ x : X, ψ x ∈ Set.Icc (-2 : ℝ) 2 := by
    intro x
    have hcv : Convex ℝ { f : X → ℝ | -2 ≤ f x ∧ f x ≤ 2 } := by
      intro a ha b hb c d hc hd hcd
      show -2 ≤ c * a x + d * b x ∧ c * a x + d * b x ≤ 2
      exact ⟨by nlinarith [ha.1, hb.1], by nlinarith [ha.2, hb.2]⟩
    exact convexHull_min (fun φ hφ => hΨ φ hφ x) hcv hψ
  unfold LInfNorm
  rw [Finset.sup'_lt_iff]
  intro x _
  show |max (ψ x) 0 - P.eval (ψ x)| < ε
  rw [abs_sub_comm]
  exact hP (ψ x) (hψ_bd x)

/-! ### Claim 10: Lemma 4.3 (colourproducts) -/

def claim_10 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (d : ℕ) (M : ℝ),
      ∀ (r : ℕ) (hr : 0 < r) (X : Type) [Fintype X] [Nonempty X] (Ψ : Set (X → ℝ)),
        (∀ φ ∈ Ψ, ∀ x, -2 ≤ φ x ∧ φ x ≤ 2) →
        ∀ ψ : Fin r → X → ℝ, (∀ i, ψ i ∈ convexHull ℝ Ψ) →
          ∃ ω ∈ M • convexHull ℝ (signedProducts Ψ d),
            LInfNorm (fnPosPart (maxFun r hr ψ) - ω) < ε

theorem refute_claim_10 : ¬ claim_10 := by
  intro hmain
  obtain ⟨d, M, hM⟩ := hmain (1 / 2) (by norm_num)
  let r : ℕ := Nat.ceil (2 * |M| * (2 : ℝ) ^ d) + 2
  have hr : 0 < r := by omega
  let φ : Fin r → (Fin (r + 1) → ℝ) :=
    fun i x => if x = i.succ then 2 else 0
  let Ψ : Set (Fin (r + 1) → ℝ) := Set.range φ
  have hΨ : ∀ f ∈ Ψ, ∀ x, -2 ≤ f x ∧ f x ≤ 2 := by
    rintro _ ⟨i, rfl⟩ x
    dsimp [φ]; split_ifs <;> norm_num
  obtain ⟨ω, ⟨w, hw, rfl⟩, hlt⟩ := hM r hr (Fin (r + 1)) Ψ hΨ φ
    (fun i => subset_convexHull ℝ Ψ ⟨i, rfl⟩)
  have hlt' : ∀ x : Fin (r + 1), |fnPosPart (maxFun r hr φ) x - M * w x| < 1 / 2 := by
    intro x
    unfold LInfNorm at hlt
    exact (Finset.sup'_lt_iff _).mp hlt x (Finset.mem_univ x)
  have hmax0 : fnPosPart (maxFun r hr φ) 0 = 0 := by
    unfold fnPosPart maxFun
    have : ∀ i : Fin r, φ i 0 = 0 := fun i => by simp [φ, (Fin.succ_ne_zero i).symm]
    simp [this]
  have hmax_succ : ∀ i : Fin r, fnPosPart (maxFun r hr φ) i.succ = 2 := by
    intro i
    unfold fnPosPart maxFun
    have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr))
        (fun j : Fin r => φ j i.succ) = 2 := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro j _; dsimp [φ]; split_ifs <;> norm_num
      · exact le_trans (by simp [φ]) (Finset.le_sup' (fun j : Fin r => φ j i.succ) (Finset.mem_univ i))
    rw [hsup]; norm_num
  have hsum_bound : ∀ u ∈ convexHull ℝ (signedProducts Ψ d),
      ∑ i : Fin r, |u i.succ - u 0| ≤ (2 : ℝ) ^ d := by
    have hcv : Convex ℝ { u : Fin (r + 1) → ℝ | ∑ i : Fin r, |u i.succ - u 0| ≤ (2 : ℝ) ^ d } := by
      intro u hu v hv a b ha hb hab
      show ∑ i : Fin r, |(a * u i.succ + b * v i.succ) - (a * u 0 + b * v 0)| ≤ (2 : ℝ) ^ d
      calc ∑ i : Fin r, |(a * u i.succ + b * v i.succ) - (a * u 0 + b * v 0)|
          = ∑ i : Fin r, |a * (u i.succ - u 0) + b * (v i.succ - v 0)| := by
            refine Finset.sum_congr rfl fun i _ => by ring_nf
        _ ≤ ∑ i : Fin r, (a * |u i.succ - u 0| + b * |v i.succ - v 0|) := by
            refine Finset.sum_le_sum fun i _ => ?_
            calc |a * (u i.succ - u 0) + b * (v i.succ - v 0)|
                ≤ |a * (u i.succ - u 0)| + |b * (v i.succ - v 0)| := abs_add_le _ _
              _ = a * |u i.succ - u 0| + b * |v i.succ - v 0| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ = a * (∑ i : Fin r, |u i.succ - u 0|) + b * (∑ i : Fin r, |v i.succ - v 0|) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ a * (2 : ℝ) ^ d + b * (2 : ℝ) ^ d :=
            add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
        _ = (2 : ℝ) ^ d := by rw [← add_mul, hab, one_mul]
    refine convexHull_min ?_ hcv
    rintro g ⟨s, j, hjd, ψs, hψs, rfl⟩
    show ∑ i : Fin r,
      |(if s then (1 : ℝ) else -1) * (∏ a : Fin j, ψs a i.succ) -
       (if s then (1 : ℝ) else -1) * (∏ a : Fin j, ψs a 0)| ≤ (2 : ℝ) ^ d
    have hsign : |(if s then (1 : ℝ) else -1 : ℝ)| = 1 := by cases s <;> norm_num
    have hrew : ∀ i : Fin r,
        |(if s then (1 : ℝ) else -1) * (∏ a : Fin j, ψs a i.succ) -
         (if s then (1 : ℝ) else -1) * (∏ a : Fin j, ψs a 0)| =
        |(∏ a : Fin j, ψs a i.succ) - (∏ a : Fin j, ψs a 0)| := by
      intro i; rw [← mul_sub, abs_mul, hsign, one_mul]
    simp_rw [hrew]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp
    · choose idx hidx using hψs
      have h0 : ∏ a : Fin j, ψs a 0 = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hjpos⟩) ?_
        rw [← hidx ⟨0, hjpos⟩]; simp [φ, (Fin.succ_ne_zero _).symm]
      simp_rw [h0, sub_zero]
      let i0 : Fin r := idx ⟨0, hjpos⟩
      rw [Finset.sum_eq_single i0]
      · have hprod_le : |∏ a : Fin j, ψs a i0.succ| ≤ (2 : ℝ) ^ j := by
          rw [Finset.abs_prod]
          calc ∏ a : Fin j, |ψs a i0.succ| ≤ ∏ _a : Fin j, (2 : ℝ) := by
                refine finset_prod_le_prod (fun _ _ => abs_nonneg _) fun a _ => ?_
                rw [← hidx a]; dsimp [φ]; split_ifs <;> norm_num
            _ = (2 : ℝ) ^ j := by simp
        exact hprod_le.trans (pow_le_pow_right₀ (by norm_num) hjd)
      · intro i _ hne
        have hzero : ∏ a : Fin j, ψs a i.succ = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hjpos⟩) ?_
          rw [← hidx ⟨0, hjpos⟩]; dsimp [φ]
          rw [if_neg (fun h => hne (Fin.succ_injective _ h))]
        rw [hzero, abs_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hw_bd := hsum_bound w hw
  have h0 := hlt' 0
  rw [hmax0, zero_sub, abs_neg] at h0
  have hsum_big : (r : ℝ) * 1 ≤ ∑ i : Fin r, |M * w i.succ - M * w 0| := by
    have hpt : ∀ i : Fin r, (1 : ℝ) ≤ |M * w i.succ - M * w 0| := by
      intro i
      have hi := hlt' i.succ
      rw [hmax_succ i] at hi
      have h1 : 3 / 2 < M * w i.succ := by linarith [(abs_lt.mp hi).2]
      have h2 : M * w 0 < 1 / 2 := (abs_lt.mp h0).2
      have : 1 < M * w i.succ - M * w 0 := by linarith
      linarith [le_abs_self (M * w i.succ - M * w 0)]
    calc (r : ℝ) * 1 = ∑ _i : Fin r, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin r, |M * w i.succ - M * w 0| := Finset.sum_le_sum fun i _ => hpt i
  have hsum_small : ∑ i : Fin r, |M * w i.succ - M * w 0| ≤ |M| * (2 : ℝ) ^ d := by
    calc ∑ i : Fin r, |M * w i.succ - M * w 0|
        = ∑ i : Fin r, |M| * |w i.succ - w 0| :=
          Finset.sum_congr rfl fun i _ => by rw [← mul_sub, abs_mul]
      _ = |M| * ∑ i : Fin r, |w i.succ - w 0| := (Finset.mul_sum _ _ _).symm
      _ ≤ |M| * (2 : ℝ) ^ d := mul_le_mul_of_nonneg_left hw_bd (abs_nonneg M)
  have hr_big : 2 * |M| * (2 : ℝ) ^ d + 2 ≤ (r : ℝ) := by
    dsimp [r]
    push_cast
    linarith [Nat.le_ceil (2 * |M| * (2 : ℝ) ^ d)]
  have hnonneg : 0 ≤ |M| * (2 : ℝ) ^ d := by positivity
  linarith

/-! ### Helper lemmas for binomial subset weights (Lemma 4.4, 5.2, 5.3, 6.2, 6.3, 6.5) -/

noncomputable def subsetWeight {X : Type*} [Fintype X] [DecidableEq X] (g : X → ℝ) (B : Finset X) : ℝ :=
  (∏ x ∈ B, g x) * (∏ x ∈ Finset.univ \ B, (1 - g x))

lemma subsetWeight_nonneg {X : Type*} [Fintype X] [DecidableEq X] {g : X → ℝ}
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (B : Finset X) : 0 ≤ subsetWeight g B := by
  unfold subsetWeight
  exact mul_nonneg (Finset.prod_nonneg fun x _ => (hg x).1)
    (Finset.prod_nonneg fun x _ => sub_nonneg.mpr (hg x).2)

lemma sum_subsetWeight_over {X : Type*} [DecidableEq X] (T : Finset X) (a b : X → ℝ) :
    ∑ B ∈ T.powerset, (∏ x ∈ B, a x) * (∏ x ∈ T \ B, b x) = ∏ x ∈ T, (a x + b x) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x₀ T hx₀ ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ B ∈ T.powerset, (∏ x ∈ B, a x) * (∏ x ∈ insert x₀ T \ B, b x) =
          b x₀ * ∑ B ∈ T.powerset, (∏ x ∈ B, a x) * (∏ x ∈ T \ B, b x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        have hx₀B : x₀ ∉ B := fun h => hx₀ (Finset.mem_powerset.mp hB h)
        have hsdiff : insert x₀ T \ B = insert x₀ (T \ B) := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hyT, hyB⟩; exact Or.inl rfl; exact Or.inr ⟨hyT, hyB⟩
          · rintro (rfl | ⟨hyT, hyB⟩); exact ⟨Or.inl rfl, hx₀B⟩; exact ⟨Or.inr hyT, hyB⟩
        rw [hsdiff, Finset.prod_insert (by simp [hx₀])]; ring
      have h2 : ∑ B ∈ T.powerset.image (insert x₀),
            (∏ x ∈ B, a x) * (∏ x ∈ insert x₀ T \ B, b x) =
          a x₀ * ∑ B ∈ T.powerset, (∏ x ∈ B, a x) * (∏ x ∈ T \ B, b x) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun B hB => ?_
          have hx₀B : x₀ ∉ B := fun h => hx₀ (Finset.mem_powerset.mp hB h)
          have hsdiff : insert x₀ T \ insert x₀ B = T \ B := by
            ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hyT, hne⟩
              · exact absurd (Or.inl rfl) hne
              · exact ⟨hyT, fun h => hne (Or.inr h)⟩
            · rintro ⟨hyT, hyB⟩
              refine ⟨Or.inr hyT, ?_⟩
              rintro (rfl | h); exact hx₀ hyT; exact hyB h
          rw [Finset.prod_insert hx₀B, hsdiff]; ring
        · intro B₁ hB₁ B₂ hB₂ heq
          have hx₁ : x₀ ∉ B₁ := fun h => hx₀ (Finset.mem_powerset.mp hB₁ h)
          have hx₂ : x₀ ∉ B₂ := fun h => hx₀ (Finset.mem_powerset.mp hB₂ h)
          have := congr_arg (fun s => s.erase x₀) heq
          simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using this
      rw [h1, h2, ← add_mul, ih, Finset.prod_insert hx₀, add_comm (b x₀)]
    · rw [Finset.disjoint_left]
      intro B hB hB'
      rcases Finset.mem_image.mp hB' with ⟨C, _, rfl⟩
      exact hx₀ (Finset.mem_powerset.mp hB (Finset.mem_insert_self x₀ C))

lemma sum_subsetWeight_eq_one {X : Type*} [Fintype X] [DecidableEq X] (g : X → ℝ) :
    ∑ B : Finset X, subsetWeight g B = 1 := by
  have hpow : (Finset.univ : Finset (Finset X)) = (Finset.univ : Finset X).powerset := by
    ext B; simp
  rw [hpow]
  have := sum_subsetWeight_over (Finset.univ : Finset X) g (fun x => 1 - g x)
  simpa [subsetWeight] using this

lemma sum_subsetWeight_superset {X : Type*} [Fintype X] [DecidableEq X] (g : X → ℝ) (A : Finset X) :
    ∑ B ∈ Finset.univ.filter (fun B : Finset X => A ⊆ B), subsetWeight g B = ∏ x ∈ A, g x := by
  let T : Finset X := Finset.univ \ A
  have hbij : ∑ B ∈ Finset.univ.filter (fun B : Finset X => A ⊆ B), subsetWeight g B =
      ∑ C ∈ T.powerset, subsetWeight g (A ∪ C) := by
    refine Finset.sum_bij (fun B _ => B \ A) ?_ ?_ ?_ ?_
    · intro B _
      rw [Finset.mem_powerset]; intro x hx
      simp [T, (Finset.mem_sdiff.mp hx).2]
    · intro B₁ hB₁ B₂ hB₂ heq
      have h1 : A ⊆ B₁ := (Finset.mem_filter.mp hB₁).2
      have h2 : A ⊆ B₂ := (Finset.mem_filter.mp hB₂).2
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
    · intro C hC
      refine ⟨A ∪ C, by simp, ?_⟩
      have hdisj : Disjoint A C := by
        rw [Finset.disjoint_left]; intro x hxA hxC
        exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hC hxC)).2 hxA
      exact Finset.union_sdiff_cancel_left hdisj
    · intro B hB
      rw [Finset.union_sdiff_of_subset (Finset.mem_filter.mp hB).2]
  rw [hbij]
  have hrew : ∀ C ∈ T.powerset,
      subsetWeight g (A ∪ C) = (∏ x ∈ A, g x) * ((∏ x ∈ C, g x) * ∏ x ∈ T \ C, (1 - g x)) := by
    intro C hC
    have hdisj : Disjoint A C := by
      rw [Finset.disjoint_left]; intro x hxA hxC
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hC hxC)).2 hxA
    have hsdiff : Finset.univ \ (A ∪ C) = T \ C := by
      ext x; simp [T]
    unfold subsetWeight
    rw [Finset.prod_union hdisj, hsdiff]; ring
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, sum_subsetWeight_over]
  simp

lemma sum_subsetWeight_card {X : Type*} [Fintype X] [DecidableEq X] (g : X → ℝ) :
    ∑ B : Finset X, subsetWeight g B * (B.card : ℝ) = ∑ x : X, g x := by
  have h1 : ∀ B : Finset X, (B.card : ℝ) = ∑ x : X, if x ∈ B then (1 : ℝ) else 0 := by
    intro B; simp
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hf : ∑ B : Finset X, subsetWeight g B * (if x ∈ B then (1 : ℝ) else 0) =
      ∑ B ∈ Finset.univ.filter (fun B : Finset X => {x} ⊆ B), subsetWeight g B := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun B _ => by simp
  rw [hf, sum_subsetWeight_superset]
  simp

lemma sum_subsetWeight_sq_dev {X : Type*} [Fintype X] [DecidableEq X] (g : X → ℝ) :
    ∑ B : Finset X, subsetWeight g B * ((B.card : ℝ) - ∑ x : X, g x) ^ 2 =
      ∑ x : X, g x * (1 - g x) := by
  have hcard2 : ∑ B : Finset X, subsetWeight g B * (B.card : ℝ) ^ 2 =
      (∑ x : X, g x) ^ 2 + ∑ x : X, g x * (1 - g x) := by
    have hsq : ∀ B : Finset X, (B.card : ℝ) ^ 2 =
        ∑ x : X, ∑ y : X, if x ∈ B ∧ y ∈ B then (1 : ℝ) else 0 := by
      intro B
      have : (B.card : ℝ) = ∑ x : X, if x ∈ B then (1 : ℝ) else 0 := by simp
      rw [sq, this, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        split_ifs <;> simp_all
    simp_rw [hsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ x : X, ∑ B : Finset X, ∑ y : X,
        subsetWeight g B * (if x ∈ B ∧ y ∈ B then (1 : ℝ) else 0) =
        ∑ y : X, if x = y then g x else g x * g y := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hf : ∑ B : Finset X, subsetWeight g B * (if x ∈ B ∧ y ∈ B then (1 : ℝ) else 0) =
          ∑ B ∈ Finset.univ.filter (fun B : Finset X => ({x, y} : Finset X) ⊆ B),
            subsetWeight g B := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun B _ => by simp [Finset.insert_subset_iff]
      rw [hf, sum_subsetWeight_superset]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, Finset.prod_pair hxy]
    simp_rw [hinner]
    have hsum_sq : (∑ x : X, g x) ^ 2 = ∑ x : X, ∑ y : X, g x * g y := by
      rw [sq, Finset.sum_mul_sum]
    rw [hsum_sq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsplit : ∑ y : X, (if x = y then g x else g x * g y) =
        (∑ y : X, g x * g y) + (g x - g x * g x) := by
      have : ∀ y : X, (if x = y then g x else g x * g y) =
          g x * g y + (if x = y then g x - g x * g x else 0) := by
        intro y
        by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy]
      simp_rw [this, Finset.sum_add_distrib]
      simp
    rw [hsplit]; ring
  let μ := ∑ x : X, g x
  have hexp : ∀ B : Finset X,
      subsetWeight g B * ((B.card : ℝ) - μ) ^ 2 =
      subsetWeight g B * (B.card : ℝ) ^ 2 - 2 * μ * (subsetWeight g B * (B.card : ℝ)) +
      μ ^ 2 * subsetWeight g B := fun B => by ring
  change ∑ B : Finset X, subsetWeight g B * ((B.card : ℝ) - μ) ^ 2 = _
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hcard2, sum_subsetWeight_card, sum_subsetWeight_eq_one]
  dsimp [μ]; ring

/-! ### Claim 11: Lemma 4.4 (FunctToSet) -/

def claim_11 : Prop :=
  ∀ (k : ℕ) (ρ β ε : ℝ), 0 < ρ → 0 < β → 0 < ε →
    ∃ N : ℕ, ∀ (X : Type) [Fintype X] [DecidableEq X],
      N ≤ Fintype.card X →
      ∀ (S : Finset (Fin k → X)), S.Nonempty → (∀ s ∈ S, Function.Injective s) →
      (∀ B : Finset X, ρ * (Fintype.card X : ℝ) ≤ (B.card : ℝ) →
        β * (S.card : ℝ) ≤ ((S.filter (fun s => ∀ i : Fin k, s i ∈ B)).card : ℝ)) →
      ∀ g : X → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) → ρ + ε ≤ L1Norm g →
        β - ε ≤ avg S (fun s => ∏ i : Fin k, g (s i))

theorem prove_claim_11 : claim_11 := by
  intro k ρ β ε hρ hβ hε
  refine ⟨Nat.ceil (1 / (4 * ε ^ 3)) + 1, ?_⟩
  intro X _ _ hN S hSne hSinj hSdens g hg hg1
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos _) hN)
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hg_sum : (ρ + ε) * (Fintype.card X : ℝ) ≤ ∑ x : X, g x := by
    unfold L1Norm at hg1
    have habs : ∑ x : X, |g x| = ∑ x : X, g x :=
      Finset.sum_congr rfl fun x _ => abs_of_nonneg (hg x).1
    rw [habs, ← div_eq_inv_mul, le_div_iff₀ hXpos] at hg1
    exact hg1
  have hρ_le_one : ρ ≤ 1 := by
    have hsum_le : ∑ x : X, g x ≤ (Fintype.card X : ℝ) := by
      calc ∑ x : X, g x ≤ ∑ _x : X, (1 : ℝ) := Finset.sum_le_sum fun x _ => (hg x).2
        _ = (Fintype.card X : ℝ) := by simp
    nlinarith
  have hβ_le_one : β ≤ 1 := by
    have hU := hSdens Finset.univ (by simp; nlinarith)
    have hfilt : (S.filter (fun s => ∀ i : Fin k, s i ∈ (Finset.univ : Finset X))).card = S.card := by
      simp
    rw [hfilt] at hU
    nlinarith
  have hbad_prob : ∑ B ∈ Finset.univ.filter (fun B : Finset X => (B.card : ℝ) < ρ * (Fintype.card X : ℝ)),
      subsetWeight g B ≤ ε := by
    let Bad := Finset.univ.filter (fun B : Finset X => (B.card : ℝ) < ρ * (Fintype.card X : ℝ))
    have hcheb : (ε * (Fintype.card X : ℝ)) ^ 2 * ∑ B ∈ Bad, subsetWeight g B ≤
        ∑ B : Finset X, subsetWeight g B * ((B.card : ℝ) - ∑ x : X, g x) ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ B ∈ Bad, (ε * (Fintype.card X : ℝ)) ^ 2 * subsetWeight g B
          ≤ ∑ B ∈ Bad, subsetWeight g B * ((B.card : ℝ) - ∑ x : X, g x) ^ 2 := by
            refine Finset.sum_le_sum fun B hB => ?_
            have hBlt : (B.card : ℝ) < ρ * (Fintype.card X : ℝ) := (Finset.mem_filter.mp hB).2
            have hdev : ε * (Fintype.card X : ℝ) ≤ (∑ x : X, g x) - (B.card : ℝ) := by linarith
            have hsq : (ε * (Fintype.card X : ℝ)) ^ 2 ≤ ((B.card : ℝ) - ∑ x : X, g x) ^ 2 := by
              have : ((B.card : ℝ) - ∑ x : X, g x) ^ 2 = ((∑ x : X, g x) - (B.card : ℝ)) ^ 2 := by ring
              rw [this]; nlinarith [mul_pos hε hXpos]
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hsq (subsetWeight_nonneg hg B)
        _ ≤ ∑ B : Finset X, subsetWeight g B * ((B.card : ℝ) - ∑ x : X, g x) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun B =>
              mul_nonneg (subsetWeight_nonneg hg B) (sq_nonneg _)
    rw [sum_subsetWeight_sq_dev] at hcheb
    have hvar_le : ∑ x : X, g x * (1 - g x) ≤ (Fintype.card X : ℝ) / 4 := by
      calc ∑ x : X, g x * (1 - g x) ≤ ∑ _x : X, (1 / 4 : ℝ) :=
            Finset.sum_le_sum fun x _ => by nlinarith [sq_nonneg (g x - 1 / 2)]
        _ = (Fintype.card X : ℝ) / 4 := by simp [Finset.sum_const]; ring
    have hN' : 1 / (4 * ε ^ 3) ≤ (Fintype.card X : ℝ) := by
      have : (Nat.ceil (1 / (4 * ε ^ 3)) : ℝ) ≤ (Fintype.card X : ℝ) := by
        exact_mod_cast (Nat.le_of_succ_le hN)
      exact (Nat.le_ceil _).trans this
    have hdenom : 0 < (ε * (Fintype.card X : ℝ)) ^ 2 := by positivity
    have h1 : (ε * (Fintype.card X : ℝ)) ^ 2 * ∑ B ∈ Bad, subsetWeight g B ≤
        (ε * (Fintype.card X : ℝ)) ^ 2 * ε := by
      have h2 : (Fintype.card X : ℝ) / 4 ≤ (ε * (Fintype.card X : ℝ)) ^ 2 * ε := by
        have h3 : 1 ≤ 4 * ε ^ 3 * (Fintype.card X : ℝ) := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ε ^ 3)).mp hN'
          linarith
        nlinarith
      linarith
    exact le_of_mul_le_mul_left h1 hdenom
  have hgood_prob : 1 - ε ≤ ∑ B ∈ Finset.univ.filter
      (fun B : Finset X => ρ * (Fintype.card X : ℝ) ≤ (B.card : ℝ)), subsetWeight g B := by
    have htot := sum_subsetWeight_eq_one g
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun B : Finset X => ρ * (Fintype.card X : ℝ) ≤ (B.card : ℝ)) (subsetWeight g)
    have hnot : (Finset.univ.filter fun B : Finset X => ¬ ρ * (Fintype.card X : ℝ) ≤ (B.card : ℝ)) =
        Finset.univ.filter fun B : Finset X => (B.card : ℝ) < ρ * (Fintype.card X : ℝ) := by
      ext B; simp [not_le]
    rw [hnot, htot] at hsplit
    linarith
  have hexp : ∑ s ∈ S, ∏ i : Fin k, g (s i) =
      ∑ B : Finset X, subsetWeight g B *
        ((S.filter (fun s => ∀ i : Fin k, s i ∈ B)).card : ℝ) := by
    have hterm : ∀ s ∈ S, ∏ i : Fin k, g (s i) =
        ∑ B ∈ Finset.univ.filter (fun B : Finset X => ∀ i : Fin k, s i ∈ B), subsetWeight g B := by
      intro s hs
      let A : Finset X := Finset.univ.image s
      have hfilt : (Finset.univ.filter fun B : Finset X => ∀ i : Fin k, s i ∈ B) =
          Finset.univ.filter fun B : Finset X => A ⊆ B := by
        ext B; simp [A, Finset.subset_iff]
      rw [hfilt, sum_subsetWeight_superset, Finset.prod_image (fun a _ b _ h => hSinj s hs h)]
    rw [Finset.sum_congr rfl hterm]
    have hswap : ∑ s ∈ S, ∑ B ∈ Finset.univ.filter (fun B : Finset X => ∀ i : Fin k, s i ∈ B),
        subsetWeight g B =
        ∑ B : Finset X, ∑ s ∈ S, if ∀ i : Fin k, s i ∈ B then subsetWeight g B else 0 := by
      simp_rw [Finset.sum_filter]; exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun B _ => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hge : (β - ε) * (S.card : ℝ) ≤ ∑ s ∈ S, ∏ i : Fin k, g (s i) := by
    rw [hexp]
    let Good := Finset.univ.filter (fun B : Finset X => ρ * (Fintype.card X : ℝ) ≤ (B.card : ℝ))
    calc (β - ε) * (S.card : ℝ)
        ≤ (1 - ε) * (β * (S.card : ℝ)) := by
          have h1 : ε * β ≤ ε := by nlinarith
          nlinarith
      _ ≤ (∑ B ∈ Good, subsetWeight g B) * (β * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hgood_prob (by positivity)
      _ = ∑ B ∈ Good, subsetWeight g B * (β * (S.card : ℝ)) := Finset.sum_mul _ _ _
      _ ≤ ∑ B ∈ Good, subsetWeight g B *
            ((S.filter (fun s => ∀ i : Fin k, s i ∈ B)).card : ℝ) :=
          Finset.sum_le_sum fun B hB =>
            mul_le_mul_of_nonneg_left (hSdens B (Finset.mem_filter.mp hB).2)
              (subsetWeight_nonneg hg B)
      _ ≤ ∑ B : Finset X, subsetWeight g B *
            ((S.filter (fun s => ∀ i : Fin k, s i ∈ B)).card : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun B =>
            mul_nonneg (subsetWeight_nonneg hg B) (Nat.cast_nonneg _)
  unfold avg
  rw [← div_eq_inv_mul, le_div_iff₀ hSpos]
  exact hge

/-! ### Claim 12: Lemma 4.6 (RamseyFtoS) -/

def claim_12 : Prop :=
  ∀ (k r : ℕ), 0 < k → 0 < r → ∀ (β : ℝ), 0 < β →
    ∀ (X : Type) [Fintype X] [DecidableEq X] (S : Finset (Fin k → X)),
      S.Nonempty → (∀ s ∈ S, Function.Injective s) →
      (∀ c : X → Fin r,
        β * (S.card : ℝ) ≤
          ((S.filter (fun s => ∃ i : Fin r, ∀ j : Fin k, c (s j) = i)).card : ℝ)) →
      ∀ g : Fin r → X → ℝ, (∀ i x, 0 ≤ g i x ∧ g i x ≤ 1) → (∀ x, ∑ i : Fin r, g i x = 1) →
        β ≤ avg S (fun s => ∑ i : Fin r, ∏ j : Fin k, g i (s j))

theorem prove_claim_12 : claim_12 := by
  intro k r hk hr β hβ X _ _ S hSne hSinj hRam g hg01 hg1
  classical
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  let w : (X → Fin r) → ℝ := fun c => ∏ x : X, g (c x) x
  have hw0 : ∀ c : X → Fin r, 0 ≤ w c := fun c =>
    Finset.prod_nonneg fun x _ => (hg01 (c x) x).1
  have hw1 : ∑ c : X → Fin r, w c = 1 := by
    have hprod := Fintype.prod_sum (fun (x : X) (i : Fin r) => g i x)
    have : ∑ c : X → Fin r, w c = ∏ x : X, ∑ i : Fin r, g i x := hprod.symm
    rw [this]; exact Finset.prod_eq_one fun x _ => hg1 x
  have hmono : ∀ s ∈ S, ∀ i : Fin r,
      ∑ c ∈ Finset.univ.filter (fun c : X → Fin r => ∀ j : Fin k, c (s j) = i), w c =
      ∏ j : Fin k, g i (s j) := by
    intro s hs i
    let A : Finset X := Finset.univ.image s
    let e : { c : X → Fin r // ∀ j : Fin k, c (s j) = i } ≃ ({ x : X // x ∉ A } → Fin r) :=
      { toFun := fun c x => c.1 x.1
        invFun := fun f => ⟨fun x => if hx : x ∈ A then i else f ⟨x, hx⟩,
          fun j => by
            have hmem : s j ∈ A := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
            simp [hmem]⟩
        left_inv := fun ⟨c, hc⟩ => by
          apply Subtype.ext; funext x; dsimp; split_ifs with hx
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact (hc j).symm
          · rfl
        right_inv := fun f => by ext ⟨x, hx⟩; simp [hx] }
    rw [← Finset.sum_coe_sort]
    have hre : ∑ c : { c : X → Fin r // c ∈ Finset.univ.filter (fun c : X → Fin r => ∀ j : Fin k, c (s j) = i) },
        w c.1 = ∑ f : { x : X // x ∉ A } → Fin r, w (e.symm f).1 := by
      refine Fintype.sum_equiv
        ((Equiv.subtypeEquivRight (by simp)).trans e) _ _ fun c => ?_
      have hback : (e.symm (e ⟨c.1, (Finset.mem_filter.mp c.2).2⟩)).1 = c.1 :=
        congr_arg Subtype.val (e.left_inv _)
      exact congr_arg w hback.symm
    rw [hre]
    have hw_fac : ∀ f : { x : X // x ∉ A } → Fin r,
        w (e.symm f).1 = (∏ x ∈ A, g i x) * (∏ x : { x : X // x ∉ A }, g (f x) x.1) := by
      intro f
      unfold w
      rw [← Finset.prod_sdiff (Finset.subset_univ A), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun x hx => ?_
        simp [e, hx]
      · rw [← Finset.prod_coe_sort]
        exact Fintype.prod_equiv (M := ℝ)
          (Equiv.subtypeEquivRight (p := fun x => x ∈ Finset.univ \ A) (q := fun x => x ∉ A)
            (fun _ => by simp))
          (fun ⟨x, _⟩ => g ((e.symm f).1 x) x)
          (fun x => g (f x) x.1)
          fun ⟨x, hx⟩ => by
            have hnot : x ∉ A := (Finset.mem_sdiff.mp hx).2
            simp [e, hnot]
            rfl
    simp_rw [hw_fac, ← Finset.mul_sum]
    have hsum1 : ∑ f : { x : X // x ∉ A } → Fin r, ∏ x : { x : X // x ∉ A }, g (f x) x.1 = 1 := by
      have hps := Fintype.prod_sum (fun (x : { x : X // x ∉ A }) (i : Fin r) => g i x.1)
      rw [← hps]
      exact Finset.prod_eq_one fun x _ => hg1 x.1
    rw [hsum1, mul_one, Finset.prod_image (fun a _ b _ h => hSinj s hs h)]
  have hexp : ∑ s ∈ S, ∑ i : Fin r, ∏ j : Fin k, g i (s j) =
      ∑ c : X → Fin r, w c *
        ((S.filter (fun s => ∃ i : Fin r, ∀ j : Fin k, c (s j) = i)).card : ℝ) := by
    have h1 : ∀ s ∈ S, ∑ i : Fin r, ∏ j : Fin k, g i (s j) =
        ∑ c : X → Fin r, if ∃ i : Fin r, ∀ j : Fin k, c (s j) = i then w c else 0 := by
      intro s hs
      rw [Finset.sum_congr rfl fun i _ => (hmono s hs i).symm]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hex : ∃ i : Fin r, ∀ j : Fin k, c (s j) = i
      · obtain ⟨i₀, hi₀⟩ := hex
        rw [if_pos ⟨i₀, hi₀⟩, Finset.sum_eq_single i₀]
        · rw [if_pos hi₀]
        · intro i _ hne
          rw [if_neg]
          intro hi; exact hne ((hi ⟨0, hk⟩).symm.trans (hi₀ ⟨0, hk⟩))
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hex]
        exact Finset.sum_eq_zero fun i _ => if_neg fun hi => hex ⟨i, hi⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hge : β * (S.card : ℝ) ≤ ∑ s ∈ S, ∑ i : Fin r, ∏ j : Fin k, g i (s j) := by
    rw [hexp]
    calc β * (S.card : ℝ) = (∑ c : X → Fin r, w c) * (β * (S.card : ℝ)) := by rw [hw1, one_mul]
      _ = ∑ c : X → Fin r, w c * (β * (S.card : ℝ)) := Finset.sum_mul _ _ _
      _ ≤ ∑ c : X → Fin r, w c *
            ((S.filter (fun s => ∃ i : Fin r, ∀ j : Fin k, c (s j) = i)).card : ℝ) :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hRam c) (hw0 c)
  unfold avg
  rw [← div_eq_inv_mul, le_div_iff₀ hSpos]
  exact hge

/-! ### Claim 13: Lemma 4.7 (RamseyFtoS2) -/

def claim_13 : Prop :=
  ∀ (k r : ℕ), 0 < k → 0 < r → ∀ (β : ℝ), 0 < β →
    ∀ (X : Type) [Fintype X] [DecidableEq X] (S : Finset (Fin k → X)),
      S.Nonempty → IsHomogeneous S → (∀ s ∈ S, Function.Injective s) →
      (∀ c : X → Fin r,
        β * (S.card : ℝ) ≤
          ((S.filter (fun s => ∃ i : Fin r, ∀ j : Fin k, c (s j) = i)).card : ℝ)) →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ g : Fin r → X → ℝ, (∀ i x, 0 ≤ g i x ∧ g i x ≤ 1) →
          (1 - δ) * (Fintype.card X : ℝ) ≤
            ((Finset.univ.filter (fun x : X => (1 / 2 : ℝ) ≤ ∑ i : Fin r, g i x)).card : ℝ) →
          (2 : ℝ) ^ (-(k + 1 : ℤ)) * β ≤ avg S (fun s => ∑ i : Fin r, ∏ j : Fin k, g i (s j))

theorem prove_claim_13 : claim_13 := by
  intro k r hk hr β hβ X _ _ S hSne hS hSinj hRam
  haveI : Nonempty X := ⟨hSne.choose ⟨0, hk⟩⟩
  classical
  let δ : ℝ := (2 : ℝ) ^ (-(k + 1 : ℤ)) * β / (k : ℝ)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδpos, fun g hg01 hdense => ?_⟩
  let Y : Finset X := Finset.univ.filter (fun x : X => ∑ i : Fin r, g i x < 1 / 2)
  have hYcard : (Y.card : ℝ) ≤ δ * (Fintype.card X : ℝ) := by
    have hcomp : Y.card + (Finset.univ.filter (fun x : X => (1 / 2 : ℝ) ≤ ∑ i : Fin r, g i x)).card =
        Fintype.card X := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X))
        (fun x : X => (1 / 2 : ℝ) ≤ ∑ i : Fin r, g i x)
      have hYeq : Y = Finset.univ.filter (fun x : X => ¬ (1 / 2 : ℝ) ≤ ∑ i : Fin r, g i x) := by
        ext x; simp [Y, not_le]
      rw [hYeq, add_comm]; simpa using h1
    have hcomp' : (Y.card : ℝ) +
        ((Finset.univ.filter (fun x : X => (1 / 2 : ℝ) ≤ ∑ i : Fin r, g i x)).card : ℝ) =
        (Fintype.card X : ℝ) := by exact_mod_cast hcomp
    linarith
  let h : Fin r → X → ℝ := fun i x =>
    if x ∈ Y then (if i = ⟨0, hr⟩ then 1 else 0)
    else g i x / (∑ j : Fin r, g j x)
  have hh01 : ∀ i x, 0 ≤ h i x ∧ h i x ≤ 1 := by
    intro i x
    dsimp [h]
    split_ifs with hx hi
    · exact ⟨zero_le_one, le_refl 1⟩
    · exact ⟨le_refl 0, zero_le_one⟩
    · have hsum_ge : (1 / 2 : ℝ) ≤ ∑ j : Fin r, g j x := by
        simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx; exact hx
      have hsum_pos : 0 < ∑ j : Fin r, g j x := by linarith
      refine ⟨div_nonneg (hg01 i x).1 hsum_pos.le, (div_le_one hsum_pos).mpr ?_⟩
      exact Finset.single_le_sum (fun j _ => (hg01 j x).1) (Finset.mem_univ i)
  have hh1 : ∀ x, ∑ i : Fin r, h i x = 1 := by
    intro x
    by_cases hx : x ∈ Y
    · simp [h, hx]
    · have hsum_ge : (1 / 2 : ℝ) ≤ ∑ j : Fin r, g j x := by
        simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx; exact hx
      have hsum_pos : 0 < ∑ j : Fin r, g j x := by linarith
      simp only [h, if_neg hx]
      rw [← Finset.sum_div, div_self hsum_pos.ne']
  have hle2g : ∀ i x, x ∉ Y → h i x ≤ 2 * g i x := by
    intro i x hx
    have hsum_ge : (1 / 2 : ℝ) ≤ ∑ j : Fin r, g j x := by
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx; exact hx
    have hsum_pos : 0 < ∑ j : Fin r, g j x := by linarith
    simp only [h, if_neg hx]
    rw [div_le_iff₀ hsum_pos]
    nlinarith [(hg01 i x).1]
  have hram_h := prove_claim_12 k r hk hr β hβ X S hSne hSinj hRam h hh01 hh1
  let T : Finset (Fin k → X) := S.filter (fun s => ∃ j : Fin k, s j ∈ Y)
  have hTcard : (T.card : ℝ) ≤ (k : ℝ) * δ * (S.card : ℝ) := by
    have hsub : T ⊆ Finset.univ.biUnion (fun j : Fin k => Y.biUnion (fun y => S_j S j y)) := by
      intro s hs
      obtain ⟨hsS, j, hjY⟩ := Finset.mem_filter.mp hs
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_univ j, Finset.mem_biUnion.mpr ⟨s j, hjY, ?_⟩⟩
      simp [S_j, hsS]
    have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have h1 : (T.card : ℝ) ≤ ∑ j : Fin k, ∑ y ∈ Y, ((S_j S j y).card : ℝ) := by
      have hnat : T.card ≤ ∑ j : Fin k, ∑ y ∈ Y, (S_j S j y).card :=
        (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun j _ => Finset.card_biUnion_le))
      exact_mod_cast hnat
    have hSj_val : ∀ (j : Fin k) (y : X), ((S_j S j y).card : ℝ) =
        (S.card : ℝ) / (Fintype.card X : ℝ) := by
      intro j y
      have hc := card_S_eq_card_X_mul_S_j S hS j y
      have hc' : (S.card : ℝ) = (Fintype.card X : ℝ) * ((S_j S j y).card : ℝ) := by exact_mod_cast hc
      field_simp [hXpos.ne']; linarith
    simp_rw [hSj_val] at h1
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h1
    calc (T.card : ℝ) ≤ (k : ℝ) * ((Y.card : ℝ) * ((S.card : ℝ) / (Fintype.card X : ℝ))) := h1
      _ ≤ (k : ℝ) * ((δ * (Fintype.card X : ℝ)) * ((S.card : ℝ) / (Fintype.card X : ℝ))) := by
          gcongr
      _ = (k : ℝ) * δ * (S.card : ℝ) := by field_simp [hXpos.ne']
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hsum_h : β * (S.card : ℝ) ≤ ∑ s ∈ S, ∑ i : Fin r, ∏ j : Fin k, h i (s j) := by
    unfold avg at hram_h
    rw [← div_eq_inv_mul, le_div_iff₀ hSpos] at hram_h
    exact hram_h
  have hT_bd : ∑ s ∈ T, ∑ i : Fin r, ∏ j : Fin k, h i (s j) ≤ (T.card : ℝ) := by
    calc ∑ s ∈ T, ∑ i : Fin r, ∏ j : Fin k, h i (s j)
        ≤ ∑ _s ∈ T, (1 : ℝ) := by
          refine Finset.sum_le_sum fun s _ => ?_
          calc ∑ i : Fin r, ∏ j : Fin k, h i (s j)
              ≤ ∑ i : Fin r, h i (s ⟨0, hk⟩) := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [← Finset.mul_prod_erase Finset.univ (fun j => h i (s j)) (Finset.mem_univ ⟨0, hk⟩)]
                have hple : ∏ j ∈ Finset.univ.erase ⟨0, hk⟩, h i (s j) ≤ 1 :=
                  finset_prod_le_one (fun j _ => (hh01 i (s j)).1) (fun j _ => (hh01 i (s j)).2)
                calc h i (s ⟨0, hk⟩) * ∏ j ∈ Finset.univ.erase ⟨0, hk⟩, h i (s j)
                    ≤ h i (s ⟨0, hk⟩) * 1 := mul_le_mul_of_nonneg_left hple (hh01 i _).1
                  _ = h i (s ⟨0, hk⟩) := mul_one _
            _ = 1 := hh1 _
      _ = (T.card : ℝ) := by simp
  have hmain : (2 : ℝ) ^ (-(k + 1 : ℤ)) * β * (S.card : ℝ) ≤
      ∑ s ∈ S, ∑ i : Fin r, ∏ j : Fin k, g i (s j) := by
    have hsplit : ∑ s ∈ S, ∑ i : Fin r, ∏ j : Fin k, h i (s j) =
        (∑ s ∈ S \ T, ∑ i : Fin r, ∏ j : Fin k, h i (s j)) +
        (∑ s ∈ T, ∑ i : Fin r, ∏ j : Fin k, h i (s j)) := by
      rw [← Finset.sum_union (Finset.sdiff_disjoint), Finset.sdiff_union_of_subset (Finset.filter_subset _ S)]
    have hST_le : ∑ s ∈ S \ T, ∑ i : Fin r, ∏ j : Fin k, h i (s j) ≤
        (2 : ℝ) ^ k * ∑ s ∈ S \ T, ∑ i : Fin r, ∏ j : Fin k, g i (s j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs => ?_
      have hnotY : ∀ j : Fin k, s j ∉ Y := by
        intro j hj
        have hmemT : s ∈ T := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hs).1, j, hj⟩
        exact (Finset.mem_sdiff.mp hs).2 hmemT
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      calc ∏ j : Fin k, h i (s j)
          ≤ ∏ j : Fin k, (2 * g i (s j)) :=
            finset_prod_le_prod (fun j _ => (hh01 i (s j)).1) fun j _ => hle2g i (s j) (hnotY j)
        _ = (2 : ℝ) ^ k * ∏ j : Fin k, g i (s j) := by rw [Finset.prod_mul_distrib]; simp
    have hsub_g : ∑ s ∈ S \ T, ∑ i : Fin r, ∏ j : Fin k, g i (s j) ≤
        ∑ s ∈ S, ∑ i : Fin r, ∏ j : Fin k, g i (s j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) fun s _ _ =>
        Finset.sum_nonneg fun i _ => Finset.prod_nonneg fun j _ => (hg01 i (s j)).1
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2pow : (2 : ℝ) ^ (-(k + 1 : ℤ)) = ((2 : ℝ) ^ k)⁻¹ / 2 := by
      rw [zpow_neg, show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
        pow_succ, mul_inv, div_eq_mul_inv]
    have hkδ : (k : ℝ) * δ = (2 : ℝ) ^ (-(k + 1 : ℤ)) * β := by
      dsimp [δ]; field_simp [hkpos.ne']
    have h2inv_le : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hstep1 : ((2 : ℝ) ^ k)⁻¹ * (β * (S.card : ℝ) - (T.card : ℝ)) ≤
        ∑ s ∈ S, ∑ i : Fin r, ∏ j : Fin k, g i (s j) := by
      have h1 : β * (S.card : ℝ) - (T.card : ℝ) ≤
          (2 : ℝ) ^ k * ∑ s ∈ S, ∑ i : Fin r, ∏ j : Fin k, g i (s j) := by
        have : (2 : ℝ) ^ k * ∑ s ∈ S \ T, ∑ i : Fin r, ∏ j : Fin k, g i (s j) ≤
            (2 : ℝ) ^ k * ∑ s ∈ S, ∑ i : Fin r, ∏ j : Fin k, g i (s j) :=
          mul_le_mul_of_nonneg_left hsub_g h2k_pos.le
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h2k_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ h2k_pos.ne', one_mul] at h2
      exact h2
    have hTnn : 0 ≤ (T.card : ℝ) := Nat.cast_nonneg _
    have hstep2 : (2 : ℝ) ^ (-(k + 1 : ℤ)) * β * (S.card : ℝ) ≤
        ((2 : ℝ) ^ k)⁻¹ * (β * (S.card : ℝ) - (T.card : ℝ)) := by
      rw [h2pow]
      have hTle : (T.card : ℝ) ≤ (((2 : ℝ) ^ k)⁻¹ / 2) * β * (S.card : ℝ) := by
        rw [← h2pow, ← hkδ]; exact hTcard
      have hTmul : ((2 : ℝ) ^ k)⁻¹ * (T.card : ℝ) ≤ 1 * (T.card : ℝ) :=
        mul_le_mul_of_nonneg_right h2inv_le hTnn
      linarith
    exact hstep2.trans hstep1
  unfold avg
  rw [← div_eq_inv_mul, le_div_iff₀ hSpos]
  exact hmain

/-! ### Helper lemmas for Bernstein / Correlation / Chernoff (Section 5) -/

lemma exp_le_bernstein_poly (u c : ℝ) (hu : u ≤ c) (hc0 : 0 ≤ c) (hc3 : c < 3) :
    Real.exp u ≤ 1 + u + u ^ 2 / (2 * (1 - c / 3)) := by
  have hden_pos : 0 < 1 - c / 3 := by linarith
  have hden_le1 : 1 - c / 3 ≤ 1 := by linarith
  by_cases hu0 : u ≤ 0
  · have hquad : Real.exp u ≤ 1 + u + u ^ 2 / 2 := by
      let f : ℝ → ℝ := fun x => 1 + x + x ^ 2 / 2 - Real.exp x
      have hfderiv : ∀ x : ℝ, HasDerivAt f (1 + x - Real.exp x) x := by
        intro x
        have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x :=
          (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x) |>.congr_deriv (by ring)
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
          have := (hasDerivAt_pow 2 x).div_const 2
          simpa using this
        exact (h1.add h2).sub (Real.hasDerivAt_exp x)
      have hanti : Antitone f := antitone_of_deriv_nonpos
        (fun x => (hfderiv x).differentiableAt)
        (fun x => by rw [(hfderiv x).deriv]; linarith [Real.add_one_le_exp x])
      have h0 : f 0 ≤ f u := hanti hu0
      dsimp [f] at h0
      norm_num at h0
      linarith
    have hsq : u ^ 2 / 2 ≤ u ^ 2 / (2 * (1 - c / 3)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [sq_nonneg u]
    linarith
  · push_neg at hu0
    have hu3 : u < 3 := lt_of_le_of_lt hu hc3
    have hstep : Real.exp u ≤ 1 + u + u ^ 2 / (2 * (1 - u / 3)) := by
      have h1u : 0 < 1 - u / 3 := by linarith
      have hr : ∀ x : ℝ, 0 ≤ x →
          1 - x / 3 ≤ Real.exp (-x) * (1 + 2 * x / 3 + x ^ 2 / 6) := by
        intro x hx
        let r : ℝ → ℝ := fun t => Real.exp (-t) * (1 + 2 * t / 3 + t ^ 2 / 6) - (1 - t / 3)
        have hder : ∀ t : ℝ, HasDerivAt r
            ((Real.exp t - (1 + t + t ^ 2 / 2)) * (Real.exp (-t) / 3)) t := by
          intro t
          have ha : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t :=
            ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
          have hb : HasDerivAt (fun t : ℝ => 1 + 2 * t / 3 + t ^ 2 / 6) (2 / 3 + t / 3) t := by
            have h1 : HasDerivAt (fun t : ℝ => 2 * t / 3) (2 / 3) t :=
              (((hasDerivAt_id t).const_mul (2 : ℝ)).div_const 3).congr_deriv (by ring)
            have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 6) (t / 3) t :=
              ((hasDerivAt_pow 2 t).div_const 6).congr_deriv (by ring)
            exact (((hasDerivAt_const t (1 : ℝ)).add h1).add h2).congr_deriv (by ring)
          have hc' : HasDerivAt (fun t : ℝ => 1 - t / 3) (-1 / 3) t :=
            ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const 3)).congr_deriv (by ring)
          have hmul := (ha.mul hb).sub hc'
          refine hmul.congr_deriv ?_
          have hexp_mul : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
          calc -Real.exp (-t) * (1 + 2 * t / 3 + t ^ 2 / 6) +
                Real.exp (-t) * (2 / 3 + t / 3) - -1 / 3
              = (1 - (1 + t + t ^ 2 / 2) * Real.exp (-t)) / 3 := by ring
            _ = (Real.exp t * Real.exp (-t) - (1 + t + t ^ 2 / 2) * Real.exp (-t)) / 3 := by
                rw [hexp_mul]
            _ = (Real.exp t - (1 + t + t ^ 2 / 2)) * (Real.exp (-t) / 3) := by ring
        have hexp_ge : ∀ t : ℝ, 0 ≤ t → 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
          intro t ht
          let q : ℝ → ℝ := fun z => Real.exp z - (1 + z + z ^ 2 / 2)
          have hqd : ∀ z : ℝ, HasDerivAt q (Real.exp z - (1 + z)) z := by
            intro z
            have h1 : HasDerivAt (fun z : ℝ => 1 + z) 1 z :=
              (hasDerivAt_const z (1 : ℝ)).add (hasDerivAt_id z) |>.congr_deriv (by ring)
            have h2 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) z z := by
              simpa using (hasDerivAt_pow 2 z).div_const 2
            exact (Real.hasDerivAt_exp z).sub (h1.add h2)
          have hmono : Monotone q := monotone_of_deriv_nonneg
            (fun z => (hqd z).differentiableAt)
            (fun z => by rw [(hqd z).deriv]; linarith [Real.add_one_le_exp z])
          have hq0 : q 0 ≤ q t := hmono ht
          dsimp [q] at hq0; norm_num at hq0; linarith
        have hmono_r : MonotoneOn r (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hder t).continuousAt.continuousWithinAt)
          (fun t _ => (hder t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Ici] at ht
            rw [(hder t).deriv]
            exact mul_nonneg (sub_nonneg.mpr (hexp_ge t ht.le)) (by positivity))
        have hr0 : r 0 ≤ r x := hmono_r Set.self_mem_Ici hx hx
        dsimp [r] at hr0; norm_num at hr0; linarith
      have hru := hr u hu0.le
      have hmul := mul_le_mul_of_nonneg_left hru (Real.exp_pos u).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
      have hdiv : Real.exp u ≤ (1 + 2 * u / 3 + u ^ 2 / 6) / (1 - u / 3) :=
        (le_div_iff₀ h1u).mpr (by linarith)
      have halg : (1 + 2 * u / 3 + u ^ 2 / 6) / (1 - u / 3) =
          1 + u + u ^ 2 / (2 * (1 - u / 3)) := by
        field_simp [h1u.ne']; ring
      linarith
    have hmono_c : u ^ 2 / (2 * (1 - u / 3)) ≤ u ^ 2 / (2 * (1 - c / 3)) := by
      have h1u : 0 < 1 - u / 3 := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg u]
    linarith

/-! ### Claim 14: Lemma 5.1 (Bernstein) -/

def claim_14 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (n : ℕ) (M t : ℝ),
    0 < M → 0 < t →
    ∀ Y : Fin n → Ω → ℝ,
      ProbabilityTheory.iIndepFun Y P →
      (∀ i, Measurable (Y i)) →
      (∀ i ω, 0 ≤ Y i ω ∧ Y i ω ≤ M) →
      P.real { ω | t ≤ |(∑ i : Fin n, Y i ω) - ∫ ω', (∑ i : Fin n, Y i ω') ∂P| } ≤
        2 * Real.exp (-(t ^ 2) / (2 * ((∑ i : Fin n, ProbabilityTheory.variance (Y i) P) + M * t / 3)))

theorem prove_claim_14 : claim_14 := by
  intro Ω _ P _ n M t hM ht Y hind hmeas hbd
  let V : ℝ := ∑ i : Fin n, ProbabilityTheory.variance (Y i) P
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun i _ => ProbabilityTheory.variance_nonneg (Y i) P
  have hden_pos : 0 < V + M * t / 3 := by positivity
  let lam : ℝ := t / (V + M * t / 3)
  have hY_int : ∀ i : Fin n, MeasureTheory.Integrable (Y i) P := by
    intro i
    refine MeasureTheory.Integrable.of_bound (hmeas i).aestronglyMeasurable M ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hbd i ω).1]
    exact (hbd i ω).2
  have hmean_bd : ∀ i : Fin n, 0 ≤ ∫ ω, Y i ω ∂P ∧ ∫ ω, Y i ω ∂P ≤ M := by
    intro i
    constructor
    · exact MeasureTheory.integral_nonneg fun ω => (hbd i ω).1
    · calc ∫ ω, Y i ω ∂P ≤ ∫ _ω, M ∂P :=
            MeasureTheory.integral_mono (hY_int i) (MeasureTheory.integrable_const M)
              fun ω => (hbd i ω).2
        _ = M := by simp
  let Z : Fin n → Ω → ℝ := fun i ω => Y i ω - ∫ ω', Y i ω' ∂P
  have hZ_meas : ∀ i, Measurable (Z i) := fun i => (hmeas i).sub measurable_const
  have hZ_bd : ∀ i ω, |Z i ω| ≤ M := fun i ω => by
    dsimp [Z]
    rw [abs_le]
    constructor <;> linarith [(hbd i ω).1, (hbd i ω).2, (hmean_bd i).1, (hmean_bd i).2]
  have hZ_ind : ProbabilityTheory.iIndepFun Z P := by
    have : Z = fun i => (fun x : ℝ => x - ∫ ω', Y i ω' ∂P) ∘ Y i := rfl
    rw [this]
    exact hind.comp (fun i => fun x => x - ∫ ω', Y i ω' ∂P)
      (fun i => measurable_id.sub measurable_const)
  have hZ_int : ∀ i, MeasureTheory.Integrable (Z i) P :=
    fun i => (hY_int i).sub (MeasureTheory.integrable_const _)
  have hZ_mean0 : ∀ i, ∫ ω, Z i ω ∂P = 0 := by
    intro i; dsimp [Z]
    rw [MeasureTheory.integral_sub (hY_int i) (MeasureTheory.integrable_const _)]
    simp
  have hZ_sq_int : ∀ i, MeasureTheory.Integrable (fun ω => (Z i ω) ^ 2) P := by
    intro i
    refine MeasureTheory.Integrable.of_bound ((hZ_meas i).pow_const 2).aestronglyMeasurable (M ^ 2) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := hZ_bd i ω
    nlinarith [sq_abs (Z i ω), abs_nonneg (Z i ω)]
  have hZ_sq_eq : ∀ i, ∫ ω, (Z i ω) ^ 2 ∂P = ProbabilityTheory.variance (Y i) P := by
    intro i
    rw [← ProbabilityTheory.centralMoment_two_eq_variance (hmeas i).aemeasurable]
    rfl
  have hsum_eq : ∀ ω, (∑ i : Fin n, Y i ω) - ∫ ω', (∑ i : Fin n, Y i ω') ∂P =
      (∑ i : Fin n, Z i) ω := by
    have hint_sum_eq : ∫ ω', (∑ i : Fin n, Y i ω') ∂P = ∑ i : Fin n, ∫ ω', Y i ω' ∂P := by
      have hgen : ∀ s : Finset (Fin n), ∫ ω', (∑ i ∈ s, Y i ω') ∂P = ∑ i ∈ s, ∫ ω', Y i ω' ∂P := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have hs_int : MeasureTheory.Integrable (fun ω' => ∑ i ∈ s, Y i ω') P := by
            clear ha ih
            induction s using Finset.induction_on with
            | empty => simpa using MeasureTheory.integrable_zero Ω ℝ P
            | insert b t hb iht =>
              have hfun : (fun ω' => ∑ i ∈ insert b t, Y i ω') = fun ω' => Y b ω' + ∑ i ∈ t, Y i ω' := by
                ext ω'; exact Finset.sum_insert hb
              rw [hfun]; exact (hY_int b).add iht
          have hfun : (fun ω' => ∑ i ∈ insert a s, Y i ω') = fun ω' => Y a ω' + ∑ i ∈ s, Y i ω' := by
            ext ω'; exact Finset.sum_insert ha
          rw [hfun, MeasureTheory.integral_add (hY_int a) hs_int, ih, Finset.sum_insert ha]
      exact hgen Finset.univ
    intro ω
    rw [hint_sum_eq]
    simp [Z, Finset.sum_sub_distrib]
  rcases eq_or_lt_of_le hV_nn with hV0_eq | hV_pos
  · have hV0 : V = 0 := hV0_eq.symm
    have hvar0 : ∀ i : Fin n, ProbabilityTheory.variance (Y i) P = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ProbabilityTheory.variance_nonneg (Y j) P)).mp
        hV0 i (Finset.mem_univ i)
    have hZ0_ae : ∀ i : Fin n, ∀ᵐ ω ∂P, Z i ω = 0 := fun i => by
      have hint0 : ∫ ω, (Z i ω) ^ 2 ∂P = 0 := by rw [hZ_sq_eq i, hvar0 i]
      have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (Z i ω))
        (hZ_sq_int i)).mp hint0
      filter_upwards [hae] with ω hω
      exact sq_eq_zero_iff.mp hω
    have hsum0_ae : ∀ᵐ ω ∂P, (∑ i : Fin n, Z i) ω = 0 := by
      have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, Z i ω = 0 := MeasureTheory.ae_all_iff.mpr hZ0_ae
      filter_upwards [hall] with ω hω
      simp [hω]
    have hmeas0 : P { ω | t ≤ |(∑ i : Fin n, Y i ω) - ∫ ω', (∑ i : Fin n, Y i ω') ∂P| } = 0 := by
      rw [MeasureTheory.measure_eq_zero_iff_ae_notMem]
      filter_upwards [hsum0_ae] with ω hω
      simp only [Set.mem_setOf_eq, hsum_eq, hω, abs_zero, not_le]
      exact ht
    rw [MeasureTheory.measureReal_def, hmeas0, ENNReal.toReal_zero]
    positivity
  have hlam_pos : 0 < lam := div_pos ht hden_pos
  have hlamM_lt : lam * M < 3 := by
    dsimp [lam]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
    linarith
  have hmgf_one : ∀ (s : ℝ), |s| = lam → ∀ i : Fin n,
      ProbabilityTheory.mgf (Z i) P s ≤
        Real.exp (s ^ 2 * ProbabilityTheory.variance (Y i) P / (2 * (1 - lam * M / 3))) := by
    intro s hs i
    have hpt : ∀ ω, Real.exp (s * Z i ω) ≤
        1 + s * Z i ω + (s * Z i ω) ^ 2 / (2 * (1 - lam * M / 3)) := by
      intro ω
      have hu : s * Z i ω ≤ lam * M := by
        calc s * Z i ω ≤ |s * Z i ω| := le_abs_self _
          _ = |s| * |Z i ω| := abs_mul s (Z i ω)
          _ = lam * |Z i ω| := by rw [hs]
          _ ≤ lam * M := mul_le_mul_of_nonneg_left (hZ_bd i ω) hlam_pos.le
      exact exp_le_bernstein_poly (s * Z i ω) (lam * M) hu (mul_nonneg hlam_pos.le hM.le) hlamM_lt
    have hexp_int : MeasureTheory.Integrable (fun ω => Real.exp (s * Z i ω)) P := by
      refine MeasureTheory.Integrable.of_bound
        (((hZ_meas i).const_mul s).exp).aestronglyMeasurable (Real.exp (lam * M)) ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      calc s * Z i ω ≤ |s * Z i ω| := le_abs_self _
        _ = lam * |Z i ω| := by rw [abs_mul, hs]
        _ ≤ lam * M := mul_le_mul_of_nonneg_left (hZ_bd i ω) hlam_pos.le
    have hrhs_int : MeasureTheory.Integrable
        (fun ω => 1 + s * Z i ω + (s * Z i ω) ^ 2 / (2 * (1 - lam * M / 3))) P := by
      refine ((MeasureTheory.integrable_const (1 : ℝ)).add ((hZ_int i).const_mul s)).add ?_
      have : (fun ω => (s * Z i ω) ^ 2 / (2 * (1 - lam * M / 3))) =
          fun ω => (s ^ 2 / (2 * (1 - lam * M / 3))) * (Z i ω) ^ 2 := by ext ω; ring
      rw [this]
      exact (hZ_sq_int i).const_mul _
    unfold ProbabilityTheory.mgf
    calc ∫ ω, Real.exp (s * Z i ω) ∂P
        ≤ ∫ ω, (1 + s * Z i ω + (s * Z i ω) ^ 2 / (2 * (1 - lam * M / 3))) ∂P :=
          MeasureTheory.integral_mono hexp_int hrhs_int hpt
      _ = 1 + s * (∫ ω, Z i ω ∂P) +
            (s ^ 2 / (2 * (1 - lam * M / 3))) * (∫ ω, (Z i ω) ^ 2 ∂P) := by
          have hrew : (fun ω => 1 + s * Z i ω + (s * Z i ω) ^ 2 / (2 * (1 - lam * M / 3))) =
              fun ω => (1 + s * Z i ω) + (s ^ 2 / (2 * (1 - lam * M / 3))) * (Z i ω) ^ 2 := by
            ext ω; ring
          have hint12 : MeasureTheory.Integrable (fun ω => 1 + s * Z i ω) P :=
            (MeasureTheory.integrable_const (1 : ℝ)).add ((hZ_int i).const_mul s)
          rw [hrew, MeasureTheory.integral_add hint12 ((hZ_sq_int i).const_mul _),
            MeasureTheory.integral_add (MeasureTheory.integrable_const (1 : ℝ)) ((hZ_int i).const_mul s),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
          simp
      _ = 1 + s ^ 2 * ProbabilityTheory.variance (Y i) P / (2 * (1 - lam * M / 3)) := by
          rw [hZ_mean0 i, hZ_sq_eq i]; ring
      _ ≤ Real.exp (s ^ 2 * ProbabilityTheory.variance (Y i) P / (2 * (1 - lam * M / 3))) := by
          linarith [Real.add_one_le_exp (s ^ 2 * ProbabilityTheory.variance (Y i) P / (2 * (1 - lam * M / 3)))]
  have halg_bern : -(lam * t) + lam ^ 2 * V / (2 * (1 - lam * M / 3)) =
      -(t ^ 2) / (2 * (V + M * t / 3)) := by
    have h1 : 1 - lam * M / 3 = V / (V + M * t / 3) := by
      dsimp [lam]; field_simp [hden_pos.ne']; ring
    rw [h1]; dsimp [lam]; field_simp [hden_pos.ne', hV_pos.ne']; ring
  have htail_pos : P.real { ω | t ≤ (∑ i : Fin n, Z i) ω } ≤
      Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by
    have hint_sum : MeasureTheory.Integrable (fun ω => Real.exp (lam * (∑ i : Fin n, Z i) ω)) P := by
      refine hZ_ind.integrable_exp_mul_sum hZ_meas fun i _ => ?_
      refine MeasureTheory.Integrable.of_bound
        (((hZ_meas i).const_mul lam).exp).aestronglyMeasurable (Real.exp (lam * M)) ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      calc lam * Z i ω ≤ lam * |Z i ω| := mul_le_mul_of_nonneg_left (le_abs_self _) hlam_pos.le
        _ ≤ lam * M := mul_le_mul_of_nonneg_left (hZ_bd i ω) hlam_pos.le
    have hch := ProbabilityTheory.measure_ge_le_exp_mul_mgf t hlam_pos.le hint_sum
    rw [hZ_ind.mgf_sum hZ_meas Finset.univ, neg_mul] at hch
    have hprod_le : ∏ i : Fin n, ProbabilityTheory.mgf (Z i) P lam ≤
        Real.exp (lam ^ 2 * V / (2 * (1 - lam * M / 3))) := by
      calc ∏ i : Fin n, ProbabilityTheory.mgf (Z i) P lam
          ≤ ∏ i : Fin n, Real.exp (lam ^ 2 * ProbabilityTheory.variance (Y i) P / (2 * (1 - lam * M / 3))) :=
            finset_prod_le_prod (fun i _ => ProbabilityTheory.mgf_nonneg) fun i _ =>
              hmgf_one lam (abs_of_pos hlam_pos) i
        _ = Real.exp (∑ i : Fin n, lam ^ 2 * ProbabilityTheory.variance (Y i) P / (2 * (1 - lam * M / 3))) := by
            rw [Real.exp_sum]
        _ = Real.exp (lam ^ 2 * V / (2 * (1 - lam * M / 3))) := by
            congr 1; rw [← Finset.sum_div, ← Finset.mul_sum]
    calc P.real { ω | t ≤ (∑ i : Fin n, Z i) ω }
        ≤ Real.exp (-(lam * t)) * ∏ i : Fin n, ProbabilityTheory.mgf (Z i) P lam := hch
      _ ≤ Real.exp (-(lam * t)) * Real.exp (lam ^ 2 * V / (2 * (1 - lam * M / 3))) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ = Real.exp (-(lam * t) + lam ^ 2 * V / (2 * (1 - lam * M / 3))) := (Real.exp_add _ _).symm
      _ = Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by rw [halg_bern]
  have htail_neg : P.real { ω | t ≤ -((∑ i : Fin n, Z i) ω) } ≤
      Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by
    have hneg_eq : { ω | t ≤ -((∑ i : Fin n, Z i) ω) } = { ω | (∑ i : Fin n, Z i) ω ≤ -t } := by
      ext ω; simp [le_neg]
    rw [hneg_eq]
    have hint_sum : MeasureTheory.Integrable (fun ω => Real.exp ((-lam) * (∑ i : Fin n, Z i) ω)) P := by
      refine hZ_ind.integrable_exp_mul_sum hZ_meas fun i _ => ?_
      refine MeasureTheory.Integrable.of_bound
        (((hZ_meas i).const_mul (-lam)).exp).aestronglyMeasurable (Real.exp (lam * M)) ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      calc (-lam) * Z i ω ≤ |(-lam) * Z i ω| := le_abs_self _
        _ = lam * |Z i ω| := by rw [abs_mul, abs_neg, abs_of_pos hlam_pos]
        _ ≤ lam * M := mul_le_mul_of_nonneg_left (hZ_bd i ω) hlam_pos.le
    have hch := ProbabilityTheory.measure_le_le_exp_mul_mgf (-t) (neg_nonpos.mpr hlam_pos.le) hint_sum
    rw [hZ_ind.mgf_sum hZ_meas Finset.univ] at hch
    have hch' : P.real { ω | (∑ i : Fin n, Z i) ω ≤ -t } ≤
        Real.exp (-(lam * t)) * ∏ i : Fin n, ProbabilityTheory.mgf (Z i) P (-lam) := by
      convert hch using 3; ring
    have hprod_le : ∏ i : Fin n, ProbabilityTheory.mgf (Z i) P (-lam) ≤
        Real.exp (lam ^ 2 * V / (2 * (1 - lam * M / 3))) := by
      calc ∏ i : Fin n, ProbabilityTheory.mgf (Z i) P (-lam)
          ≤ ∏ i : Fin n, Real.exp ((-lam) ^ 2 * ProbabilityTheory.variance (Y i) P / (2 * (1 - lam * M / 3))) :=
            finset_prod_le_prod (fun i _ => ProbabilityTheory.mgf_nonneg) fun i _ =>
              hmgf_one (-lam) (by rw [abs_neg, abs_of_pos hlam_pos]) i
        _ = Real.exp (∑ i : Fin n, lam ^ 2 * ProbabilityTheory.variance (Y i) P / (2 * (1 - lam * M / 3))) := by
            simp_rw [neg_sq]; rw [Real.exp_sum]
        _ = Real.exp (lam ^ 2 * V / (2 * (1 - lam * M / 3))) := by
            congr 1; rw [← Finset.sum_div, ← Finset.mul_sum]
    calc P.real { ω | (∑ i : Fin n, Z i) ω ≤ -t }
        ≤ Real.exp (-(lam * t)) * ∏ i : Fin n, ProbabilityTheory.mgf (Z i) P (-lam) := hch'
      _ ≤ Real.exp (-(lam * t)) * Real.exp (lam ^ 2 * V / (2 * (1 - lam * M / 3))) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ = Real.exp (-(lam * t) + lam ^ 2 * V / (2 * (1 - lam * M / 3))) := (Real.exp_add _ _).symm
      _ = Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by rw [halg_bern]
  have hsub : { ω | t ≤ |(∑ i : Fin n, Y i ω) - ∫ ω', (∑ i : Fin n, Y i ω') ∂P| } ⊆
      { ω | t ≤ (∑ i : Fin n, Z i) ω } ∪ { ω | t ≤ -((∑ i : Fin n, Z i) ω) } := by
    intro ω hω
    simp only [Set.mem_setOf_eq, hsum_eq, le_abs] at hω
    exact hω
  calc P.real { ω | t ≤ |(∑ i : Fin n, Y i ω) - ∫ ω', (∑ i : Fin n, Y i ω') ∂P| }
      ≤ P.real ({ ω | t ≤ (∑ i : Fin n, Z i) ω } ∪ { ω | t ≤ -((∑ i : Fin n, Z i) ω) }) :=
        MeasureTheory.measureReal_mono hsub
    _ ≤ P.real { ω | t ≤ (∑ i : Fin n, Z i) ω } + P.real { ω | t ≤ -((∑ i : Fin n, Z i) ω) } :=
        MeasureTheory.measureReal_union_le _ _
    _ ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) +
        Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := add_le_add htail_pos htail_neg
    _ = 2 * Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by ring

/-! ### Finite binomial Bernstein helper for Claims 17, 18, 22, 24 -/

lemma binomProb_weighted_sum_bernstein {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : X → ℝ) (M t : ℝ)
    (hM : 0 < M) (ht : 0 < t) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ M) :
    binomProb p (fun U => t ≤ |(∑ x ∈ U, w x) - p * ∑ x : X, w x|) ≤
      2 * Real.exp (-(t ^ 2) / (2 * (p * (1 - p) * (∑ x : X, (w x) ^ 2) + M * t / 3))) := by
  let V : ℝ := p * (1 - p) * ∑ x : X, (w x) ^ 2
  have hV_nn : 0 ≤ V := mul_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1))
    (Finset.sum_nonneg fun x _ => sq_nonneg (w x))
  have hden_pos : 0 < V + M * t / 3 := by positivity
  let lam : ℝ := t / (V + M * t / 3)
  have hweight_eq : ∀ U : Finset X,
      p ^ U.card * (1 - p) ^ (Fintype.card X - U.card) = subsetWeight (fun _ => p) U := by
    intro U
    unfold subsetWeight
    have hsdiff : (Finset.univ \ U).card = Fintype.card X - U.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ U), Finset.card_univ]
    rw [Finset.prod_const, Finset.prod_const, hsdiff]
  rcases eq_or_lt_of_le hV_nn with hV0_eq | hV_pos
  · have hV0 : V = 0 := hV0_eq.symm
    have hprob0 : binomProb p (fun U => t ≤ |(∑ x ∈ U, w x) - p * ∑ x : X, w x|) = 0 := by
      unfold binomProb
      refine Finset.sum_eq_zero fun U _ => ?_
      split_ifs with hU
      · have hmul0 : p = 0 ∨ 1 - p = 0 ∨ ∑ x : X, (w x) ^ 2 = 0 := by
          dsimp [V] at hV0
          rcases mul_eq_zero.mp hV0 with h1 | h2
          · rcases mul_eq_zero.mp h1 with hp | h1p
            · exact Or.inl hp
            · exact Or.inr (Or.inl h1p)
          · exact Or.inr (Or.inr h2)
        rcases hmul0 with rfl | h1p | hw0
        · by_cases hUe : U = ∅
          · subst hUe; simp at hU; linarith
          · have hc : U.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hUe)
            simp [zero_pow hc]
        · have hp_eq : p = 1 := by linarith
          subst hp_eq
          by_cases hUu : U = Finset.univ
          · subst hUu; simp at hU; linarith
          · have hlt : U.card < Fintype.card X := by
              have hle := Finset.card_le_univ U
              exact lt_of_le_of_ne hle fun heq => hUu (Finset.eq_univ_of_card U heq)
            have hc : Fintype.card X - U.card ≠ 0 := Nat.sub_ne_zero_of_lt hlt
            simp [zero_pow hc]
        · have hwz : ∀ x : X, w x = 0 := fun x =>
            sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (w y))).mp
              hw0 x (Finset.mem_univ x))
          simp [hwz] at hU; linarith
      · rfl
    rw [hprob0]; positivity
  have hlam_pos : 0 < lam := div_pos ht hden_pos
  have hlamM_lt : lam * M < 3 := by
    dsimp [lam]; rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]; linarith
  have hmgf_binom : ∀ s : ℝ,
      ∑ U : Finset X, subsetWeight (fun _ => p) U *
        Real.exp (s * ((∑ x ∈ U, w x) - p * ∑ x : X, w x)) =
      ∏ x : X, (p * Real.exp (s * (1 - p) * w x) + (1 - p) * Real.exp (-(s * p * w x))) := by
    intro s
    have hpow : (Finset.univ : Finset (Finset X)) = (Finset.univ : Finset X).powerset := by
      ext U; simp
    rw [hpow]
    have hrew : ∀ U ∈ (Finset.univ : Finset X).powerset,
        subsetWeight (fun _ => p) U * Real.exp (s * ((∑ x ∈ U, w x) - p * ∑ x : X, w x)) =
        (∏ x ∈ U, (p * Real.exp (s * (1 - p) * w x))) *
        (∏ x ∈ Finset.univ \ U, ((1 - p) * Real.exp (-(s * p * w x)))) := by
      intro U _
      unfold subsetWeight
      have hp1' : ∏ x ∈ U, (p * Real.exp (s * (1 - p) * w x)) =
          (∏ _x ∈ U, p) * Real.exp (∑ x ∈ U, s * (1 - p) * w x) := by
        rw [Finset.prod_mul_distrib, Real.exp_sum]
      have hp2' : ∏ x ∈ Finset.univ \ U, ((1 - p) * Real.exp (-(s * p * w x))) =
          (∏ _x ∈ Finset.univ \ U, (1 - p)) * Real.exp (∑ x ∈ Finset.univ \ U, -(s * p * w x)) := by
        rw [Finset.prod_mul_distrib, Real.exp_sum]
      rw [hp1', hp2']
      have hsplit : ∑ x : X, w x = (∑ x ∈ U, w x) + ∑ x ∈ Finset.univ \ U, w x := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ U)]
      have hexp_eq : s * ((∑ x ∈ U, w x) - p * ∑ x : X, w x) =
          (∑ x ∈ U, s * (1 - p) * w x) + (∑ x ∈ Finset.univ \ U, -(s * p * w x)) := by
        rw [← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, hsplit]; ring
      rw [hexp_eq, Real.exp_add]; ring
    rw [Finset.sum_congr rfl hrew, sum_subsetWeight_over]
  have h1d : ∀ s : ℝ, |s| = lam → ∀ x : X,
      p * Real.exp (s * (1 - p) * w x) + (1 - p) * Real.exp (-(s * p * w x)) ≤
      Real.exp (s ^ 2 * p * (1 - p) * (w x) ^ 2 / (2 * (1 - lam * M / 3))) := by
    intro s hs x
    have h1 : s * (1 - p) * w x ≤ lam * M := by
      calc s * (1 - p) * w x ≤ |s * (1 - p) * w x| := le_abs_self _
        _ = lam * (1 - p) * w x := by
            rw [abs_mul, abs_mul, hs, abs_of_nonneg (sub_nonneg.mpr hp1), abs_of_nonneg (hw x).1]
        _ ≤ lam * 1 * M := by
            have h1p : lam * (1 - p) ≤ lam * 1 := mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
            exact mul_le_mul h1p (hw x).2 (hw x).1 (by positivity)
        _ = lam * M := by ring
    have h2 : -(s * p * w x) ≤ lam * M := by
      calc -(s * p * w x) ≤ |-(s * p * w x)| := le_abs_self _
        _ = lam * p * w x := by
            rw [abs_neg, abs_mul, abs_mul, hs, abs_of_nonneg hp0, abs_of_nonneg (hw x).1]
        _ ≤ lam * 1 * M := by
            have hp_le : lam * p ≤ lam * 1 := mul_le_mul_of_nonneg_left hp1 hlam_pos.le
            exact mul_le_mul hp_le (hw x).2 (hw x).1 (by positivity)
        _ = lam * M := by ring
    have he1 := exp_le_bernstein_poly (s * (1 - p) * w x) (lam * M) h1
      (mul_nonneg hlam_pos.le hM.le) hlamM_lt
    have he2 := exp_le_bernstein_poly (-(s * p * w x)) (lam * M) h2
      (mul_nonneg hlam_pos.le hM.le) hlamM_lt
    have hcomb : p * Real.exp (s * (1 - p) * w x) + (1 - p) * Real.exp (-(s * p * w x)) ≤
        p * (1 + s * (1 - p) * w x + (s * (1 - p) * w x) ^ 2 / (2 * (1 - lam * M / 3))) +
        (1 - p) * (1 + (-(s * p * w x)) + (-(s * p * w x)) ^ 2 / (2 * (1 - lam * M / 3))) :=
      add_le_add (mul_le_mul_of_nonneg_left he1 hp0)
        (mul_le_mul_of_nonneg_left he2 (sub_nonneg.mpr hp1))
    have halg : p * (1 + s * (1 - p) * w x + (s * (1 - p) * w x) ^ 2 / (2 * (1 - lam * M / 3))) +
        (1 - p) * (1 + (-(s * p * w x)) + (-(s * p * w x)) ^ 2 / (2 * (1 - lam * M / 3))) =
        1 + s ^ 2 * p * (1 - p) * (w x) ^ 2 / (2 * (1 - lam * M / 3)) := by
      have hd : 2 * (1 - lam * M / 3) ≠ 0 := by linarith
      field_simp [hd]; ring
    rw [halg] at hcomb
    have hexp1 := Real.add_one_le_exp (s ^ 2 * p * (1 - p) * (w x) ^ 2 / (2 * (1 - lam * M / 3)))
    linarith
  have htail_side : ∀ (sign : ℝ), |sign| = 1 →
      ∑ U ∈ Finset.univ.filter (fun U : Finset X =>
          t ≤ sign * ((∑ x ∈ U, w x) - p * ∑ x : X, w x)),
        subsetWeight (fun _ => p) U ≤
      Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by
    intro sign hsign
    let s := sign * lam
    have hs : |s| = lam := by rw [abs_mul, hsign, one_mul, abs_of_pos hlam_pos]
    have hmarkov : Real.exp (lam * t) *
        ∑ U ∈ Finset.univ.filter (fun U : Finset X =>
            t ≤ sign * ((∑ x ∈ U, w x) - p * ∑ x : X, w x)),
          subsetWeight (fun _ => p) U ≤
        ∑ U : Finset X, subsetWeight (fun _ => p) U *
          Real.exp (s * ((∑ x ∈ U, w x) - p * ∑ x : X, w x)) := by
      rw [Finset.mul_sum]
      calc ∑ U ∈ Finset.univ.filter (fun U : Finset X =>
              t ≤ sign * ((∑ x ∈ U, w x) - p * ∑ x : X, w x)),
            Real.exp (lam * t) * subsetWeight (fun _ => p) U
          ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset X =>
              t ≤ sign * ((∑ x ∈ U, w x) - p * ∑ x : X, w x)),
            subsetWeight (fun _ => p) U *
              Real.exp (s * ((∑ x ∈ U, w x) - p * ∑ x : X, w x)) := by
            refine Finset.sum_le_sum fun U hU => ?_
            have hge := (Finset.mem_filter.mp hU).2
            rw [mul_comm (Real.exp (lam * t))]
            apply mul_le_mul_of_nonneg_left _ (subsetWeight_nonneg (fun _ => ⟨hp0, hp1⟩) U)
            apply Real.exp_le_exp.mpr
            have : s * ((∑ x ∈ U, w x) - p * ∑ x : X, w x) =
                lam * (sign * ((∑ x ∈ U, w x) - p * ∑ x : X, w x)) := by dsimp [s]; ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hge hlam_pos.le
        _ ≤ ∑ U : Finset X, subsetWeight (fun _ => p) U *
              Real.exp (s * ((∑ x ∈ U, w x) - p * ∑ x : X, w x)) :=
            Finset.sum_le_univ_sum_of_nonneg fun U =>
              mul_nonneg (subsetWeight_nonneg (fun _ => ⟨hp0, hp1⟩) U) (Real.exp_pos _).le
    rw [hmgf_binom s] at hmarkov
    have hprod_le : ∏ x : X, (p * Real.exp (s * (1 - p) * w x) + (1 - p) * Real.exp (-(s * p * w x))) ≤
        Real.exp (lam ^ 2 * V / (2 * (1 - lam * M / 3))) := by
      have hs2 : s ^ 2 = lam ^ 2 := by rw [← sq_abs s, hs]
      calc ∏ x : X, (p * Real.exp (s * (1 - p) * w x) + (1 - p) * Real.exp (-(s * p * w x)))
          ≤ ∏ x : X, Real.exp (s ^ 2 * p * (1 - p) * (w x) ^ 2 / (2 * (1 - lam * M / 3))) :=
            finset_prod_le_prod (fun x _ => add_nonneg (mul_nonneg hp0 (Real.exp_pos _).le)
              (mul_nonneg (sub_nonneg.mpr hp1) (Real.exp_pos _).le)) fun x _ => h1d s hs x
        _ = Real.exp (∑ x : X, lam ^ 2 * p * (1 - p) * (w x) ^ 2 / (2 * (1 - lam * M / 3))) := by
            simp_rw [hs2]; rw [Real.exp_sum]
        _ = Real.exp (lam ^ 2 * V / (2 * (1 - lam * M / 3))) := by
            congr 1; dsimp [V]
            rw [← Finset.sum_div, ← Finset.mul_sum]; ring
    have halg : -(lam * t) + lam ^ 2 * V / (2 * (1 - lam * M / 3)) ≤
        -(t ^ 2) / (2 * (V + M * t / 3)) := by
      have h1 : 1 - lam * M / 3 = V / (V + M * t / 3) := by
        dsimp [lam]; field_simp [hden_pos.ne']; ring
      have heq : -(lam * t) + lam ^ 2 * V / (2 * (1 - lam * M / 3)) =
          -(t ^ 2) / (2 * (V + M * t / 3)) := by
        rw [h1]; dsimp [lam]; field_simp [hden_pos.ne', hV_pos.ne']; ring
      exact heq.le
    have hdiv := mul_le_mul_of_nonneg_left (hmarkov.trans hprod_le) (Real.exp_pos (-(lam * t))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hdiv
    exact hdiv.trans (Real.exp_le_exp.mpr halg)
  unfold binomProb
  simp_rw [hweight_eq]
  rw [← Finset.sum_filter]
  let Spos := Finset.univ.filter (fun U : Finset X => t ≤ (1 : ℝ) * ((∑ x ∈ U, w x) - p * ∑ x : X, w x))
  let Sneg := Finset.univ.filter (fun U : Finset X => t ≤ (-1 : ℝ) * ((∑ x ∈ U, w x) - p * ∑ x : X, w x))
  have hsub : Finset.univ.filter (fun U : Finset X => t ≤ |(∑ x ∈ U, w x) - p * ∑ x : X, w x|) ⊆
      Spos ∪ Sneg := by
    intro U hU
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      one_mul, neg_one_mul] at hU ⊢
    exact le_abs.mp hU
  have hunion_le : ∑ U ∈ Spos ∪ Sneg, subsetWeight (fun _ => p) U ≤
      (∑ U ∈ Spos, subsetWeight (fun _ => p) U) + (∑ U ∈ Sneg, subsetWeight (fun _ => p) U) := by
    have h1 := Finset.sum_union_inter (s₁ := Spos) (s₂ := Sneg) (f := subsetWeight (fun _ => p))
    have h2 : 0 ≤ ∑ U ∈ Spos ∩ Sneg, subsetWeight (fun _ => p) U :=
      Finset.sum_nonneg fun U _ => subsetWeight_nonneg (fun _ => ⟨hp0, hp1⟩) U
    linarith
  calc ∑ U ∈ Finset.univ.filter (fun U : Finset X => t ≤ |(∑ x ∈ U, w x) - p * ∑ x : X, w x|),
          subsetWeight (fun _ => p) U
      ≤ ∑ U ∈ Spos ∪ Sneg, subsetWeight (fun _ => p) U :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun U _ _ =>
          subsetWeight_nonneg (fun _ => ⟨hp0, hp1⟩) U
    _ ≤ (∑ U ∈ Spos, subsetWeight (fun _ => p) U) + (∑ U ∈ Sneg, subsetWeight (fun _ => p) U) :=
        hunion_le
    _ ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) +
        Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) :=
        add_le_add (htail_side 1 (by norm_num)) (htail_side (-1) (by norm_num))
    _ = 2 * Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by ring

/-! ### Claim 15: Lemma 5.2 (correlation) -/

def claim_15 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (p C l : ℝ),
    0 < p → p ≤ 1 → 0 < l → l ≤ C →
    ∀ ξ : X → ℝ, (∀ x, 0 ≤ ξ x) → LInfNorm ξ ≤ C →
      binomProb p (fun U => l ≤ |innerProd (assocMeas p U - fun _ => 1) ξ|) ≤
        2 * Real.exp (-(l ^ 2 * p * (Fintype.card X : ℝ)) / (3 * C ^ 2))

theorem prove_claim_15 : claim_15 := by
  intro X _ _ _ p C l hp0 hp1 hl0 hlC ξ hξ0 hξC
  have hC0 : 0 < C := lt_of_lt_of_le hl0 hlC
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hξ_le : ∀ x, ξ x ≤ C := fun x => by
    have h1 := Finset.le_sup' (fun y : X => |ξ y|) (Finset.mem_univ x)
    rw [abs_of_nonneg (hξ0 x)] at h1
    exact h1.trans hξC
  have hevent : ∀ U : Finset X,
      (l ≤ |innerProd (assocMeas p U - fun _ => 1) ξ|) ↔
      (l * (Fintype.card X : ℝ) ≤ |(∑ x ∈ U, p⁻¹ * ξ x) - p * ∑ x : X, p⁻¹ * ξ x|) := by
    intro U
    have hinner : innerProd (assocMeas p U - fun _ => 1) ξ =
        (Fintype.card X : ℝ)⁻¹ * ((∑ x ∈ U, p⁻¹ * ξ x) - p * ∑ x : X, p⁻¹ * ξ x) := by
      unfold innerProd assocMeas
      congr 1
      have h1 : ∑ x : X, (if x ∈ U then p⁻¹ else 0) * ξ x = ∑ x ∈ U, p⁻¹ * ξ x := by
        simp [ite_mul, Finset.sum_ite_mem]
      have h2 : p * ∑ x : X, p⁻¹ * ξ x = ∑ x : X, ξ x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by field_simp [hp0.ne']
      simp only [Pi.sub_apply, sub_mul, one_mul, Finset.sum_sub_distrib, h1, h2]
    rw [hinner, abs_mul, abs_of_pos (inv_pos.mpr hXpos), ← div_eq_inv_mul, le_div_iff₀ hXpos]
  have hprob_eq : binomProb p (fun U => l ≤ |innerProd (assocMeas p U - fun _ => 1) ξ|) =
      binomProb p (fun U => l * (Fintype.card X : ℝ) ≤
        |(∑ x ∈ U, p⁻¹ * ξ x) - p * ∑ x : X, p⁻¹ * ξ x|) := by
    unfold binomProb
    refine Finset.sum_congr rfl fun U _ => by simp only [hevent U]
  rw [hprob_eq]
  have hbern := binomProb_weighted_sum_bernstein p hp0.le hp1 (fun x => p⁻¹ * ξ x)
    (p⁻¹ * C) (l * (Fintype.card X : ℝ)) (by positivity) (by positivity)
    (fun x => ⟨mul_nonneg (inv_nonneg.mpr hp0.le) (hξ0 x),
      mul_le_mul_of_nonneg_left (hξ_le x) (inv_nonneg.mpr hp0.le)⟩)
  refine hbern.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hV_le : p * (1 - p) * ∑ x : X, (p⁻¹ * ξ x) ^ 2 ≤ C ^ 2 * p⁻¹ * (Fintype.card X : ℝ) := by
    have hsum : ∑ x : X, (p⁻¹ * ξ x) ^ 2 ≤ (p⁻¹ * C) ^ 2 * (Fintype.card X : ℝ) := by
      calc ∑ x : X, (p⁻¹ * ξ x) ^ 2 ≤ ∑ _x : X, (p⁻¹ * C) ^ 2 := by
            refine Finset.sum_le_sum fun x _ => ?_
            have := mul_le_mul_of_nonneg_left (hξ_le x) (inv_nonneg.mpr hp0.le)
            nlinarith [mul_nonneg (inv_nonneg.mpr hp0.le) (hξ0 x)]
        _ = (p⁻¹ * C) ^ 2 * (Fintype.card X : ℝ) := by simp [Finset.sum_const, mul_comm]
    have h1mp : 1 - p ≤ 1 := by linarith
    calc p * (1 - p) * ∑ x : X, (p⁻¹ * ξ x) ^ 2
        ≤ p * 1 * ((p⁻¹ * C) ^ 2 * (Fintype.card X : ℝ)) := by
          gcongr
      _ = C ^ 2 * p⁻¹ * (Fintype.card X : ℝ) := by field_simp [hp0.ne']
  have hden_le : 2 * (p * (1 - p) * (∑ x : X, (p⁻¹ * ξ x) ^ 2) +
      p⁻¹ * C * (l * (Fintype.card X : ℝ)) / 3) ≤ 3 * C ^ 2 * p⁻¹ * (Fintype.card X : ℝ) := by
    have hcl : p⁻¹ * C * (l * (Fintype.card X : ℝ)) / 3 ≤ C ^ 2 * p⁻¹ * (Fintype.card X : ℝ) / 3 := by
      have : C * l ≤ C ^ 2 := by nlinarith
      have h1 : p⁻¹ * (Fintype.card X : ℝ) / 3 ≥ 0 := by positivity
      nlinarith
    have hpos_c : 0 ≤ C ^ 2 * p⁻¹ * (Fintype.card X : ℝ) := by positivity
    linarith
  have hd1 : 0 < 2 * (p * (1 - p) * (∑ x : X, (p⁻¹ * ξ x) ^ 2) +
      p⁻¹ * C * (l * (Fintype.card X : ℝ)) / 3) := by positivity
  have hd2 : 0 < 3 * C ^ 2 * p⁻¹ * (Fintype.card X : ℝ) := by positivity
  have heq_rhs : -(l ^ 2 * p * (Fintype.card X : ℝ)) / (3 * C ^ 2) =
      -((l * (Fintype.card X : ℝ)) ^ 2) / (3 * C ^ 2 * p⁻¹ * (Fintype.card X : ℝ)) := by
    field_simp [hp0.ne', hC0.ne', hXpos.ne']
  rw [heq_rhs, div_le_div_iff₀ hd1 hd2]
  nlinarith [sq_nonneg (l * (Fintype.card X : ℝ))]

/-! ### Claim 16: Lemma 5.3 (Chernoff) -/

def claim_16 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (p δ : ℝ),
    0 < p → p ≤ 1 → 0 < δ → δ ≤ 1 / 2 →
    binomProb p (fun U : Finset X => δ * p * (Fintype.card X : ℝ) ≤ |(U.card : ℝ) - p * (Fintype.card X : ℝ)|) ≤
      2 * Real.exp (-(δ ^ 2 * p * (Fintype.card X : ℝ)) / 4)

theorem prove_claim_16 : claim_16 := by
  intro X _ _ p δ hp0 hp1 hδ0 hδ12
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hpos
  · haveI : IsEmpty X := Fintype.card_eq_zero_iff.mp h0
    have hprob_le : binomProb p (fun U : Finset X =>
        δ * p * (Fintype.card X : ℝ) ≤ |(U.card : ℝ) - p * (Fintype.card X : ℝ)|) ≤ 1 := by
      unfold binomProb
      have hle : ∑ U : Finset X, (if δ * p * (Fintype.card X : ℝ) ≤
            |(U.card : ℝ) - p * (Fintype.card X : ℝ)| then
            p ^ U.card * (1 - p) ^ (Fintype.card X - U.card) else 0) ≤
          ∑ U : Finset X, subsetWeight (fun _ => p) U := by
        refine Finset.sum_le_sum fun U _ => ?_
        have hweq : p ^ U.card * (1 - p) ^ (Fintype.card X - U.card) = subsetWeight (fun _ => p) U := by
          unfold subsetWeight
          have hs : (Finset.univ \ U).card = Fintype.card X - U.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ U), Finset.card_univ]
          rw [Finset.prod_const, Finset.prod_const, hs]
        rw [hweq]
        split_ifs
        · exact le_refl _
        · exact subsetWeight_nonneg (fun _ => ⟨hp0.le, hp1⟩) U
      exact hle.trans (sum_subsetWeight_eq_one (fun _ => p)).le
    calc binomProb p (fun U : Finset X =>
            δ * p * (Fintype.card X : ℝ) ≤ |(U.card : ℝ) - p * (Fintype.card X : ℝ)|)
        ≤ 1 := hprob_le
      _ ≤ 2 * Real.exp (-(δ ^ 2 * p * (Fintype.card X : ℝ)) / 4) := by rw [h0]; norm_num
  · have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr hpos
    have hbern := binomProb_weighted_sum_bernstein (X := X) p hp0.le hp1 (fun _ => (1 : ℝ))
      1 (δ * p * (Fintype.card X : ℝ)) zero_lt_one (by positivity) (fun _ => ⟨zero_le_one, le_refl 1⟩)
    have hev : ∀ U : Finset X,
        (δ * p * (Fintype.card X : ℝ) ≤ |(U.card : ℝ) - p * (Fintype.card X : ℝ)|) ↔
        (δ * p * (Fintype.card X : ℝ) ≤ |(∑ _x ∈ U, (1 : ℝ)) - p * ∑ _x : X, (1 : ℝ)|) := by
      intro U; simp
    have hpeq : binomProb p (fun U : Finset X => δ * p * (Fintype.card X : ℝ) ≤ |(U.card : ℝ) - p * (Fintype.card X : ℝ)|) =
        binomProb p (fun U : Finset X => δ * p * (Fintype.card X : ℝ) ≤ |(∑ _x ∈ U, (1 : ℝ)) - p * ∑ _x : X, (1 : ℝ)|) := by
      unfold binomProb; refine Finset.sum_congr rfl fun U _ => by simp only [hev U]
    rw [hpeq]
    refine hbern.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hden_le : 2 * (p * (1 - p) * (∑ _x : X, (1 : ℝ) ^ 2) +
        1 * (δ * p * (Fintype.card X : ℝ)) / 3) ≤ 4 * p * (Fintype.card X : ℝ) := by
      simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul]
      nlinarith [mul_pos hp0 hXpos]
    have hd1 : 0 < 2 * (p * (1 - p) * (∑ _x : X, (1 : ℝ) ^ 2) +
        1 * (δ * p * (Fintype.card X : ℝ)) / 3) := by
      simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul]
      have : 0 ≤ p * (1 - p) * (Fintype.card X : ℝ) :=
        mul_nonneg (mul_nonneg hp0.le (sub_nonneg.mpr hp1)) hXpos.le
      positivity
    have hd2 : 0 < 4 * p * (Fintype.card X : ℝ) := by positivity
    have heq_rhs : -(δ ^ 2 * p * (Fintype.card X : ℝ)) / 4 =
        -((δ * p * (Fintype.card X : ℝ)) ^ 2) / (4 * p * (Fintype.card X : ℝ)) := by
      field_simp [hp0.ne', hXpos.ne']
    rw [heq_rhs, div_le_div_iff₀ hd1 hd2]
    nlinarith [sq_nonneg (δ * p * (Fintype.card X : ℝ))]

/-! ### Claim 17: Lemma 6.1 (convexhull) -/

def claim_17 : Prop :=
  ∀ (X : Type) [Fintype X] (Γ Δ : Set (X → ℝ)),
    IsClosed Γ → IsClosed Δ →
    (∀ φ ∈ Γ, -φ ∈ Γ) → (∀ ψ ∈ Δ, -ψ ∈ Δ) →
    ((∀ ν : X → ℝ,
        (⨆ φ ∈ Γ, ((|innerProd ν φ| : ℝ) : EReal)) ≤ (⨆ ψ ∈ Δ, ((|innerProd ν ψ| : ℝ) : EReal))) ↔
      Γ ⊆ convexHull ℝ Δ)

theorem refute_claim_17 : ¬ claim_17 := by
  intro hmain
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let Γ : Set (Fin 2 → ℝ) := { φ | φ 0 = 0 ∧ (φ 1 = 1 ∨ φ 1 = -1) }
  let Δ : Set (Fin 2 → ℝ) :=
    { ψ | ψ 1 = (ψ 0) ^ 2 / (1 + (ψ 0) ^ 2) ∨ ψ 1 = -((ψ 0) ^ 2 / (1 + (ψ 0) ^ 2)) }
  have hΓcl : IsClosed Γ := by
    have h0 : IsClosed { φ : Fin 2 → ℝ | φ 0 = 0 } := isClosed_eq (continuous_apply 0) continuous_const
    have h1 : IsClosed { φ : Fin 2 → ℝ | φ 1 = 1 } := isClosed_eq (continuous_apply 1) continuous_const
    have h2 : IsClosed { φ : Fin 2 → ℝ | φ 1 = -1 } := isClosed_eq (continuous_apply 1) continuous_const
    exact h0.inter (h1.union h2)
  have hΔcl : IsClosed Δ := by
    have hf : Continuous fun ψ : Fin 2 → ℝ => (ψ 0) ^ 2 / (1 + (ψ 0) ^ 2) :=
      ((continuous_apply 0).pow 2).div (continuous_const.add ((continuous_apply 0).pow 2))
        fun ψ => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))
    have h1 := isClosed_eq (continuous_apply 1) hf
    have h2 := isClosed_eq (continuous_apply 1) hf.neg
    exact h1.union h2
  have hΓsym : ∀ φ ∈ Γ, -φ ∈ Γ := by
    rintro φ ⟨h0, h1 | h1⟩
    · exact ⟨by simp [h0], Or.inr (by simp [h1])⟩
    · exact ⟨by simp [h0], Or.inl (by simp [h1])⟩
  have hΔsym : ∀ ψ ∈ Δ, -ψ ∈ Δ := by
    rintro ψ (h1 | h1)
    · right; show -ψ 1 = -((-ψ 0) ^ 2 / (1 + (-ψ 0) ^ 2)); simp [h1]
    · left; show -ψ 1 = (-ψ 0) ^ 2 / (1 + (-ψ 0) ^ 2); simp [h1]
  have hiff := hmain (Fin 2) Γ Δ hΓcl hΔcl hΓsym hΔsym
  have h1 : ∀ ν : Fin 2 → ℝ,
      (⨆ φ ∈ Γ, ((|innerProd ν φ| : ℝ) : EReal)) ≤ (⨆ ψ ∈ Δ, ((|innerProd ν ψ| : ℝ) : EReal)) := by
    intro ν
    have hinner : ∀ u : Fin 2 → ℝ, innerProd ν u = (ν 0 * u 0 + ν 1 * u 1) / 2 := by
      intro u; simp [innerProd, Fin.sum_univ_two]; ring
    rw [iSup₂_le_iff]
    intro φ hφ
    have hlhs : |innerProd ν φ| = |ν 1| / 2 := by
      rw [hinner, hφ.1, mul_zero, zero_add]
      rcases hφ.2 with h1 | h1
      · rw [h1, mul_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      · rw [h1, mul_neg_one, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hlhs]
    by_cases hν0 : ν 0 = 0
    · by_contra hlt
      have hlt' : (⨆ ψ ∈ Δ, ((|innerProd ν ψ| : ℝ) : EReal)) < ((|ν 1| / 2 : ℝ) : EReal) := lt_of_not_ge hlt
      have hle_b : ∀ x : ℝ, ((|ν 1| / 2 * (x ^ 2 / (1 + x ^ 2)) : ℝ) : EReal) ≤
          (⨆ ψ ∈ Δ, ((|innerProd ν ψ| : ℝ) : EReal)) := by
        intro x
        let ψ : Fin 2 → ℝ := fun i => if i = 0 then x else x ^ 2 / (1 + x ^ 2)
        have hψΔ : ψ ∈ Δ := Or.inl (by simp [ψ, h10])
        have hval : |innerProd ν ψ| = |ν 1| / 2 * (x ^ 2 / (1 + x ^ 2)) := by
          rw [hinner, hν0, zero_mul, zero_add]
          simp only [ψ, h10, ite_false]
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / (1 + x ^ 2))]
          ring
        rw [← hval]
        exact le_iSup₂_of_le ψ hψΔ (le_refl _)
      have hbot : ((0 : ℝ) : EReal) ≤ ⨆ ψ ∈ Δ, ((|innerProd ν ψ| : ℝ) : EReal) := by
        have := hle_b 0
        simpa using this
      have htop : (⨆ ψ ∈ Δ, ((|innerProd ν ψ| : ℝ) : EReal)) ≠ ⊤ := ne_top_of_lt hlt'
      have hne_bot : (⨆ ψ ∈ Δ, ((|innerProd ν ψ| : ℝ) : EReal)) ≠ ⊥ := by
        intro hb; rw [hb] at hbot; exact absurd hbot (by decide)
      let S : ℝ := (⨆ ψ ∈ Δ, ((|innerProd ν ψ| : ℝ) : EReal)).toReal
      have hSeq : (S : EReal) = ⨆ ψ ∈ Δ, ((|innerProd ν ψ| : ℝ) : EReal) :=
        EReal.coe_toReal htop hne_bot
      rw [← hSeq] at hlt'
      have hSlt : S < |ν 1| / 2 := EReal.coe_lt_coe_iff.mp hlt'
      have hν1_pos : 0 < |ν 1| := by
        have hSnn : 0 ≤ S := by
          have : ((0 : ℝ) : EReal) ≤ (S : EReal) := by rwa [hSeq]
          exact EReal.coe_le_coe_iff.mp this
        linarith
      let d : ℝ := |ν 1| / 2 - S
      have hd_pos : 0 < d := by dsimp [d]; linarith
      let x : ℝ := Real.sqrt (|ν 1| / d) + 1
      have hx_pos : 0 < x := by positivity
      have hx2 : |ν 1| / d < x ^ 2 := by
        have hsq : Real.sqrt (|ν 1| / d) ^ 2 = |ν 1| / d :=
          Real.sq_sqrt (div_nonneg hν1_pos.le hd_pos.le)
        have hrt : 0 ≤ Real.sqrt (|ν 1| / d) := Real.sqrt_nonneg _
        dsimp [x]; nlinarith
      have hbd := hle_b x
      rw [← hSeq, EReal.coe_le_coe_iff] at hbd
      have h1x2 : 0 < 1 + x ^ 2 := by positivity
      have hbig : S < |ν 1| / 2 * (x ^ 2 / (1 + x ^ 2)) := by
        have : |ν 1| / 2 * (1 / (1 + x ^ 2)) < d := by
          rw [mul_one_div, div_lt_iff₀ h1x2]
          have : |ν 1| < x ^ 2 * d := (div_lt_iff₀ hd_pos).mp hx2
          nlinarith
        have hdecomp : |ν 1| / 2 * (x ^ 2 / (1 + x ^ 2)) =
            |ν 1| / 2 - |ν 1| / 2 * (1 / (1 + x ^ 2)) := by
          field_simp [h1x2.ne']; ring
        dsimp [d] at *; linarith
      linarith
    · let t : ℝ := (|ν 1| + |ν 1| + 2) / |ν 0|
      let x : ℝ := if 0 ≤ ν 0 then t else -t
      let ψ : Fin 2 → ℝ := fun i => if i = 0 then x else x ^ 2 / (1 + x ^ 2)
      have hψΔ : ψ ∈ Δ := Or.inl (by simp [ψ, h10])
      have hge : |ν 1| / 2 ≤ |innerProd ν ψ| := by
        rw [hinner]
        simp only [ψ, ite_true, h10, ite_false]
        have hν0x : ν 0 * x = |ν 1| + |ν 1| + 2 := by
          dsimp [x, t]
          split_ifs with h0
          · rw [abs_of_nonneg h0]; field_simp [hν0]
          · push_neg at h0; rw [abs_of_neg h0]; field_simp [hν0]
        have hfrac : 0 ≤ x ^ 2 / (1 + x ^ 2) ∧ x ^ 2 / (1 + x ^ 2) ≤ 1 := by
          refine ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
        have hterm2 : -|ν 1| ≤ ν 1 * (x ^ 2 / (1 + x ^ 2)) := by
          nlinarith [neg_abs_le (ν 1), le_abs_self (ν 1)]
        have hpos_val : |ν 1| / 2 ≤ (ν 0 * x + ν 1 * (x ^ 2 / (1 + x ^ 2))) / 2 := by linarith
        exact hpos_val.trans (le_abs_self _)
      exact (EReal.coe_le_coe_iff.mpr hge).trans (le_iSup₂_of_le ψ hψΔ (le_refl _))
  have h2 : Γ ⊆ convexHull ℝ Δ := hiff.mp h1
  let φ₀ : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
  have hφ₀ : φ₀ ∈ Γ := ⟨by simp [φ₀], Or.inl (by simp [φ₀, h10])⟩
  have hmem : φ₀ ∈ convexHull ℝ Δ := h2 hφ₀
  have hcv : Convex ℝ { u : Fin 2 → ℝ | |u 1| < 1 } := by
    intro u hu v hv a b ha hb hab
    change |u 1| < 1 at hu
    change |v 1| < 1 at hv
    show |a * u 1 + b * v 1| < 1
    calc |a * u 1 + b * v 1| ≤ |a * u 1| + |b * v 1| := abs_add_le _ _
      _ = a * |u 1| + b * |v 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * 1 + b * 1 := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · have hb1 : b = 1 := by linarith
            rw [hb1]; linarith
          · rcases eq_or_lt_of_le hb with rfl | hb'
            · have ha1 : a = 1 := by linarith
              rw [ha1]; linarith
            · exact add_lt_add (mul_lt_mul_of_pos_left hu ha') (mul_lt_mul_of_pos_left hv hb')
      _ = 1 := by linarith
  have hΔsub : Δ ⊆ { u : Fin 2 → ℝ | |u 1| < 1 } := by
    rintro u (hu | hu)
    · show |u 1| < 1
      rw [hu, abs_of_nonneg (by positivity : 0 ≤ (u 0) ^ 2 / (1 + (u 0) ^ 2)),
        div_lt_one (by positivity)]
      linarith
    · show |u 1| < 1
      rw [hu, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (u 0) ^ 2 / (1 + (u 0) ^ 2)),
        div_lt_one (by positivity)]
      linarith
  have hlt1 : |φ₀ 1| < 1 := convexHull_min hΔsub hcv hmem
  simp [φ₀, h10] at hlt1

/-! ### Claim 18 & 19: Lemma 6.2 (L1error) and Corollary 6.3 (approxworks) -/

def claim_18 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (p ε R : ℝ),
    0 < p → p ≤ 1 → 0 < ε → 0 < R →
    ∀ H : X → ℝ, (∀ x, 0 ≤ H x) → L1Norm H ≤ ε → LInfNorm H ≤ R →
      1 - 2 * Real.exp (-(ε ^ 2 * p * (Fintype.card X : ℝ)) / (3 * R ^ 2)) ≤
        binomProb p (fun U => ∀ φ ψ : X → ℝ, (∀ x, |φ x - ψ x| ≤ H x) →
          |innerProd (assocMeas p U - fun _ => 1) φ -
           innerProd (assocMeas p U - fun _ => 1) ψ| ≤ 3 * ε)

theorem refute_claim_18 : ¬ claim_18 := by
  intro hmain
  have h := hmain (Fin 1) (1 / 800) 200 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => 1) (fun _ => zero_le_one)
    (by simp [L1Norm]) (by simp [LInfNorm])
  have hbad : ¬ (∀ φ ψ : Fin 1 → ℝ, (∀ x, |φ x - ψ x| ≤ 1) →
      |innerProd (assocMeas (1 / 800) (Finset.univ : Finset (Fin 1)) - fun _ => 1) φ -
       innerProd (assocMeas (1 / 800) (Finset.univ : Finset (Fin 1)) - fun _ => 1) ψ| ≤ 3 * 200) := by
    intro hall
    have h1 := hall (fun _ => 1) (fun _ => 0) (fun _ => by norm_num)
    simp [innerProd, assocMeas] at h1
    norm_num at h1
  have hprob_le : binomProb (1 / 800 : ℝ) (fun U : Finset (Fin 1) =>
      ∀ φ ψ : Fin 1 → ℝ, (∀ x, |φ x - ψ x| ≤ 1) →
        |innerProd (assocMeas (1 / 800) U - fun _ => 1) φ -
         innerProd (assocMeas (1 / 800) U - fun _ => 1) ψ| ≤ 3 * 200) ≤ 799 / 800 := by
    classical
    unfold binomProb
    have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, Finset.univ} := by
      ext U
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : (0 : Fin 1) ∈ U
      · right; ext x; rw [Fin.eq_zero x]; simp [h0]
      · left; ext x; rw [Fin.eq_zero x]; simp [h0]
    rw [huniv, Finset.sum_pair (by decide)]
    rw [if_neg hbad, add_zero]
    split_ifs <;> norm_num
  have hexp_lt : 2 * Real.exp (-((200 : ℝ) ^ 2 * (1 / 800) * (Fintype.card (Fin 1) : ℝ)) / (3 * 1 ^ 2)) < 1 / 800 := by
    have hcard : (Fintype.card (Fin 1) : ℝ) = 1 := by simp
    rw [hcard]
    have h16 : (16 : ℝ) ≤ (200 : ℝ) ^ 2 * (1 / 800) * 1 / (3 * 1 ^ 2) := by norm_num
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he16 : (65536 : ℝ) ≤ Real.exp 16 := by
      have : (2 : ℝ) ^ 16 ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num) he1 16
      rw [← Real.exp_nat_mul] at this
      norm_num at this
      exact this
    have he_big : (65536 : ℝ) ≤ Real.exp ((200 : ℝ) ^ 2 * (1 / 800) * 1 / (3 * 1 ^ 2)) :=
      he16.trans (Real.exp_le_exp.mpr h16)
    have hneg : -((200 : ℝ) ^ 2 * (1 / 800) * 1) / (3 * 1 ^ 2) =
        -((200 : ℝ) ^ 2 * (1 / 800) * 1 / (3 * 1 ^ 2)) := by ring
    rw [hneg, Real.exp_neg]
    have hpos : (0 : ℝ) < Real.exp ((200 : ℝ) ^ 2 * (1 / 800) * 1 / (3 * 1 ^ 2)) := Real.exp_pos _
    have hinv : (Real.exp ((200 : ℝ) ^ 2 * (1 / 800) * 1 / (3 * 1 ^ 2)))⁻¹ ≤ 1 / 65536 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hpos (by norm_num)]
      linarith
    linarith
  linarith

def claim_19 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (p ε R : ℝ),
    0 < p → p ≤ 1 → 0 < ε → 0 < R →
    ∀ H : X → ℝ, (∀ x, 0 ≤ H x) → L1Norm H ≤ ε → LInfNorm H ≤ R →
    ∀ (Γ Δ : Set (X → ℝ)),
      (∀ φ ∈ Γ, ∃ ψ ∈ convexHull ℝ Δ, ∀ x, |φ x - ψ x| ≤ H x) →
      1 - 2 * Real.exp (-(ε ^ 2 * p * (Fintype.card X : ℝ)) / (3 * R ^ 2)) ≤
        binomProb p (fun U =>
          (⨆ φ ∈ Γ, ((|innerProd (assocMeas p U - fun _ => 1) φ| : ℝ) : EReal)) ≤
          (⨆ ψ' ∈ Δ, ((|innerProd (assocMeas p U - fun _ => 1) ψ'| : ℝ) : EReal)) + ((3 * ε : ℝ) : EReal))

theorem refute_claim_19 : ¬ claim_19 := by
  intro hmain
  let H : Fin 1 → ℝ := fun _ => 1
  let z : Fin 1 → ℝ := fun _ => 0
  have h := hmain (Fin 1) (1 / 800) 200 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    H (fun _ => zero_le_one) (by simp [L1Norm, H]) (by simp [LInfNorm, H])
    {H} {z}
    (fun φ hφ => ⟨z, subset_convexHull ℝ _ (by simp), fun x => by
      rw [Set.mem_singleton_iff.mp hφ]; simp [H, z]⟩)
  have hbad : ¬ ((⨆ φ ∈ ({H} : Set (Fin 1 → ℝ)),
        ((|innerProd (assocMeas (1 / 800) (Finset.univ : Finset (Fin 1)) - fun _ => 1) φ| : ℝ) : EReal)) ≤
      (⨆ ψ' ∈ ({z} : Set (Fin 1 → ℝ)),
        ((|innerProd (assocMeas (1 / 800) (Finset.univ : Finset (Fin 1)) - fun _ => 1) ψ'| : ℝ) : EReal)) +
      ((3 * 200 : ℝ) : EReal)) := by
    simp only [iSup_singleton, H, z, innerProd, assocMeas]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    simp [assocMeas]
    norm_num
  have hprob_le : binomProb (1 / 800 : ℝ) (fun U : Finset (Fin 1) =>
      (⨆ φ ∈ ({H} : Set (Fin 1 → ℝ)),
        ((|innerProd (assocMeas (1 / 800) U - fun _ => 1) φ| : ℝ) : EReal)) ≤
      (⨆ ψ' ∈ ({z} : Set (Fin 1 → ℝ)),
        ((|innerProd (assocMeas (1 / 800) U - fun _ => 1) ψ'| : ℝ) : EReal)) +
      ((3 * 200 : ℝ) : EReal)) ≤ 799 / 800 := by
    classical
    unfold binomProb
    have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, Finset.univ} := by
      ext U
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : (0 : Fin 1) ∈ U
      · right; ext x; rw [Fin.eq_zero x]; simp [h0]
      · left; ext x; rw [Fin.eq_zero x]; simp [h0]
    rw [huniv, Finset.sum_pair (by decide), if_neg hbad, add_zero]
    split_ifs <;> norm_num
  have hexp_lt : 2 * Real.exp (-((200 : ℝ) ^ 2 * (1 / 800) * (Fintype.card (Fin 1) : ℝ)) / (3 * 1 ^ 2)) < 1 / 800 := by
    have hcard : (Fintype.card (Fin 1) : ℝ) = 1 := by simp
    rw [hcard]
    have h16 : (16 : ℝ) ≤ (200 : ℝ) ^ 2 * (1 / 800) * 1 / (3 * 1 ^ 2) := by norm_num
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he16 : (65536 : ℝ) ≤ Real.exp 16 := by
      have : (2 : ℝ) ^ 16 ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num) he1 16
      rw [← Real.exp_nat_mul] at this; norm_num at this; exact this
    have he_big : (65536 : ℝ) ≤ Real.exp ((200 : ℝ) ^ 2 * (1 / 800) * 1 / (3 * 1 ^ 2)) :=
      he16.trans (Real.exp_le_exp.mpr h16)
    have hneg : -((200 : ℝ) ^ 2 * (1 / 800) * 1) / (3 * 1 ^ 2) =
        -((200 : ℝ) ^ 2 * (1 / 800) * 1 / (3 * 1 ^ 2)) := by ring
    rw [hneg, Real.exp_neg]
    have hpos : (0 : ℝ) < Real.exp ((200 : ℝ) ^ 2 * (1 / 800) * 1 / (3 * 1 ^ 2)) := Real.exp_pos _
    have hinv : (Real.exp ((200 : ℝ) ^ 2 * (1 / 800) * 1 / (3 * 1 ^ 2)))⁻¹ ≤ 1 / 65536 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hpos (by norm_num)]; linarith
    linarith
  linarith

/-! ### Claim 20: Lemma 6.5 (averagerestrict) -/

def claim_20 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (p q : ℝ),
    0 < q → q ≤ p → p ≤ 1 →
    ∀ (U : Finset X) (f : X → ℝ),
      (∀ x, 0 ≤ f x ∧ f x ≤ assocMeas p U x) →
      ∀ x : X, f x =
        ∑ V ∈ U.powerset,
          (q / p) ^ V.card * (1 - q / p) ^ (U.card - V.card) *
            (if x ∈ V then (p / q) * f x else 0)

theorem prove_claim_20 : claim_20 := by
  intro X _ _ p q hq0 hqp hp1 U f hf x
  have hp0 : 0 < p := lt_of_lt_of_le hq0 hqp
  by_cases hxU : x ∈ U
  · let r : ℝ := q / p
    let T : Finset X := U.erase x
    have hsplit : ∑ V ∈ U.powerset,
        r ^ V.card * (1 - r) ^ (U.card - V.card) * (if x ∈ V then (p / q) * f x else 0) =
        ∑ W ∈ T.powerset,
          r ^ (W.card + 1) * (1 - r) ^ (T.card - W.card) * ((p / q) * f x) := by
      have hfilt : ∑ V ∈ U.powerset,
          r ^ V.card * (1 - r) ^ (U.card - V.card) * (if x ∈ V then (p / q) * f x else 0) =
          ∑ V ∈ U.powerset.filter (fun V => x ∈ V),
            r ^ V.card * (1 - r) ^ (U.card - V.card) * ((p / q) * f x) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun V _ => by split_ifs <;> simp
      rw [hfilt]
      refine Finset.sum_bij (fun V _ => V.erase x) ?_ ?_ ?_ ?_
      · intro V hV
        rw [Finset.mem_powerset]
        exact Finset.erase_subset_erase x (Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1)
      · intro V₁ hV₁ V₂ hV₂ heq
        have hx₁ : x ∈ V₁ := (Finset.mem_filter.mp hV₁).2
        have hx₂ : x ∈ V₂ := (Finset.mem_filter.mp hV₂).2
        rw [← Finset.insert_erase hx₁, ← Finset.insert_erase hx₂, heq]
      · intro W hW
        have hWT : W ⊆ T := Finset.mem_powerset.mp hW
        have hxW : x ∉ W := fun h => (Finset.notMem_erase x U) (hWT h)
        refine ⟨insert x W, ?_, Finset.erase_insert hxW⟩
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.insert_subset hxU (hWT.trans (Finset.erase_subset x U)), Finset.mem_insert_self x W⟩
      · intro V hV
        have hxV : x ∈ V := (Finset.mem_filter.mp hV).2
        have hVcard : V.card = (V.erase x).card + 1 := (Finset.card_erase_add_one hxV).symm
        have hUcard : U.card = T.card + 1 := (Finset.card_erase_add_one hxU).symm
        rw [hVcard, hUcard, Nat.add_sub_add_right]
    rw [hsplit]
    have hsum1 : ∑ W ∈ T.powerset, r ^ W.card * (1 - r) ^ (T.card - W.card) = 1 := by
      have hrew : ∀ W ∈ T.powerset,
          r ^ W.card * (1 - r) ^ (T.card - W.card) =
          (∏ _y ∈ W, r) * (∏ _y ∈ T \ W, (1 - r)) := by
        intro W hW
        have hs : (T \ W).card = T.card - W.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hW)]
        simp [Finset.prod_const, hs]
      rw [Finset.sum_congr rfl hrew, sum_subsetWeight_over]
      simp
    have hfac : ∑ W ∈ T.powerset,
        r ^ (W.card + 1) * (1 - r) ^ (T.card - W.card) * ((p / q) * f x) =
        (r * (p / q) * f x) * ∑ W ∈ T.powerset, r ^ W.card * (1 - r) ^ (T.card - W.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W _ => by rw [pow_succ]; ring
    rw [hfac, hsum1, mul_one]
    dsimp [r]; field_simp [hp0.ne', hq0.ne']
  · have hfx : f x = 0 := by
      have h1 := (hf x).1
      have h2 := (hf x).2
      simp only [assocMeas, if_neg hxU] at h2
      linarith
    rw [hfx]
    symm
    refine Finset.sum_eq_zero fun V hV => ?_
    have hxV : x ∉ V := fun h => hxU (Finset.mem_powerset.mp hV h)
    simp [hxV]

/-! ### Claim 21: Lemma 6.6 (easyconvex) -/

def claim_21 : Prop :=
  ∀ (m : ℕ) (X Ω : Type) [Fintype X] [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (f : Fin m → X → ℝ) (g : Fin m → Ω → X → ℝ),
    (∀ i x, Measurable (fun ω => g i ω x)) →
    (∀ i x, MeasureTheory.Integrable (fun ω => g i ω x) P) →
    (∀ i x, f i x = ∫ ω, g i ω x ∂P) →
    ∀ (κ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m => X → ℝ) ℝ),
      κ f = ∫ ω, κ (fun i => g i ω) ∂P

theorem refute_claim_21 : ¬ claim_21 := by
  intro hmain
  letI : MeasurableSpace Bool := ⊤
  let P : MeasureTheory.Measure Bool :=
    ((2 : ENNReal)⁻¹ • MeasureTheory.Measure.dirac true) +
    ((2 : ENNReal)⁻¹ • MeasureTheory.Measure.dirac false)
  haveI : MeasureTheory.IsProbabilityMeasure P := ⟨by
    simp [P, ENNReal.inv_two_add_inv_two]⟩
  let g : Fin 2 → Bool → Fin 1 → ℝ := fun _ b _ => if b then 1 else -1
  let f : Fin 2 → Fin 1 → ℝ := fun _ _ => 0
  let κ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => Fin 1 → ℝ) ℝ :=
    { toFun := fun h => h 0 0 * h 1 0
      map_update_add' := fun h i x y => by
        fin_cases i <;> simp [Function.update] <;> ring
      map_update_smul' := fun h i c x => by
        fin_cases i <;> simp [Function.update] <;> ring }
  have hint : ∀ h : Bool → ℝ, ∫ b, h b ∂P = (h true + h false) / 2 := by
    intro h
    haveI : MeasureTheory.IsFiniteMeasure ((2 : ENNReal)⁻¹ • MeasureTheory.Measure.dirac true) :=
      ⟨by simp⟩
    haveI : MeasureTheory.IsFiniteMeasure ((2 : ENNReal)⁻¹ • MeasureTheory.Measure.dirac false) :=
      ⟨by simp⟩
    have hfin : MeasureTheory.Integrable h ((2 : ENNReal)⁻¹ • MeasureTheory.Measure.dirac true) :=
      MeasureTheory.Integrable.of_finite
    have hfin2 : MeasureTheory.Integrable h ((2 : ENNReal)⁻¹ • MeasureTheory.Measure.dirac false) :=
      MeasureTheory.Integrable.of_finite
    dsimp only [P]
    rw [MeasureTheory.integral_add_measure hfin hfin2,
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
    simp [ENNReal.toReal_inv]
    ring
  have h := hmain 2 (Fin 1) Bool P f g
    (fun _ _ => measurable_of_finite _)
    (fun _ _ => MeasureTheory.Integrable.of_finite)
    (fun i x => by rw [hint]; simp [f, g]) κ
  rw [hint] at h
  simp [κ, f, g] at h

/-! ### Claim 22: Lemma 8.1 (meaniflarge) -/

def claim_22 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (K : Type) [Fintype K] (p α : ℝ),
    0 ≤ p → p ≤ 1 → 0 < α → α ≤ 1 →
    ∀ (C : K → ℝ) (V : K → Ω → ℝ),
      (∀ y, 0 < C y ∧ C y ≤ α) →
      ProbabilityTheory.iIndepFun V P →
      (∀ y, Measurable (V y)) →
      (∀ y ω, V y ω = C y ∨ V y ω = 0) →
      (∀ y, P.real { ω | V y ω = C y } = p) →
      (∫ ω, (∑ y : K, V y ω) ∂P) ≤ 3 / 2 →
      (∫ ω, max ((∑ y : K, V y ω) - 2) 0 ∂P) ≤ 14 * α * Real.exp (-(1 / (14 * α)))

theorem prove_claim_22 : claim_22 := by
  intro Ω _ P _ K _ p α hp0 hp1 hα0 hα1 C V hC hind hmeas hval hprob hES
  let e : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
  let Y : Fin (Fintype.card K) → Ω → ℝ := fun i => V (e i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i => hmeas (e i)
  have hY_ind : ProbabilityTheory.iIndepFun Y P := hind.precomp e.injective
  have hY_bd : ∀ i ω, 0 ≤ Y i ω ∧ Y i ω ≤ α := by
    intro i ω
    rcases hval (e i) ω with h | h
    · rw [show Y i ω = C (e i) from h]; exact ⟨(hC (e i)).1.le, (hC (e i)).2⟩
    · rw [show Y i ω = 0 from h]; exact ⟨le_refl 0, hα0.le⟩
  have hS_eq : ∀ ω, ∑ y : K, V y ω = ∑ i : Fin (Fintype.card K), Y i ω := fun ω =>
    (Equiv.sum_comp e (fun y => V y ω)).symm
  let S : Ω → ℝ := fun ω => ∑ y : K, V y ω
  let T : Ω → ℝ := fun ω => max (S ω - 2) 0
  have hS_meas : Measurable S := Finset.measurable_sum Finset.univ fun y _ => hmeas y
  have hT_meas : Measurable T := (hS_meas.sub measurable_const).max measurable_const
  let B : ℝ := (Fintype.card K : ℝ) * α + 1
  have hB_pos : 0 < B := by positivity
  have hS_bd : ∀ ω, 0 ≤ S ω ∧ S ω ≤ (Fintype.card K : ℝ) * α := by
    intro ω
    dsimp only [S]
    rw [hS_eq ω]
    constructor
    · exact Finset.sum_nonneg fun i _ => (hY_bd i ω).1
    · calc ∑ i : Fin (Fintype.card K), Y i ω
          ≤ ∑ _i : Fin (Fintype.card K), α := Finset.sum_le_sum fun i _ => (hY_bd i ω).2
        _ = (Fintype.card K : ℝ) * α := by simp [Finset.sum_const]
  have hT_bd : ∀ ω, 0 ≤ T ω ∧ T ω ≤ B := fun ω =>
    ⟨le_max_right _ _, max_le (by linarith [(hS_bd ω).2]) hB_pos.le⟩
  have hY_int : ∀ i, MeasureTheory.Integrable (Y i) P := fun i =>
    MeasureTheory.Integrable.of_bound (hY_meas i).aestronglyMeasurable α
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hY_bd i ω).1]; exact (hY_bd i ω).2)
  have hY_sq_int : ∀ i, MeasureTheory.Integrable (fun ω => (Y i ω) ^ 2) P := fun i =>
    MeasureTheory.Integrable.of_bound ((hY_meas i).pow_const 2).aestronglyMeasurable (α ^ 2)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [(hY_bd i ω).1, (hY_bd i ω).2])
  have hvar_sum : ∑ i : Fin (Fintype.card K), ProbabilityTheory.variance (Y i) P ≤ 3 * α / 2 := by
    have hvar_le : ∀ i, ProbabilityTheory.variance (Y i) P ≤ α * ∫ ω, Y i ω ∂P := by
      intro i
      have hvar_eq := ProbabilityTheory.variance_eq_sub
        (MeasureTheory.MemLp.of_bound (μ := P) (hY_meas i).aestronglyMeasurable α
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hY_bd i ω).1]; exact (hY_bd i ω).2))
      have h1 : ∫ ω, (Y i ω) ^ 2 ∂P ≤ ∫ ω, α * Y i ω ∂P :=
        MeasureTheory.integral_mono (hY_sq_int i) ((hY_int i).const_mul α) fun ω => by
          nlinarith [(hY_bd i ω).1, (hY_bd i ω).2]
      rw [MeasureTheory.integral_const_mul] at h1
      have hsq : 0 ≤ (∫ ω, Y i ω ∂P) ^ 2 := sq_nonneg _
      have : ProbabilityTheory.variance (Y i) P = (∫ ω, (Y i ω) ^ 2 ∂P) - (∫ ω, Y i ω ∂P) ^ 2 := hvar_eq
      linarith
    have hsum_int : ∑ i : Fin (Fintype.card K), ∫ ω, Y i ω ∂P = ∫ ω, S ω ∂P := by
      have hgen : ∀ s : Finset (Fin (Fintype.card K)),
          ∫ ω, (∑ i ∈ s, Y i ω) ∂P = ∑ i ∈ s, ∫ ω, Y i ω ∂P := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have hs_int : MeasureTheory.Integrable (fun ω => ∑ i ∈ s, Y i ω) P := by
            clear ha ih
            induction s using Finset.induction_on with
            | empty => simpa using MeasureTheory.integrable_zero Ω ℝ P
            | insert b t hb iht =>
              have hfun : (fun ω => ∑ i ∈ insert b t, Y i ω) = fun ω => Y b ω + ∑ i ∈ t, Y i ω := by
                ext ω; exact Finset.sum_insert hb
              rw [hfun]; exact (hY_int b).add iht
          have hfun : (fun ω => ∑ i ∈ insert a s, Y i ω) = fun ω => Y a ω + ∑ i ∈ s, Y i ω := by
            ext ω; exact Finset.sum_insert ha
          rw [hfun, MeasureTheory.integral_add (hY_int a) hs_int, ih, Finset.sum_insert ha]
      rw [← hgen Finset.univ]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => (hS_eq ω).symm)
    calc ∑ i : Fin (Fintype.card K), ProbabilityTheory.variance (Y i) P
        ≤ ∑ i : Fin (Fintype.card K), α * ∫ ω, Y i ω ∂P := Finset.sum_le_sum fun i _ => hvar_le i
      _ = α * ∑ i : Fin (Fintype.card K), ∫ ω, Y i ω ∂P := (Finset.mul_sum _ _ _).symm
      _ = α * ∫ ω, S ω ∂P := by rw [hsum_int]
      _ ≤ α * (3 / 2) := mul_le_mul_of_nonneg_left hES hα0.le
      _ = 3 * α / 2 := by ring
  have htail : ∀ t : ℝ, 0 < t →
      P.real { ω | t ≤ T ω } ≤ 2 * Real.exp (-(t + 1 / 2) / (7 * α)) := by
    intro t ht
    have hsub : { ω | t ≤ T ω } ⊆
        { ω | t + 1 / 2 ≤ |(∑ i : Fin (Fintype.card K), Y i ω) -
          ∫ ω', (∑ i : Fin (Fintype.card K), Y i ω') ∂P| } := by
      intro ω hω
      simp only [Set.mem_setOf_eq, T] at hω ⊢
      have hSge : 2 + t ≤ S ω := by
        rcases le_max_iff.mp hω with h | h
        · linarith
        · linarith
      have hES' : ∫ ω', (∑ i : Fin (Fintype.card K), Y i ω') ∂P ≤ 3 / 2 := by
        have : (fun ω' => ∑ i : Fin (Fintype.card K), Y i ω') = S := funext fun ω' => (hS_eq ω').symm
        rw [this]; exact hES
      have hdiff : t + 1 / 2 ≤ (∑ i : Fin (Fintype.card K), Y i ω) -
          ∫ ω', (∑ i : Fin (Fintype.card K), Y i ω') ∂P := by
        rw [← hS_eq ω]; linarith
      exact hdiff.trans (le_abs_self _)
    have hbern := prove_claim_14 Ω P (Fintype.card K) α (t + 1 / 2) hα0 (by linarith) Y hY_ind hY_meas hY_bd
    have hm_le := MeasureTheory.measureReal_mono (μ := P) hsub
    refine (hm_le.trans hbern).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    let s : ℝ := t + 1 / 2
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hs_half : 1 / 2 ≤ s := by dsimp [s]; linarith
    have hV_nn : 0 ≤ ∑ i : Fin (Fintype.card K), ProbabilityTheory.variance (Y i) P :=
      Finset.sum_nonneg fun i _ => ProbabilityTheory.variance_nonneg (Y i) P
    have hd1 : 0 < 2 * ((∑ i : Fin (Fintype.card K), ProbabilityTheory.variance (Y i) P) + α * s / 3) := by
      positivity
    have hd2 : 0 < 7 * α := by positivity
    change -(s ^ 2) / (2 * ((∑ i : Fin (Fintype.card K), ProbabilityTheory.variance (Y i) P) + α * s / 3)) ≤
      -s / (7 * α)
    rw [div_le_div_iff₀ hd1 hd2]
    have hden : 2 * ((∑ i : Fin (Fintype.card K), ProbabilityTheory.variance (Y i) P) + α * s / 3) ≤
        7 * α * s := by
      nlinarith
    nlinarith [mul_pos hs_pos hα0]
  have hlayer : ∫ ω, T ω ∂P = ∫ t in Set.Ioc (0 : ℝ) B, P.real { ω | t ≤ T ω } := by
    let μB : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) B)
    haveI : MeasureTheory.IsFiniteMeasure μB := ⟨by simp [μB]⟩
    have hmeas_ind : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ) => if t ≤ T ω then (1 : ℝ) else 0) := by
      have hset : MeasurableSet { p : Ω × ℝ | p.2 ≤ T p.1 } :=
        measurableSet_le measurable_snd (hT_meas.comp measurable_fst)
      exact measurable_const.ite hset measurable_const
    have hint_prod : MeasureTheory.Integrable
        (Function.uncurry fun (ω : Ω) (t : ℝ) => if t ≤ T ω then (1 : ℝ) else 0) (P.prod μB) := by
      refine MeasureTheory.Integrable.of_bound hmeas_ind.aestronglyMeasurable 1 ?_
      filter_upwards with ⟨ω, t⟩
      simp only [Function.uncurry, Real.norm_eq_abs]
      split_ifs <;> norm_num
    have hswap := MeasureTheory.integral_integral_swap hint_prod
    have hlhs : ∫ ω, (∫ t, (if t ≤ T ω then (1 : ℝ) else 0) ∂μB) ∂P = ∫ ω, T ω ∂P := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      dsimp only
      have h1 : ∫ t, (if t ≤ T ω then (1 : ℝ) else 0) ∂μB =
          ∫ t in (0 : ℝ)..B, (if t ≤ T ω then (1 : ℝ) else 0) := by
        rw [intervalIntegral.integral_of_le hB_pos.le]
      rw [h1]
      have hsplit : (∫ t in (0 : ℝ)..B, (if t ≤ T ω then (1 : ℝ) else 0)) =
          (∫ t in (0 : ℝ)..T ω, (if t ≤ T ω then (1 : ℝ) else 0)) +
          (∫ t in T ω..B, (if t ≤ T ω then (1 : ℝ) else 0)) := by
        have hint1 : IntervalIntegrable (fun t => if t ≤ T ω then (1 : ℝ) else 0)
            MeasureTheory.volume 0 (T ω) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hT_bd ω).1]
          refine MeasureTheory.IntegrableOn.of_bound (by simp)
            (measurable_const.ite (measurableSet_le measurable_id measurable_const) measurable_const).aestronglyMeasurable 1 ?_
          filter_upwards with t; simp only [Real.norm_eq_abs]; split_ifs <;> norm_num
        have hint2 : IntervalIntegrable (fun t => if t ≤ T ω then (1 : ℝ) else 0)
            MeasureTheory.volume (T ω) B := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hT_bd ω).2]
          refine MeasureTheory.IntegrableOn.of_bound (by simp)
            (measurable_const.ite (measurableSet_le measurable_id measurable_const) measurable_const).aestronglyMeasurable 1 ?_
          filter_upwards with t; simp only [Real.norm_eq_abs]; split_ifs <;> norm_num
        exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      rw [hsplit]
      have ha : ∫ t in (0 : ℝ)..T ω, (if t ≤ T ω then (1 : ℝ) else 0) = T ω := by
        rw [intervalIntegral.integral_of_le (hT_bd ω).1]
        have hcongr : ∫ t in Set.Ioc (0 : ℝ) (T ω), (if t ≤ T ω then (1 : ℝ) else 0) =
            ∫ _t in Set.Ioc (0 : ℝ) (T ω), (1 : ℝ) :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => if_pos ht.2
        rw [hcongr]
        simp [Real.volume_Ioc, (hT_bd ω).1]
      have hb : ∫ t in T ω..B, (if t ≤ T ω then (1 : ℝ) else 0) = 0 := by
        rw [intervalIntegral.integral_of_le (hT_bd ω).2]
        have hcongr : ∫ t in Set.Ioc (T ω) B, (if t ≤ T ω then (1 : ℝ) else 0) =
            ∫ _t in Set.Ioc (T ω) B, (0 : ℝ) :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => if_neg (not_le.mpr ht.1)
        rw [hcongr]; simp
      rw [ha, hb, add_zero]
    have hrhs : ∫ t, (∫ ω, (if t ≤ T ω then (1 : ℝ) else 0) ∂P) ∂μB =
        ∫ t in Set.Ioc (0 : ℝ) B, P.real { ω | t ≤ T ω } := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      have hset : MeasurableSet { ω | t ≤ T ω } := measurableSet_le measurable_const hT_meas
      have hind_eq : (fun ω => if t ≤ T ω then (1 : ℝ) else 0) =
          Set.indicator { ω | t ≤ T ω } (fun _ => (1 : ℝ)) := by
        ext ω; simp [Set.indicator]
      rw [hind_eq, MeasureTheory.integral_indicator_const _ hset]
      simp [MeasureTheory.measureReal_def]
    rw [← hlhs, hswap, hrhs]
  rw [hlayer]
  have hint_lhs : MeasureTheory.IntegrableOn (fun t : ℝ => P.real { ω | t ≤ T ω }) (Set.Ioc 0 B) := by
    have hmeas_t : Measurable (fun t : ℝ => P.real { ω | t ≤ T ω }) := by
      have : Antitone (fun t : ℝ => P.real { ω | t ≤ T ω }) := fun t₁ t₂ h =>
        MeasureTheory.measureReal_mono fun ω hω => h.trans hω
      exact this.measurable
    refine MeasureTheory.IntegrableOn.of_bound (by simp) hmeas_t.aestronglyMeasurable 1 ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg MeasureTheory.measureReal_nonneg]
    exact MeasureTheory.measureReal_le_one
  have hcont_rhs : Continuous fun t : ℝ => 2 * Real.exp (-(t + 1 / 2) / (7 * α)) := by fun_prop
  have hint_rhs : MeasureTheory.IntegrableOn
      (fun t : ℝ => 2 * Real.exp (-(t + 1 / 2) / (7 * α))) (Set.Ioc 0 B) :=
    hcont_rhs.integrableOn_Ioc
  calc ∫ t in Set.Ioc (0 : ℝ) B, P.real { ω | t ≤ T ω }
      ≤ ∫ t in Set.Ioc (0 : ℝ) B, 2 * Real.exp (-(t + 1 / 2) / (7 * α)) :=
        MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun t ht => htail t ht.1
    _ = ∫ t in (0 : ℝ)..B, 2 * Real.exp (-(t + 1 / 2) / (7 * α)) :=
        (intervalIntegral.integral_of_le hB_pos.le).symm
    _ = (-14 * α * Real.exp (-(B + 1 / 2) / (7 * α))) -
          (-14 * α * Real.exp (-(0 + 1 / 2) / (7 * α))) := by
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ => -14 * α * Real.exp (-(t + 1 / 2) / (7 * α)))
          (fun t _ => by
            have h1 : HasDerivAt (fun t : ℝ => -(t + 1 / 2) / (7 * α)) (-(1 / (7 * α))) t := by
              have ha := ((hasDerivAt_id t).add_const (1 / 2 : ℝ)).neg.div_const (7 * α)
              exact ha.congr_deriv (by field_simp [hα0.ne'])
            have h2 := (h1.exp).const_mul (-14 * α)
            exact h2.congr_deriv (by field_simp [hα0.ne']; ring))
          (hcont_rhs.intervalIntegrable 0 B)
    _ ≤ 14 * α * Real.exp (-(1 / (14 * α))) := by
        have h0 : -(0 + 1 / 2) / (7 * α) = -(1 / (14 * α)) := by field_simp [hα0.ne']; ring
        rw [h0]
        have hnn : 0 ≤ 14 * α * Real.exp (-(B + 1 / 2) / (7 * α)) := by positivity
        linarith

/-! ### Claim 23: Corollary 10.15 (densetriangleremoval) -/

def claim_23 : Prop :=
  ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ((G.cliqueFinset 3).card : ℝ) ≤ c * (Fintype.card V : ℝ) ^ 3 →
      ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
        G' ≤ G ∧
        ((G.edgeFinset \ G'.edgeFinset).card : ℝ) ≤ a * (Fintype.card V : ℝ) ^ 2 ∧
        G'.CliqueFree 3

theorem prove_claim_23 : claim_23 := by
  intro a ha
  refine ⟨SimpleGraph.triangleRemovalBound a / 2,
    half_pos (SimpleGraph.triangleRemovalBound_pos ha), ?_⟩
  intro V _ _ G _ htri
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · haveI : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    refine ⟨G, inferInstance, le_refl G, ?_, ?_⟩
    · simp [h0]
    · intro s hs
      obtain ⟨v, _⟩ := Finset.card_pos.mp (by rw [hs.2]; norm_num)
      exact isEmptyElim v
  · have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hpos
    have hlt : ((G.cliqueFinset 3).card : ℝ) <
        SimpleGraph.triangleRemovalBound a * (Fintype.card V : ℝ) ^ 3 := by
      have hbound : 0 < SimpleGraph.triangleRemovalBound a := SimpleGraph.triangleRemovalBound_pos ha
      have hstrict : SimpleGraph.triangleRemovalBound a / 2 * (Fintype.card V : ℝ) ^ 3 <
          SimpleGraph.triangleRemovalBound a * (Fintype.card V : ℝ) ^ 3 := by
        nlinarith [pow_pos hVpos 3]
      exact lt_of_le_of_lt htri hstrict
    obtain ⟨G', hle, instG', hedge, hcf⟩ := SimpleGraph.triangle_removal hlt
    refine ⟨G', instG', hle, ?_, hcf⟩
    have hsub : G'.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hle
    have hcard : ((G.edgeFinset \ G'.edgeFinset).card : ℝ) =
        (G.edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    rw [hcard]
    have hcast : ((Fintype.card V ^ 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) ^ 2 := by push_cast; rfl
    rw [hcast] at hedge
    exact hedge.le


/-! ### Additional helper definitions for Sections 2, 7, 8, and 10 -/

def HasTwoDegFreedom {X : Type*} {k : ℕ} (S : Finset (Fin k → X)) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, ∀ i j : Fin k, i ≠ j → s i = t i → s j = t j → s = t

noncomputable def multiBinomWeight {X : Type*} [Fintype X] {m : ℕ} (p : ℝ)
    (U : Fin m → Finset X) : ℝ :=
  ∏ i : Fin m, p ^ (U i).card * (1 - p) ^ (Fintype.card X - (U i).card)

noncomputable def multiBinomProb {X : Type*} [Fintype X] {m : ℕ} (p : ℝ)
    (E : (Fin m → Finset X) → Prop) : ℝ :=
  open Classical in
  ∑ U : Fin m → Finset X, if E U then multiBinomWeight p U else 0

noncomputable def binomExpect {X : Type*} [Fintype X] (p : ℝ) (f : Finset X → ℝ) : ℝ :=
  ∑ U : Finset X, p ^ U.card * (1 - p) ^ (Fintype.card X - U.card) * f U

def S_1_k {X : Type*} [DecidableEq X] {k : ℕ} (S : Finset (Fin k → X)) (hk : 2 ≤ k)
    (x y : X) : Finset (Fin k → X) :=
  S_j S ⟨0, by omega⟩ x ∩ S_j S ⟨k - 1, by omega⟩ y

def K_set {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ} (S : Finset (Fin k → X))
    (hk : 2 ≤ k) (x : X) : Finset X :=
  Finset.univ.filter (fun y : X => (S_1_k S hk x y).Nonempty)

noncomputable def W_fn {X : Type*} [DecidableEq X] {k : ℕ} (S : Finset (Fin k → X))
    (hk : 2 ≤ k) (μ : Fin k → X → ℝ) (x y : X) : ℝ :=
  avg (S_1_k S hk x y)
    (fun s => ∏ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨k - 1, by omega⟩, μ i (s i))

def IsStrictlyRBalanced (r v k : ℕ) (edges : Fin k → Finset (Fin v)) : Prop :=
  1 ≤ r ∧ r < v ∧ 2 ≤ k ∧
  (∀ i, (edges i).card = r) ∧
  Function.Injective edges ∧
  ∀ (V' : Finset (Fin v)) (E' : Finset (Fin k)),
    r < V'.card →
    (∀ i ∈ E', edges i ⊆ V') →
    (V' ≠ Finset.univ ∨ E' ≠ Finset.univ) →
    ((E'.card : ℝ) - 1) / ((V'.card : ℝ) - (r : ℝ)) <
      ((k : ℝ) - 1) / ((v : ℝ) - (r : ℝ))

noncomputable def mR (r v k : ℕ) : ℝ := ((k : ℝ) - 1) / ((v : ℝ) - (r : ℝ))

noncomputable def labelledHypergraphCopies (r n v k : ℕ) (edges : Fin k → Finset (Fin v))
    (hedges : ∀ i, (edges i).card = r) :
    Finset (Fin k → { e : Finset (Fin n) // e.card = r }) :=
  Finset.univ.image (fun φ : Fin v ↪ Fin n =>
    fun i : Fin k => ⟨(edges i).map φ, by rw [Finset.card_map, hedges i]⟩)

def edgesBetween {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∃ u ∈ A, ∃ v ∈ B, e = s(u, v))

noncomputable def hyperEdgesIn {n k m : ℕ} (H : Finset (Finset (Fin n)))
    (J : Fin m → Finset (Finset (Fin n))) (t : Fin k → Fin m) : Finset (Finset (Fin n)) :=
  open Classical in
  H.filter (fun A => ∃ (f : Fin k ↪ Fin n),
    Finset.univ.image f = A ∧ ∀ i : Fin k, A.erase (f i) ∈ J (t i))

/-! ### Claim 24: Theorem 2.2 (FuncSzem) -/

def claim_24 : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ (k : ℕ), 0 < k → ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (hn : 0 < n),
      letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
      ∀ (g : ZMod n → ℝ),
        (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
        δ ≤ avg (Finset.univ : Finset (ZMod n)) g →
        c ≤ avg (Finset.univ : Finset (ZMod n × ZMod n))
          (fun p => ∏ j : Fin k, g (p.1 + (j.val : ZMod n) * p.2))

/-! ### Claim 25: Lemma 7.2 (LInfInd) -/

def claim_25 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (k : ℕ) (S : Finset (Fin k → X)),
    IsHomogeneous S →
    HasTwoDegFreedom S →
    ∀ (p : ℝ), 0 < p → p ≤ 1 →
    ∀ (j : Fin k) (L : Finset (Fin k)),
      j ∉ L → L.card + 1 < k →
    ∀ (x : X),
      1 - 2 * Real.exp (-(p ^ L.card * ((S_j S j x).card : ℝ) / 16)) ≤
        multiBinomProb (m := k) p (fun U =>
          conv S j (fun i => if i ∈ L then assocMeas p (U i) else fun _ => 1) x ≤ 3 / 2)

lemma subsetWeight_const_eq {X : Type*} [Fintype X] [DecidableEq X] (p : ℝ) (U : Finset X) :
    p ^ U.card * (1 - p) ^ (Fintype.card X - U.card) = subsetWeight (fun _ => p) U := by
  unfold subsetWeight
  have hs : (Finset.univ \ U).card = Fintype.card X - U.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ U), Finset.card_univ]
  rw [Finset.prod_const, Finset.prod_const, hs]

lemma multiBinomWeight_nonneg {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (U : Fin m → Finset X) : 0 ≤ multiBinomWeight p U := by
  unfold multiBinomWeight
  refine Finset.prod_nonneg fun i _ => ?_
  rw [subsetWeight_const_eq]
  exact subsetWeight_nonneg (fun _ => ⟨hp0, hp1⟩) (U i)

lemma sum_multiBinomWeight_eq_one {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ} (p : ℝ) :
    ∑ U : Fin m → Finset X, multiBinomWeight p U = 1 := by
  unfold multiBinomWeight
  simp_rw [subsetWeight_const_eq]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (B : Finset X) => subsetWeight (fun _ => p) B)]
  simp [sum_subsetWeight_eq_one]

lemma multiBinomProb_add_compl {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ} (p : ℝ)
    (E : (Fin m → Finset X) → Prop) :
    multiBinomProb p E + multiBinomProb p (fun U => ¬ E U) = 1 := by
  classical
  unfold multiBinomProb
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun U _ => ?_).trans (sum_multiBinomWeight_eq_one p)
  by_cases h : E U <;> simp [h]

lemma sum_subsetWeight_split_elem {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℝ) (x₀ : X) (f₁ f₂ : Finset X → ℝ)
    (hf₁ : ∀ B, f₁ (insert x₀ B) = f₁ (B.erase x₀))
    (hf₂ : ∀ B, f₂ (insert x₀ B) = f₂ (B.erase x₀)) :
    ∑ B : Finset X, subsetWeight (fun _ => p) B * (if x₀ ∈ B then f₁ B else f₂ B) =
      p * (∑ B : Finset X, subsetWeight (fun _ => p) B * f₁ B) +
      (1 - p) * (∑ B : Finset X, subsetWeight (fun _ => p) B * f₂ B) := by
  let T : Finset X := Finset.univ.erase x₀
  have hdecomp : ∀ (h : Finset X → ℝ),
      ∑ B : Finset X, subsetWeight (fun _ => p) B * h B =
        p * (∑ C ∈ T.powerset, ((∏ _x ∈ C, p) * (∏ _x ∈ T \ C, (1 - p))) * h (insert x₀ C)) +
        (1 - p) * (∑ C ∈ T.powerset, ((∏ _x ∈ C, p) * (∏ _x ∈ T \ C, (1 - p))) * h C) := by
    intro h
    have hpow : (Finset.univ : Finset (Finset X)) = (insert x₀ T).powerset := by
      ext B; simp [T]
    rw [hpow, Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ B ∈ T.powerset, subsetWeight (fun _ => p) B * h B =
          (1 - p) * ∑ C ∈ T.powerset, ((∏ _x ∈ C, p) * (∏ _x ∈ T \ C, (1 - p))) * h C := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun C hC => ?_
        have hx₀C : x₀ ∉ C := fun hx => (Finset.notMem_erase x₀ Finset.univ) (Finset.mem_powerset.mp hC hx)
        have hsdiff : Finset.univ \ C = insert x₀ (T \ C) := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, T,
            Finset.mem_erase]
          by_cases hy : y = x₀ <;> simp [hy, hx₀C]
        have hx₀TC : x₀ ∉ T \ C := by simp [T]
        unfold subsetWeight
        rw [hsdiff, Finset.prod_insert hx₀TC]; ring
      have h2 : ∑ B ∈ T.powerset.image (insert x₀), subsetWeight (fun _ => p) B * h B =
          p * ∑ C ∈ T.powerset, ((∏ _x ∈ C, p) * (∏ _x ∈ T \ C, (1 - p))) * h (insert x₀ C) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun C hC => ?_
          have hx₀C : x₀ ∉ C := fun hx => (Finset.notMem_erase x₀ Finset.univ) (Finset.mem_powerset.mp hC hx)
          have hsdiff : Finset.univ \ insert x₀ C = T \ C := by
            ext y; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, T,
              Finset.mem_erase]
            by_cases hy : y = x₀ <;> simp [hy]
          unfold subsetWeight
          rw [Finset.prod_insert hx₀C, hsdiff]; ring
        · intro C₁ hC₁ C₂ hC₂ heq
          have hx₁ : x₀ ∉ C₁ := fun hx => (Finset.notMem_erase x₀ Finset.univ) (Finset.mem_powerset.mp hC₁ hx)
          have hx₂ : x₀ ∉ C₂ := fun hx => (Finset.notMem_erase x₀ Finset.univ) (Finset.mem_powerset.mp hC₂ hx)
          have := congr_arg (fun s => s.erase x₀) heq
          simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using this
      rw [h1, h2, add_comm]
    · rw [Finset.disjoint_left]
      intro B hB hB'
      rcases Finset.mem_image.mp hB' with ⟨C, _, rfl⟩
      exact (Finset.notMem_erase x₀ Finset.univ) (Finset.mem_powerset.mp hB (Finset.mem_insert_self x₀ C))
  rw [hdecomp (fun B => if x₀ ∈ B then f₁ B else f₂ B), hdecomp f₁, hdecomp f₂]
  have hf₁' : ∀ C ∈ T.powerset, f₁ (insert x₀ C) = f₁ C := by
    intro C hC
    have hx₀C : x₀ ∉ C := fun hx => (Finset.notMem_erase x₀ Finset.univ) (Finset.mem_powerset.mp hC hx)
    rw [hf₁ C, Finset.erase_eq_of_notMem hx₀C]
  have hf₂' : ∀ C ∈ T.powerset, f₂ (insert x₀ C) = f₂ C := by
    intro C hC
    have hx₀C : x₀ ∉ C := fun hx => (Finset.notMem_erase x₀ Finset.univ) (Finset.mem_powerset.mp hC hx)
    rw [hf₂ C, Finset.erase_eq_of_notMem hx₀C]
  have hA : ∑ C ∈ T.powerset, ((∏ _x ∈ C, p) * (∏ _x ∈ T \ C, (1 - p))) *
        (if x₀ ∈ insert x₀ C then f₁ (insert x₀ C) else f₂ (insert x₀ C)) =
      ∑ C ∈ T.powerset, ((∏ _x ∈ C, p) * (∏ _x ∈ T \ C, (1 - p))) * f₁ C := by
    refine Finset.sum_congr rfl fun C hC => by simp [hf₁' C hC]
  have hB : ∑ C ∈ T.powerset, ((∏ _x ∈ C, p) * (∏ _x ∈ T \ C, (1 - p))) *
        (if x₀ ∈ C then f₁ C else f₂ C) =
      ∑ C ∈ T.powerset, ((∏ _x ∈ C, p) * (∏ _x ∈ T \ C, (1 - p))) * f₂ C := by
    refine Finset.sum_congr rfl fun C hC => ?_
    have hx₀C : x₀ ∉ C := fun hx => (Finset.notMem_erase x₀ Finset.univ) (Finset.mem_powerset.mp hC hx)
    simp [hx₀C]
  have hC1 : ∑ C ∈ T.powerset, ((∏ _x ∈ C, p) * (∏ _x ∈ T \ C, (1 - p))) * f₁ (insert x₀ C) =
      ∑ C ∈ T.powerset, ((∏ _x ∈ C, p) * (∏ _x ∈ T \ C, (1 - p))) * f₁ C :=
    Finset.sum_congr rfl fun C hC => by rw [hf₁' C hC]
  have hC2 : ∑ C ∈ T.powerset, ((∏ _x ∈ C, p) * (∏ _x ∈ T \ C, (1 - p))) * f₂ (insert x₀ C) =
      ∑ C ∈ T.powerset, ((∏ _x ∈ C, p) * (∏ _x ∈ T \ C, (1 - p))) * f₂ C :=
    Finset.sum_congr rfl fun C hC => by rw [hf₂' C hC]
  rw [hA, hB, hC1, hC2]
  ring

lemma sum_multiBinomWeight_split_coord {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (p : ℝ) (M : Finset (Fin k)) (x0 : Fin k → X)
    (h₁ h₂ : (Fin k → Finset X) → ℝ)
    (hh₁ : ∀ U i, i ∈ M → h₁ (Function.update U i (insert (x0 i) (U i))) =
      h₁ (Function.update U i ((U i).erase (x0 i))))
    (hh₂ : ∀ U i, i ∈ M → h₂ (Function.update U i (insert (x0 i) (U i))) =
      h₂ (Function.update U i ((U i).erase (x0 i)))) :
    ∑ U : Fin k → Finset X, multiBinomWeight p U *
        (if ∀ i ∈ M, x0 i ∈ U i then h₁ U else h₂ U) =
      p ^ M.card * (∑ U : Fin k → Finset X, multiBinomWeight p U * h₁ U) +
      (1 - p ^ M.card) * (∑ U : Fin k → Finset X, multiBinomWeight p U * h₂ U) := by
  induction M using Finset.induction_on generalizing h₁ h₂ with
  | empty => simp
  | insert i₀ M hi₀ ih =>
    have hsplit : ∀ U : Fin k → Finset X,
        (if ∀ i ∈ insert i₀ M, x0 i ∈ U i then h₁ U else h₂ U) =
          if x0 i₀ ∈ U i₀ then (if ∀ i ∈ M, x0 i ∈ U i then h₁ U else h₂ U) else h₂ U := by
      intro U
      by_cases h0 : x0 i₀ ∈ U i₀ <;> by_cases hM : ∀ i ∈ M, x0 i ∈ U i <;> simp [h0, hM]
    simp_rw [hsplit]
    let e : (Fin k → Finset X) ≃ Finset X × ({ i : Fin k // i ≠ i₀ } → Finset X) :=
      { toFun := fun U => (U i₀, fun j => U j.val)
        invFun := fun q i => if h : i = i₀ then q.1 else q.2 ⟨i, h⟩
        left_inv := fun U => by ext i; by_cases h : i = i₀ <;> simp [h]
        right_inv := fun ⟨B, V⟩ => by
          apply Prod.ext
          · simp
          · funext j; simp [j.property] }
    have hrew : ∀ (g : (Fin k → Finset X) → ℝ),
        ∑ U : Fin k → Finset X, multiBinomWeight p U * g U =
          ∑ V : { i : Fin k // i ≠ i₀ } → Finset X,
            (∏ j : { i : Fin k // i ≠ i₀ }, subsetWeight (fun _ => p) (V j)) *
              (∑ B : Finset X, subsetWeight (fun _ => p) B * g (e.symm (B, V))) := by
      intro g
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun V _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      have hw : multiBinomWeight p (e.symm (B, V)) =
          (∏ j : { i : Fin k // i ≠ i₀ }, subsetWeight (fun _ => p) (V j)) *
            subsetWeight (fun _ => p) B := by
        unfold multiBinomWeight
        simp_rw [subsetWeight_const_eq]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hB0 : e.symm (B, V) i₀ = B := by simp [e]
        rw [hB0, mul_comm]
        congr 1
        refine Finset.prod_bij (fun (i : Fin k) (hi : i ∈ Finset.univ.erase i₀) =>
          (⟨i, (Finset.mem_erase.mp hi).1⟩ : { i : Fin k // i ≠ i₀ })) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congr_arg Subtype.val h
        · intro j _; exact ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩, rfl⟩
        · intro i hi
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp [e, hne]
      rw [hw]; ring
    have hindep_B : ∀ (V : { i : Fin k // i ≠ i₀ } → Finset X)
        (g : (Fin k → Finset X) → ℝ)
        (hg : ∀ U, g (Function.update U i₀ (insert (x0 i₀) (U i₀))) =
          g (Function.update U i₀ ((U i₀).erase (x0 i₀)))),
        ∀ B : Finset X, g (e.symm (insert (x0 i₀) B, V)) = g (e.symm (B.erase (x0 i₀), V)) := by
      intro V g hg B
      have hupd1 : e.symm (insert (x0 i₀) B, V) =
          Function.update (e.symm (B, V)) i₀ (insert (x0 i₀) ((e.symm (B, V)) i₀)) := by
        ext i; by_cases h : i = i₀ <;> simp [e, h]
      have hupd2 : e.symm (B.erase (x0 i₀), V) =
          Function.update (e.symm (B, V)) i₀ (((e.symm (B, V)) i₀).erase (x0 i₀)) := by
        ext i; by_cases h : i = i₀ <;> simp [e, h]
      rw [hupd1, hupd2]
      exact hg (e.symm (B, V))
    have hstep1 : ∑ U : Fin k → Finset X, multiBinomWeight p U *
          (if x0 i₀ ∈ U i₀ then (if ∀ i ∈ M, x0 i ∈ U i then h₁ U else h₂ U) else h₂ U) =
        p * (∑ U : Fin k → Finset X, multiBinomWeight p U *
              (if ∀ i ∈ M, x0 i ∈ U i then h₁ U else h₂ U)) +
        (1 - p) * (∑ U : Fin k → Finset X, multiBinomWeight p U * h₂ U) := by
      rw [hrew, hrew, hrew, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun V _ => ?_
      have hinner := sum_subsetWeight_split_elem p (x0 i₀)
        (fun B => if ∀ i ∈ M, x0 i ∈ e.symm (B, V) i then h₁ (e.symm (B, V)) else h₂ (e.symm (B, V)))
        (fun B => h₂ (e.symm (B, V)))
        (by
          intro B
          have hcond : (∀ i ∈ M, x0 i ∈ e.symm (insert (x0 i₀) B, V) i) ↔
              (∀ i ∈ M, x0 i ∈ e.symm (B.erase (x0 i₀), V) i) := by
            refine forall₂_congr fun i hi => ?_
            have hne : i ≠ i₀ := fun heq => hi₀ (heq ▸ hi)
            simp [e, hne]
          have h1eq := hindep_B V h₁ (fun U => hh₁ U i₀ (Finset.mem_insert_self i₀ M)) B
          have h2eq := hindep_B V h₂ (fun U => hh₂ U i₀ (Finset.mem_insert_self i₀ M)) B
          simp only [hcond, h1eq, h2eq])
        (hindep_B V h₂ (fun U => hh₂ U i₀ (Finset.mem_insert_self i₀ M)))
      have hB0 : ∀ B : Finset X, (x0 i₀ ∈ e.symm (B, V) i₀) ↔ (x0 i₀ ∈ B) := by
        intro B; simp [e]
      simp_rw [hB0]
      rw [hinner]
      ring
    rw [hstep1]
    have hih := ih h₁ h₂
      (fun U i hi => hh₁ U i (Finset.mem_insert_of_mem hi))
      (fun U i hi => hh₂ U i (Finset.mem_insert_of_mem hi))
    rw [hih, Finset.card_insert_of_notMem hi₀, pow_succ]
    ring

lemma multiBinom_pushforward_good {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (p : ℝ) (L : Finset (Fin k)) {Y : Type*} [Fintype Y] [DecidableEq Y]
    (coord : Fin k → Y → X)
    (hinj : ∀ i ∈ L, Function.Injective (coord i))
    (T : Finset Y) (g : Finset Y → ℝ) :
    ∑ U : Fin k → Finset X, multiBinomWeight p U *
        g (T.filter (fun s => ∀ i ∈ L, coord i s ∈ U i)) =
      ∑ A ∈ T.powerset,
        (p ^ L.card) ^ A.card * (1 - p ^ L.card) ^ (T.card - A.card) * g A := by
  induction T using Finset.induction_on generalizing g with
  | empty =>
    simp only [Finset.filter_empty, ← Finset.sum_mul, sum_multiBinomWeight_eq_one, one_mul,
      Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Nat.sub_self, pow_zero,
      mul_one]
  | insert s₀ T hs₀ ih =>
    have hrew : ∀ U : Fin k → Finset X,
        g ((insert s₀ T).filter (fun s => ∀ i ∈ L, coord i s ∈ U i)) =
          if ∀ i ∈ L, coord i s₀ ∈ U i
          then g (insert s₀ (T.filter (fun s => ∀ i ∈ L, coord i s ∈ U i)))
          else g (T.filter (fun s => ∀ i ∈ L, coord i s ∈ U i)) := by
      intro U
      rw [Finset.filter_insert]
      split_ifs <;> rfl
    simp_rw [hrew]
    have hfilt_indep : ∀ (U : Fin k → Finset X) (i : Fin k), i ∈ L →
        T.filter (fun s => ∀ i' ∈ L, coord i' s ∈ Function.update U i (insert (coord i s₀) (U i)) i') =
        T.filter (fun s => ∀ i' ∈ L, coord i' s ∈ Function.update U i ((U i).erase (coord i s₀)) i') := by
      intro U i hi
      refine Finset.filter_congr fun s hs => forall₂_congr fun i' hi' => ?_
      by_cases hii' : i' = i
      · subst hii'
        have hne : coord i' s ≠ coord i' s₀ := fun heq => hs₀ (hinj i' hi' heq ▸ hs)
        simp [hne]
      · simp [hii']
    have hstep := sum_multiBinomWeight_split_coord p L (fun i => coord i s₀)
      (fun U => g (insert s₀ (T.filter (fun s => ∀ i ∈ L, coord i s ∈ U i))))
      (fun U => g (T.filter (fun s => ∀ i ∈ L, coord i s ∈ U i)))
      (fun U i hi => by rw [hfilt_indep U i hi])
      (fun U i hi => by rw [hfilt_indep U i hi])
    rw [hstep, ih (fun A => g (insert s₀ A)), ih g]
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : (1 - p ^ L.card) * ∑ A ∈ T.powerset,
            (p ^ L.card) ^ A.card * (1 - p ^ L.card) ^ (T.card - A.card) * g A =
          ∑ A ∈ T.powerset,
            (p ^ L.card) ^ A.card * (1 - p ^ L.card) ^ ((insert s₀ T).card - A.card) * g A := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hle : A.card ≤ T.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
        rw [Finset.card_insert_of_notMem hs₀, Nat.succ_sub hle, pow_succ]
        ring
      have h2 : p ^ L.card * ∑ A ∈ T.powerset,
            (p ^ L.card) ^ A.card * (1 - p ^ L.card) ^ (T.card - A.card) * g (insert s₀ A) =
          ∑ A ∈ T.powerset.image (insert s₀),
            (p ^ L.card) ^ A.card * (1 - p ^ L.card) ^ ((insert s₀ T).card - A.card) * g A := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun A hA => ?_
          have hs₀A : s₀ ∉ A := fun h => hs₀ (Finset.mem_powerset.mp hA h)
          rw [Finset.card_insert_of_notMem hs₀A, Finset.card_insert_of_notMem hs₀,
            Nat.succ_sub_succ, pow_succ]
          ring
        · intro A₁ hA₁ A₂ hA₂ heq
          have h1' : s₀ ∉ A₁ := fun h => hs₀ (Finset.mem_powerset.mp hA₁ h)
          have h2' : s₀ ∉ A₂ := fun h => hs₀ (Finset.mem_powerset.mp hA₂ h)
          have := congr_arg (fun s => s.erase s₀) heq
          simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this
      rw [h1, h2, add_comm]
    · rw [Finset.disjoint_left]
      intro A hA hA'
      rcases Finset.mem_image.mp hA' with ⟨B, _, rfl⟩
      exact hs₀ (Finset.mem_powerset.mp hA (Finset.mem_insert_self s₀ B))

theorem prove_claim_25 : claim_25 := by
  classical
  intro X _ _ k S _ h2df p hp0 hp1 j L hjL hLcard x
  have hcompl := multiBinomProb_add_compl (m := k) p
    (fun U => conv S j (fun i => if i ∈ L then assocMeas p (U i) else fun _ => 1) x ≤ 3 / 2)
  have hgoal : multiBinomProb (m := k) p (fun U =>
      ¬ (conv S j (fun i => if i ∈ L then assocMeas p (U i) else fun _ => 1) x ≤ 3 / 2)) ≤
      2 * Real.exp (-(p ^ L.card * ((S_j S j x).card : ℝ) / 16)) := by
    rcases Nat.eq_zero_or_pos (S_j S j x).card with hcard0 | hcardpos
    · have hempty : S_j S j x = ∅ := Finset.card_eq_zero.mp hcard0
      have hzero : multiBinomProb (m := k) p (fun U =>
          ¬ (conv S j (fun i => if i ∈ L then assocMeas p (U i) else fun _ => 1) x ≤ 3 / 2)) = 0 := by
        unfold multiBinomProb
        refine Finset.sum_eq_zero fun U _ => ?_
        have hcv : conv S j (fun i => if i ∈ L then assocMeas p (U i) else fun _ => 1) x = 0 := by
          simp [conv, avg, hempty]
        rw [if_neg]; push_neg; rw [hcv]; norm_num
      rw [hzero]; positivity
    · let Y := { s : Fin k → X // s ∈ S_j S j x }
      have hcardY : Fintype.card Y = (S_j S j x).card := Fintype.card_coe (S_j S j x)
      have hinj : ∀ i ∈ L, Function.Injective (fun s : Y => s.val i) := by
        intro i hi s₁ s₂ heq
        apply Subtype.ext
        have hs₁ := Finset.mem_filter.mp s₁.property
        have hs₂ := Finset.mem_filter.mp s₂.property
        have hij : i ≠ j := fun h => hjL (h ▸ hi)
        exact h2df s₁.val hs₁.1 s₂.val hs₂.1 i j hij heq (hs₁.2.trans hs₂.2.symm)
      have hconv_eq : ∀ U : Fin k → Finset X,
          conv S j (fun i => if i ∈ L then assocMeas p (U i) else fun _ => 1) x =
            ((S_j S j x).card : ℝ)⁻¹ * (p ^ L.card)⁻¹ *
              (((Finset.univ : Finset Y).filter (fun s => ∀ i ∈ L, s.val i ∈ U i)).card : ℝ) := by
        intro U
        unfold conv avg
        have hsum_eq : ∑ s ∈ S_j S j x,
              ∏ i ∈ Finset.univ.erase j, (if i ∈ L then assocMeas p (U i) else fun _ => 1) (s i) =
            (p ^ L.card)⁻¹ *
              (((Finset.univ : Finset Y).filter (fun s => ∀ i ∈ L, s.val i ∈ U i)).card : ℝ) := by
          have hprod : ∀ s : Fin k → X,
              ∏ i ∈ Finset.univ.erase j, (if i ∈ L then assocMeas p (U i) else fun _ => 1) (s i) =
                if ∀ i ∈ L, s i ∈ U i then (p ^ L.card)⁻¹ else 0 := by
            intro s
            have hLsub : L ⊆ Finset.univ.erase j := by
              intro i hi
              exact Finset.mem_erase.mpr ⟨fun h => hjL (h ▸ hi), Finset.mem_univ i⟩
            rw [← Finset.prod_subset hLsub (fun i _ hiL => by simp [hiL])]
            by_cases hall : ∀ i ∈ L, s i ∈ U i
            · rw [if_pos hall]
              have hterm : ∀ i ∈ L, (if i ∈ L then assocMeas p (U i) else fun _ => 1) (s i) = p⁻¹ := by
                intro i hi; simp [hi, assocMeas, hall i hi]
              rw [Finset.prod_congr rfl hterm, Finset.prod_const, inv_pow]
            · rw [if_neg hall]
              push_neg at hall
              rcases hall with ⟨i₀, hi₀L, hi₀not⟩
              refine Finset.prod_eq_zero hi₀L ?_
              simp [hi₀L, assocMeas, hi₀not]
          simp_rw [hprod]
          have hbij : ∑ s ∈ S_j S j x, (if ∀ i ∈ L, s i ∈ U i then (p ^ L.card)⁻¹ else 0) =
              ∑ s : Y, (if ∀ i ∈ L, s.val i ∈ U i then (p ^ L.card)⁻¹ else 0) := by
            exact (Finset.sum_coe_sort (S_j S j x)
              (fun s => if ∀ i ∈ L, s i ∈ U i then (p ^ L.card)⁻¹ else 0)).symm
          rw [hbij, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hsum_eq, mul_assoc]
      let q : ℝ := p ^ L.card
      have hq0 : 0 < q := pow_pos hp0 _
      have hq1 : q ≤ 1 := pow_le_one₀ hp0.le hp1
      have hSpos : (0 : ℝ) < ((S_j S j x).card : ℝ) := Nat.cast_pos.mpr hcardpos
      have hsub : ∀ U : Fin k → Finset X,
          ¬ (conv S j (fun i => if i ∈ L then assocMeas p (U i) else fun _ => 1) x ≤ 3 / 2) →
          (1 / 2 : ℝ) * q * (Fintype.card Y : ℝ) ≤
            |((((Finset.univ : Finset Y).filter (fun s => ∀ i ∈ L, s.val i ∈ U i)).card : ℝ) -
              q * (Fintype.card Y : ℝ))| := by
        intro U hnot
        push_neg at hnot
        rw [hconv_eq U] at hnot
        have hgt : (3 / 2 : ℝ) * (q * ((S_j S j x).card : ℝ)) <
            (((Finset.univ : Finset Y).filter (fun s => ∀ i ∈ L, s.val i ∈ U i)).card : ℝ) := by
          have hmul : (3 / 2 : ℝ) * (((S_j S j x).card : ℝ) * q) <
              (((S_j S j x).card : ℝ) * q) * (((S_j S j x).card : ℝ)⁻¹ * q⁻¹ *
                (((Finset.univ : Finset Y).filter (fun s => ∀ i ∈ L, s.val i ∈ U i)).card : ℝ)) := by
            have := mul_lt_mul_of_pos_left hnot (mul_pos hSpos hq0)
            linarith
          have hcancel : (((S_j S j x).card : ℝ) * q) * (((S_j S j x).card : ℝ)⁻¹ * q⁻¹ *
              (((Finset.univ : Finset Y).filter (fun s => ∀ i ∈ L, s.val i ∈ U i)).card : ℝ)) =
              (((Finset.univ : Finset Y).filter (fun s => ∀ i ∈ L, s.val i ∈ U i)).card : ℝ) := by
            field_simp [hSpos.ne', hq0.ne']
          linarith
        rw [hcardY]
        have hdiff : (1 / 2 : ℝ) * q * ((S_j S j x).card : ℝ) ≤
            (((Finset.univ : Finset Y).filter (fun s => ∀ i ∈ L, s.val i ∈ U i)).card : ℝ) -
              q * ((S_j S j x).card : ℝ) := by linarith
        exact hdiff.trans (le_abs_self _)
      have hle_ind : multiBinomProb (m := k) p (fun U =>
            ¬ (conv S j (fun i => if i ∈ L then assocMeas p (U i) else fun _ => 1) x ≤ 3 / 2)) ≤
          ∑ U : Fin k → Finset X, multiBinomWeight p U *
            (if (1 / 2 : ℝ) * q * (Fintype.card Y : ℝ) ≤
                |((((Finset.univ : Finset Y).filter (fun s => ∀ i ∈ L, s.val i ∈ U i)).card : ℝ) -
                  q * (Fintype.card Y : ℝ))| then (1 : ℝ) else 0) := by
        unfold multiBinomProb
        refine Finset.sum_le_sum fun U _ => ?_
        by_cases hnot : ¬ (conv S j (fun i => if i ∈ L then assocMeas p (U i) else fun _ => 1) x ≤ 3 / 2)
        · rw [if_pos hnot, if_pos (hsub U hnot), mul_one]
        · rw [if_neg hnot]
          split_ifs
          · rw [mul_one]; exact multiBinomWeight_nonneg hp0.le hp1 U
          · rw [mul_zero]
      have hpush := multiBinom_pushforward_good (X := X) (k := k) (Y := Y) p L
        (fun i s => s.val i) hinj Finset.univ
        (fun A : Finset Y =>
          if (1 / 2 : ℝ) * q * (Fintype.card Y : ℝ) ≤ |(A.card : ℝ) - q * (Fintype.card Y : ℝ)|
          then (1 : ℝ) else 0)
      have hpow_eq : ∑ A ∈ (Finset.univ : Finset Y).powerset,
            q ^ A.card * (1 - q) ^ ((Finset.univ : Finset Y).card - A.card) *
              (if (1 / 2 : ℝ) * q * (Fintype.card Y : ℝ) ≤ |(A.card : ℝ) - q * (Fintype.card Y : ℝ)|
               then (1 : ℝ) else 0) =
          binomProb (X := Y) q (fun A =>
            (1 / 2 : ℝ) * q * (Fintype.card Y : ℝ) ≤ |(A.card : ℝ) - q * (Fintype.card Y : ℝ)|) := by
        unfold binomProb
        have hpu : (Finset.univ : Finset Y).powerset = Finset.univ := by ext A; simp
        rw [hpu]
        refine Finset.sum_congr rfl fun A _ => ?_
        simp only [Finset.card_univ]
        split_ifs <;> ring
      have hchern := prove_claim_16 Y q (1 / 2) hq0 hq1 (by norm_num) (le_refl _)
      have hexp : -((1 / 2 : ℝ) ^ 2 * q * (Fintype.card Y : ℝ)) / 4 =
          -(p ^ L.card * ((S_j S j x).card : ℝ) / 16) := by
        rw [hcardY]; dsimp [q]; ring
      rw [hexp] at hchern
      exact hle_ind.trans (by rw [hpush, hpow_eq]; exact hchern)
  linarith

/-! ### Claim 26: Lemma 7.4 (LInfHyper) -/

def claim_26 : Prop :=
  ∀ (r v k : ℕ) (edges : Fin k → Finset (Fin v)) (hbal : IsStrictlyRBalanced r v k edges),
    ∃ (a A : ℝ), 0 < a ∧ 0 < A ∧
      ∀ (n : ℕ), 0 < n →
        let S := labelledHypergraphCopies r n v k edges hbal.2.2.2.1
        ∀ (p : ℝ), ((n : ℝ) ^ (-(1 / mR r v k))) ≤ p → p ≤ 1 →
        ∀ (j : Fin k) (L : Finset (Fin k)), j ∉ L → L.card + 1 < k →
        ∀ (e : { s : Finset (Fin n) // s.card = r }),
          1 - 2 * (n : ℝ) ^ v * Real.exp (-(A * (n : ℝ) ^ a)) ≤
            multiBinomProb (m := k) p (fun U =>
              conv S j (fun i => if i ∈ L then assocMeas p (U i) else fun _ => 1) e ≤ 3 / 2)

/-! ### Claim 27: Corollary 8.2 (expectationatx) -/

def claim_27 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (k : ℕ) (hk : 2 ≤ k) (S : Finset (Fin k → X)),
    IsHomogeneous S →
    ∀ (σ : ℕ), 0 < σ →
    (∀ x y : X, (S_1_k S hk x y).card = 0 ∨ (S_1_k S hk x y).card = σ) →
    ∀ (p α : ℝ), 0 < p → p ≤ 1 → 0 < α → α ≤ 1 →
    ∀ (μ : Fin k → X → ℝ),
      (∀ i x, 0 ≤ μ i x) →
      (∀ x y, W_fn S hk μ x y ≤ α * p * ((K_set S hk x).card : ℝ)) →
      (∀ x, conv S ⟨0, by omega⟩
        (fun i => if i = ⟨k - 1, by omega⟩ then (fun _ => 1) else μ i) x ≤ 3 / 2) →
      ∀ x : X,
        binomExpect p (fun U =>
          conv S ⟨0, by omega⟩ (fun i => if i = ⟨k - 1, by omega⟩ then assocMeas p U else μ i) x -
          cappedConv S ⟨0, by omega⟩ (fun i => if i = ⟨k - 1, by omega⟩ then assocMeas p U else μ i) x) ≤
          14 * α * Real.exp (-(1 / (14 * α)))

lemma conv_zero_decomp_K {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ} (hk : 2 ≤ k)
    (S : Finset (Fin k → X)) (σ : ℕ) (hσ : 0 < σ)
    (hcard : ∀ x y : X, (S_1_k S hk x y).card = 0 ∨ (S_1_k S hk x y).card = σ)
    (μ : Fin k → X → ℝ) (g : X → ℝ) (x : X) (hKpos : 0 < (K_set S hk x).card) :
    conv S ⟨0, by omega⟩ (fun i => if i = ⟨k - 1, by omega⟩ then g else μ i) x =
      ((K_set S hk x).card : ℝ)⁻¹ * ∑ y ∈ K_set S hk x, g y * W_fn S hk μ x y := by
  let idx0 : Fin k := ⟨0, by omega⟩
  let idxLast : Fin k := ⟨k - 1, by omega⟩
  have h0ne : idx0 ≠ idxLast := by
    intro h
    have := congr_arg Fin.val h
    simp [idx0, idxLast] at this
    omega
  have hpart : S_j S idx0 x = (K_set S hk x).biUnion (fun y => S_1_k S hk x y) := by
    ext s
    rw [Finset.mem_biUnion]
    constructor
    · intro hs
      have hsS : s ∈ S := (Finset.mem_filter.mp hs).1
      have h1k : s ∈ S_1_k S hk x (s idxLast) :=
        Finset.mem_inter.mpr ⟨hs, Finset.mem_filter.mpr ⟨hsS, rfl⟩⟩
      exact ⟨s idxLast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s, h1k⟩⟩, h1k⟩
    · rintro ⟨y, _, hs⟩
      exact (Finset.mem_inter.mp hs).1
  have hdisj : Set.PairwiseDisjoint (↑(K_set S hk x) : Set X) (fun y => S_1_k S hk x y) := by
    intro y₁ _ y₂ _ hne
    change Disjoint (S_1_k S hk x y₁) (S_1_k S hk x y₂)
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hs₁).2).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hs₂).2).2
    exact hne (h1.symm.trans h2)
  have hcard_each : ∀ y ∈ K_set S hk x, (S_1_k S hk x y).card = σ := by
    intro y hy
    have hne : (S_1_k S hk x y).Nonempty := (Finset.mem_filter.mp hy).2
    rcases hcard x y with h0 | hEq
    · exact absurd (Finset.card_pos.mpr hne) (by omega)
    · exact hEq
  have hcardS : (S_j S idx0 x).card = (K_set S hk x).card * σ := by
    rw [hpart, Finset.card_biUnion hdisj]
    calc ∑ y ∈ K_set S hk x, (S_1_k S hk x y).card
        = ∑ _y ∈ K_set S hk x, σ := Finset.sum_congr rfl fun y hy => hcard_each y hy
      _ = (K_set S hk x).card * σ := by simp [Finset.sum_const]
  unfold conv avg
  rw [hcardS, hpart, Finset.sum_biUnion hdisj]
  have hinner : ∀ y ∈ K_set S hk x,
      ∑ s ∈ S_1_k S hk x y,
        ∏ i ∈ Finset.univ.erase idx0, (if i = idxLast then g else μ i) (s i) =
      (σ : ℝ) * (g y * W_fn S hk μ x y) := by
    intro y hy
    have hyσ : (S_1_k S hk x y).card = σ := hcard_each y hy
    have hσpos : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr hσ
    have hterm : ∀ s ∈ S_1_k S hk x y,
        ∏ i ∈ Finset.univ.erase idx0, (if i = idxLast then g else μ i) (s i) =
          g y * ∏ i ∈ (Finset.univ.erase idx0).erase idxLast, μ i (s i) := by
      intro s hs
      have hslast : s idxLast = y := (Finset.mem_filter.mp (Finset.mem_inter.mp hs).2).2
      have hmem : idxLast ∈ Finset.univ.erase idx0 :=
        Finset.mem_erase.mpr ⟨h0ne.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase idx0) _ hmem]
      simp only [ite_true, hslast]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ idxLast := (Finset.mem_erase.mp hi).1
      simp [hne]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    unfold W_fn avg
    rw [hyσ]
    have hidx0 : (⟨0, by omega⟩ : Fin k) = idx0 := rfl
    have hidxL : (⟨k - 1, by omega⟩ : Fin k) = idxLast := rfl
    rw [hidx0, hidxL]
    field_simp [hσpos.ne']
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hσpos : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr hσ
  have hKp : (0 : ℝ) < ((K_set S hk x).card : ℝ) := Nat.cast_pos.mpr hKpos
  push_cast
  field_simp [hσpos.ne', hKp.ne']

theorem prove_claim_27 : claim_27 := by
  classical
  intro X _ _ k hk S _ σ hσ hcard p α hp0 hp1 hα0 _ μ hμ0 hW hconv1 x
  rcases Nat.eq_zero_or_pos (K_set S hk x).card with hK0 | hKpos
  · have hS0 : S_j S ⟨0, by omega⟩ x = ∅ := by
      ext s; simp only [Finset.notMem_empty, iff_false]
      intro hs
      have hy : s ⟨k - 1, by omega⟩ ∈ K_set S hk x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨s, Finset.mem_inter.mpr ⟨hs, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, rfl⟩⟩⟩⟩
      exact absurd (Finset.card_pos.mpr ⟨_, hy⟩) (by omega)
    have hzero : binomExpect p (fun U =>
        conv S ⟨0, by omega⟩ (fun i => if i = ⟨k - 1, by omega⟩ then assocMeas p U else μ i) x -
        cappedConv S ⟨0, by omega⟩ (fun i => if i = ⟨k - 1, by omega⟩ then assocMeas p U else μ i) x) = 0 := by
      unfold binomExpect
      refine Finset.sum_eq_zero fun U _ => ?_
      simp [cappedConv, conv, avg, hS0]
    rw [hzero]; positivity
  · have hKp : (0 : ℝ) < ((K_set S hk x).card : ℝ) := Nat.cast_pos.mpr hKpos
    let w : X → ℝ := fun y =>
      if y ∈ K_set S hk x then (p * ((K_set S hk x).card : ℝ))⁻¹ * W_fn S hk μ x y else 0
    have hw_bd : ∀ y : X, 0 ≤ w y ∧ w y ≤ α := by
      intro y
      dsimp only [w]
      split_ifs with hy
      · have hWnn : 0 ≤ W_fn S hk μ x y := by
          unfold W_fn avg
          exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun s _ => Finset.prod_nonneg fun i _ => hμ0 i (s i))
        refine ⟨mul_nonneg (inv_nonneg.mpr (mul_nonneg hp0.le hKp.le)) hWnn, ?_⟩
        rw [← div_eq_inv_mul, div_le_iff₀ (mul_pos hp0 hKp)]
        have := hW x y
        linarith
      · exact ⟨le_refl 0, hα0.le⟩
    have hconv_sum : ∀ U : Finset X,
        conv S ⟨0, by omega⟩ (fun i => if i = ⟨k - 1, by omega⟩ then assocMeas p U else μ i) x =
          ∑ y ∈ U, w y := by
      intro U
      rw [conv_zero_decomp_K hk S σ hσ hcard μ (assocMeas p U) x hKpos]
      rw [Finset.mul_sum]
      have h1 : ∑ y ∈ K_set S hk x,
            ((K_set S hk x).card : ℝ)⁻¹ * (assocMeas p U y * W_fn S hk μ x y) =
          ∑ y : X, if y ∈ U then w y else 0 := by
        calc ∑ y ∈ K_set S hk x,
                ((K_set S hk x).card : ℝ)⁻¹ * (assocMeas p U y * W_fn S hk μ x y)
            = ∑ y ∈ K_set S hk x, if y ∈ U then w y else 0 := by
              refine Finset.sum_congr rfl fun y hyK => ?_
              dsimp only [w, assocMeas]
              by_cases hyU : y ∈ U
              · simp only [hyK, hyU, ite_true]; field_simp [hp0.ne', hKp.ne']
              · simp [hyU]
          _ = ∑ y : X, if y ∈ U then w y else 0 :=
              Finset.sum_subset (Finset.subset_univ _) fun y _ hyK => by simp [w, hyK]
      rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
    have hmean_le : p * ∑ y : X, w y ≤ 3 / 2 := by
      have h1 := conv_zero_decomp_K hk S σ hσ hcard μ (fun _ => 1) x hKpos
      have heq : p * ∑ y : X, w y =
          ((K_set S hk x).card : ℝ)⁻¹ * ∑ y ∈ K_set S hk x, 1 * W_fn S hk μ x y := by
        rw [Finset.mul_sum, Finset.mul_sum]
        symm
        calc ∑ y ∈ K_set S hk x, ((K_set S hk x).card : ℝ)⁻¹ * (1 * W_fn S hk μ x y)
            = ∑ y ∈ K_set S hk x, p * w y := by
              refine Finset.sum_congr rfl fun y hyK => ?_
              dsimp only [w]
              rw [if_pos hyK]; field_simp [hp0.ne', hKp.ne']
          _ = ∑ y : X, p * w y :=
              Finset.sum_subset (Finset.subset_univ _) fun y _ hyK => by simp [w, hyK]
      rw [heq, ← h1]
      exact hconv1 x
    let T : Finset X → ℝ := fun U => max ((∑ y ∈ U, w y) - 2) 0
    have hdiff_eq : ∀ U : Finset X,
        conv S ⟨0, by omega⟩ (fun i => if i = ⟨k - 1, by omega⟩ then assocMeas p U else μ i) x -
        cappedConv S ⟨0, by omega⟩ (fun i => if i = ⟨k - 1, by omega⟩ then assocMeas p U else μ i) x =
          T U := by
      intro U
      unfold cappedConv
      rw [hconv_sum U]
      dsimp only [T]
      rcases le_total (∑ y ∈ U, w y) 2 with hle | hge
      · rw [min_eq_left hle, max_eq_right (by linarith)]; ring
      · rw [min_eq_right hge, max_eq_left (by linarith)]
    let B : ℝ := (Fintype.card X : ℝ) * α + 1
    have hB_pos : 0 < B := by positivity
    have hT_bd : ∀ U : Finset X, 0 ≤ T U ∧ T U ≤ B := by
      intro U
      refine ⟨le_max_right _ _, max_le ?_ hB_pos.le⟩
      have hsum_le : ∑ y ∈ U, w y ≤ (Fintype.card X : ℝ) * α := calc
        ∑ y ∈ U, w y ≤ ∑ _y ∈ U, α := Finset.sum_le_sum fun y _ => (hw_bd y).2
        _ = (U.card : ℝ) * α := by simp [Finset.sum_const]
        _ ≤ (Fintype.card X : ℝ) * α := by
          gcongr; exact Finset.card_le_univ U
      linarith
    have htail : ∀ t : ℝ, 0 < t →
        binomProb p (fun U : Finset X => t ≤ T U) ≤ 2 * Real.exp (-(t + 1 / 2) / (7 * α)) := by
      intro t ht
      have hsub : ∀ U : Finset X, t ≤ T U →
          t + 1 / 2 ≤ |(∑ y ∈ U, w y) - p * ∑ y : X, w y| := by
        intro U hU
        dsimp only [T] at hU
        have hSge : 2 + t ≤ ∑ y ∈ U, w y := by
          rcases le_max_iff.mp hU with h | h <;> linarith
        have hdiff : t + 1 / 2 ≤ (∑ y ∈ U, w y) - p * ∑ y : X, w y := by linarith
        exact hdiff.trans (le_abs_self _)
      have hprob_le : binomProb p (fun U : Finset X => t ≤ T U) ≤
          binomProb p (fun U : Finset X => t + 1 / 2 ≤ |(∑ y ∈ U, w y) - p * ∑ y : X, w y|) := by
        unfold binomProb
        refine Finset.sum_le_sum fun U _ => ?_
        by_cases hU : t ≤ T U
        · rw [if_pos hU, if_pos (hsub U hU)]
        · rw [if_neg hU]
          split_ifs
          · rw [subsetWeight_const_eq]; exact subsetWeight_nonneg (fun _ => ⟨hp0.le, hp1⟩) U
          · exact le_refl 0
      have hbern := binomProb_weighted_sum_bernstein p hp0.le hp1 w α (t + 1 / 2)
        hα0 (by linarith) hw_bd
      refine (hprob_le.trans hbern).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      let s : ℝ := t + 1 / 2
      have hs_pos : 0 < s := by dsimp [s]; linarith
      have hs_half : 1 / 2 ≤ s := by dsimp [s]; linarith
      have hV_le : p * (1 - p) * ∑ y : X, (w y) ^ 2 ≤ 3 * α / 2 := by
        have hsum_sq : ∑ y : X, (w y) ^ 2 ≤ α * ∑ y : X, w y := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ => ?_
          nlinarith [(hw_bd y).1, (hw_bd y).2]
        have h1mp : 1 - p ≤ 1 := by linarith
        have hp_sum_nn : 0 ≤ p * ∑ y : X, w y :=
          mul_nonneg hp0.le (Finset.sum_nonneg fun y _ => (hw_bd y).1)
        have hnn1 : 0 ≤ p * (1 - p) := mul_nonneg hp0.le (sub_nonneg.mpr hp1)
        have hsum_w_nn : 0 ≤ ∑ y : X, w y := Finset.sum_nonneg fun y _ => (hw_bd y).1
        have hstep1 : p * (1 - p) * ∑ y : X, (w y) ^ 2 ≤ p * (1 - p) * (α * ∑ y : X, w y) :=
          mul_le_mul_of_nonneg_left hsum_sq hnn1
        have hstep2 : p * (1 - p) * (α * ∑ y : X, w y) ≤ p * 1 * (α * ∑ y : X, w y) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1mp hp0.le)
            (mul_nonneg hα0.le hsum_w_nn)
        calc p * (1 - p) * ∑ y : X, (w y) ^ 2
            ≤ p * 1 * (α * ∑ y : X, w y) := hstep1.trans hstep2
          _ = α * (p * ∑ y : X, w y) := by ring
          _ ≤ α * (3 / 2) := mul_le_mul_of_nonneg_left hmean_le hα0.le
          _ = 3 * α / 2 := by ring
      have hV_nn : 0 ≤ p * (1 - p) * ∑ y : X, (w y) ^ 2 :=
        mul_nonneg (mul_nonneg hp0.le (sub_nonneg.mpr hp1))
          (Finset.sum_nonneg fun y _ => sq_nonneg _)
      have hd1 : 0 < 2 * (p * (1 - p) * (∑ y : X, (w y) ^ 2) + α * s / 3) := by positivity
      have hd2 : 0 < 7 * α := by positivity
      change -(s ^ 2) / (2 * (p * (1 - p) * (∑ y : X, (w y) ^ 2) + α * s / 3)) ≤ -s / (7 * α)
      rw [div_le_div_iff₀ hd1 hd2]
      have hden : 2 * (p * (1 - p) * (∑ y : X, (w y) ^ 2) + α * s / 3) ≤ 7 * α * s := by
        nlinarith
      nlinarith [mul_pos hs_pos hα0]
    have hlayer : binomExpect p T = ∫ t in Set.Ioc (0 : ℝ) B, binomProb p (fun U => t ≤ T U) := by
      unfold binomExpect binomProb
      have hterm_int : ∀ U : Finset X,
          p ^ U.card * (1 - p) ^ (Fintype.card X - U.card) * T U =
            ∫ t in Set.Ioc (0 : ℝ) B,
              (if t ≤ T U then p ^ U.card * (1 - p) ^ (Fintype.card X - U.card) else 0) := by
        intro U
        have hsplit : (∫ t in (0 : ℝ)..B, if t ≤ T U then (1 : ℝ) else 0) = T U := by
          have hint1 : IntervalIntegrable (fun t => if t ≤ T U then (1 : ℝ) else 0)
              MeasureTheory.volume 0 (T U) := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hT_bd U).1]
            refine MeasureTheory.IntegrableOn.of_bound (by simp)
              (measurable_const.ite (measurableSet_le measurable_id measurable_const) measurable_const).aestronglyMeasurable 1 ?_
            filter_upwards with t; simp only [Real.norm_eq_abs]; split_ifs <;> norm_num
          have hint2 : IntervalIntegrable (fun t => if t ≤ T U then (1 : ℝ) else 0)
              MeasureTheory.volume (T U) B := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hT_bd U).2]
            refine MeasureTheory.IntegrableOn.of_bound (by simp)
              (measurable_const.ite (measurableSet_le measurable_id measurable_const) measurable_const).aestronglyMeasurable 1 ?_
            filter_upwards with t; simp only [Real.norm_eq_abs]; split_ifs <;> norm_num
          rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
          have ha : ∫ t in (0 : ℝ)..T U, (if t ≤ T U then (1 : ℝ) else 0) = T U := by
            rw [intervalIntegral.integral_of_le (hT_bd U).1]
            have hcongr : ∫ t in Set.Ioc (0 : ℝ) (T U), (if t ≤ T U then (1 : ℝ) else 0) =
                ∫ _t in Set.Ioc (0 : ℝ) (T U), (1 : ℝ) :=
              MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => if_pos ht.2
            rw [hcongr]; simp [Real.volume_Ioc, (hT_bd U).1]
          have hb : ∫ t in T U..B, (if t ≤ T U then (1 : ℝ) else 0) = 0 := by
            rw [intervalIntegral.integral_of_le (hT_bd U).2]
            have hcongr : ∫ t in Set.Ioc (T U) B, (if t ≤ T U then (1 : ℝ) else 0) =
                ∫ _t in Set.Ioc (T U) B, (0 : ℝ) :=
              MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => if_neg (not_le.mpr ht.1)
            rw [hcongr]; simp
          rw [ha, hb, add_zero]
        conv_lhs => rw [← hsplit, intervalIntegral.integral_of_le hB_pos.le]
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        by_cases h : t ≤ T U <;> simp [h]
      have hint_each : ∀ U : Finset X,
          MeasureTheory.IntegrableOn
            (fun t : ℝ => if t ≤ T U then p ^ U.card * (1 - p) ^ (Fintype.card X - U.card) else 0)
            (Set.Ioc 0 B) := by
        intro U
        have hmeas : Measurable (fun t : ℝ =>
            if t ≤ T U then p ^ U.card * (1 - p) ^ (Fintype.card X - U.card) else 0) :=
          measurable_const.ite (measurableSet_le measurable_id measurable_const) measurable_const
        refine MeasureTheory.IntegrableOn.of_bound (by simp) hmeas.aestronglyMeasurable 1 ?_
        filter_upwards with t
        rw [Real.norm_eq_abs]
        split_ifs
        · rw [subsetWeight_const_eq]
          have hnn := subsetWeight_nonneg (fun _ => ⟨hp0.le, hp1⟩) U
          rw [abs_of_nonneg hnn]
          have hle1 : subsetWeight (fun _ => p) U ≤ ∑ V : Finset X, subsetWeight (fun _ => p) V :=
            Finset.single_le_sum (fun V _ => subsetWeight_nonneg (fun _ => ⟨hp0.le, hp1⟩) V)
              (Finset.mem_univ U)
          linarith [sum_subsetWeight_eq_one (X := X) (fun _ => p)]
        · norm_num
      have hsum_int : ∀ s : Finset (Finset X),
          ∑ U ∈ s, ∫ t in Set.Ioc (0 : ℝ) B,
            (if t ≤ T U then p ^ U.card * (1 - p) ^ (Fintype.card X - U.card) else 0) =
          ∫ t in Set.Ioc (0 : ℝ) B, ∑ U ∈ s,
            (if t ≤ T U then p ^ U.card * (1 - p) ^ (Fintype.card X - U.card) else 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have hs_int : MeasureTheory.IntegrableOn
              (fun t : ℝ => ∑ U ∈ s, if t ≤ T U then p ^ U.card * (1 - p) ^ (Fintype.card X - U.card) else 0)
              (Set.Ioc 0 B) := by
            clear ha ih
            induction s using Finset.induction_on with
            | empty =>
              simpa using (MeasureTheory.integrableOn_zero :
                MeasureTheory.IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioc 0 B))
            | insert b t hb iht =>
              have hfun : (fun r : ℝ => ∑ U ∈ insert b t,
                  if r ≤ T U then p ^ U.card * (1 - p) ^ (Fintype.card X - U.card) else 0) =
                fun r : ℝ => (if r ≤ T b then p ^ b.card * (1 - p) ^ (Fintype.card X - b.card) else 0) +
                  ∑ U ∈ t, if r ≤ T U then p ^ U.card * (1 - p) ^ (Fintype.card X - U.card) else 0 := by
                ext r; exact Finset.sum_insert hb
              rw [hfun]; exact (hint_each b).add iht
          have hfun : (fun r : ℝ => ∑ U ∈ insert a s,
              if r ≤ T U then p ^ U.card * (1 - p) ^ (Fintype.card X - U.card) else 0) =
            fun r : ℝ => (if r ≤ T a then p ^ a.card * (1 - p) ^ (Fintype.card X - a.card) else 0) +
              ∑ U ∈ s, if r ≤ T U then p ^ U.card * (1 - p) ^ (Fintype.card X - U.card) else 0 := by
            ext r; exact Finset.sum_insert ha
          rw [Finset.sum_insert ha, ih, hfun, MeasureTheory.integral_add (hint_each a) hs_int]
      simp_rw [hterm_int]
      refine (hsum_int Finset.univ).trans ?_
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases h : t ≤ T U <;> simp [h]
    have hEqExp : binomExpect p (fun U =>
        conv S ⟨0, by omega⟩ (fun i => if i = ⟨k - 1, by omega⟩ then assocMeas p U else μ i) x -
        cappedConv S ⟨0, by omega⟩ (fun i => if i = ⟨k - 1, by omega⟩ then assocMeas p U else μ i) x) =
        binomExpect p T := by
      unfold binomExpect
      refine Finset.sum_congr rfl fun U _ => ?_
      dsimp only
      rw [hdiff_eq U]
    rw [hEqExp, hlayer]
    have hint_lhs : MeasureTheory.IntegrableOn
        (fun t : ℝ => binomProb p (fun U : Finset X => t ≤ T U)) (Set.Ioc 0 B) := by
      have hanti : Antitone (fun t : ℝ => binomProb p (fun U : Finset X => t ≤ T U)) := by
        intro t₁ t₂ hle
        unfold binomProb
        refine Finset.sum_le_sum fun U _ => ?_
        by_cases h2 : t₂ ≤ T U
        · rw [if_pos h2, if_pos (hle.trans h2)]
        · rw [if_neg h2]
          split_ifs
          · rw [subsetWeight_const_eq]; exact subsetWeight_nonneg (fun _ => ⟨hp0.le, hp1⟩) U
          · exact le_refl 0
      refine MeasureTheory.IntegrableOn.of_bound (by simp) hanti.measurable.aestronglyMeasurable 1 ?_
      filter_upwards with t
      have hnn : 0 ≤ binomProb p (fun U : Finset X => t ≤ T U) := by
        unfold binomProb
        refine Finset.sum_nonneg fun U _ => ?_
        split_ifs
        · rw [subsetWeight_const_eq]; exact subsetWeight_nonneg (fun _ => ⟨hp0.le, hp1⟩) U
        · exact le_refl 0
      have hle1 : binomProb p (fun U : Finset X => t ≤ T U) ≤ 1 := by
        unfold binomProb
        calc ∑ U : Finset X, (if t ≤ T U then p ^ U.card * (1 - p) ^ (Fintype.card X - U.card) else 0)
            ≤ ∑ U : Finset X, subsetWeight (fun _ => p) U := by
              refine Finset.sum_le_sum fun U _ => ?_
              rw [subsetWeight_const_eq]
              split_ifs
              · exact le_refl _
              · exact subsetWeight_nonneg (fun _ => ⟨hp0.le, hp1⟩) U
          _ = 1 := sum_subsetWeight_eq_one (fun _ => p)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hle1
    have hcont_rhs : Continuous fun t : ℝ => 2 * Real.exp (-(t + 1 / 2) / (7 * α)) := by fun_prop
    calc ∫ t in Set.Ioc (0 : ℝ) B, binomProb p (fun U => t ≤ T U)
        ≤ ∫ t in Set.Ioc (0 : ℝ) B, 2 * Real.exp (-(t + 1 / 2) / (7 * α)) :=
          MeasureTheory.setIntegral_mono_on hint_lhs hcont_rhs.integrableOn_Ioc measurableSet_Ioc
            fun t ht => htail t ht.1
      _ = ∫ t in (0 : ℝ)..B, 2 * Real.exp (-(t + 1 / 2) / (7 * α)) :=
          (intervalIntegral.integral_of_le hB_pos.le).symm
      _ = (-14 * α * Real.exp (-(B + 1 / 2) / (7 * α))) -
            (-14 * α * Real.exp (-(0 + 1 / 2) / (7 * α))) := by
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun t : ℝ => -14 * α * Real.exp (-(t + 1 / 2) / (7 * α)))
            (fun t _ => by
              have h1 : HasDerivAt (fun t : ℝ => -(t + 1 / 2) / (7 * α)) (-(1 / (7 * α))) t := by
                have ha := ((hasDerivAt_id t).add_const (1 / 2 : ℝ)).neg.div_const (7 * α)
                exact ha.congr_deriv (by field_simp [hα0.ne'])
              have h2 := (h1.exp).const_mul (-14 * α)
              exact h2.congr_deriv (by field_simp [hα0.ne']; ring))
            (hcont_rhs.intervalIntegrable 0 B)
      _ ≤ 14 * α * Real.exp (-(1 / (14 * α))) := by
          have h0 : -(0 + 1 / 2) / (7 * α) = -(1 / (14 * α)) := by field_simp [hα0.ne']; ring
          rw [h0]
          have hnn : 0 ≤ 14 * α * Real.exp (-(B + 1 / 2) / (7 * α)) := by positivity
          linarith

/-! ### Claim 28: Lemma 8.3 (azuma) -/

def claim_28 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (t : ℕ),
    0 < t → t ≤ Fintype.card X →
    ∀ (c lam : ℝ), 0 < c → 0 < lam →
    ∀ (F : Finset X → ℝ),
      (∀ U ∈ (Finset.univ : Finset X).powersetCard t,
       ∀ V ∈ (Finset.univ : Finset X).powersetCard t,
         (U ∩ V).card = t - 1 → |F U - F V| ≤ c) →
      avg ((Finset.univ : Finset X).powersetCard t)
        (fun U => if lam ≤ |F U - avg ((Finset.univ : Finset X).powersetCard t) F| then (1 : ℝ) else 0) ≤
        2 * Real.exp (-(lam ^ 2) / (2 * c ^ 2 * (t : ℝ)))

lemma cosh_le_exp_half_sq_aux (u : ℝ) : (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
    intro x hx
    have hstep : ∀ z : ℝ, 0 ≤ z → (Real.exp z - Real.exp (-z)) / 2 ≤ z * (Real.exp z + Real.exp (-z)) / 2 := by
      intro z hz
      let h : ℝ → ℝ := fun w => w * (Real.exp w + Real.exp (-w)) / 2 - (Real.exp w - Real.exp (-w)) / 2
      suffices hh : 0 ≤ h z by dsimp [h] at hh; linarith
      have hh0 : h 0 = 0 := by simp [h]
      have hdh : ∀ w : ℝ, HasDerivAt h (w * (Real.exp w - Real.exp (-w)) / 2) w := by
        intro w
        have hneg : HasDerivAt (fun w : ℝ => Real.exp (-w)) (-Real.exp (-w)) w := by
          have := (hasDerivAt_neg w).exp
          exact this.congr_deriv (by ring)
        have h1 : HasDerivAt (fun w : ℝ => w * (Real.exp w + Real.exp (-w)) / 2)
            (((Real.exp w + Real.exp (-w)) + w * (Real.exp w - Real.exp (-w))) / 2) w := by
          have hsum : HasDerivAt (fun w : ℝ => Real.exp w + Real.exp (-w))
              (Real.exp w + -Real.exp (-w)) w := (Real.hasDerivAt_exp w).add hneg
          have ha := (hasDerivAt_id' w).mul hsum
          exact (ha.div_const 2).congr_deriv (by ring)
        have h2 : HasDerivAt (fun w : ℝ => (Real.exp w - Real.exp (-w)) / 2)
            ((Real.exp w + Real.exp (-w)) / 2) w := by
          have hb := (Real.hasDerivAt_exp w).sub hneg
          exact (hb.div_const 2).congr_deriv (by ring)
        exact (h1.sub h2).congr_deriv (by ring)
      have hmono : MonotoneOn h (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun w _ => (hdh w).continuousAt.continuousWithinAt)
          (fun w _ => (hdh w).differentiableAt.differentiableWithinAt)
          (fun w hw => by
            rw [(hdh w).deriv]
            have hw0 : 0 ≤ w := le_of_lt (by simpa [interior_Ici] using hw)
            have hexp : Real.exp (-w) ≤ Real.exp w := Real.exp_le_exp.mpr (by linarith)
            nlinarith)
      rw [← hh0]
      exact hmono (by simp) hz hz
    have hF : Real.exp (-(x ^ 2 / 2)) * ((Real.exp x + Real.exp (-x)) / 2) ≤ 1 := by
      let F : ℝ → ℝ := fun z => Real.exp (-(z ^ 2 / 2)) * ((Real.exp z + Real.exp (-z)) / 2)
      have hF0 : F 0 = 1 := by simp [F]
      have hdF : ∀ z : ℝ, HasDerivAt F
          (Real.exp (-(z ^ 2 / 2)) * ((Real.exp z - Real.exp (-z)) / 2 - z * (Real.exp z + Real.exp (-z)) / 2)) z := by
        intro z
        have hneg : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-z)) z := by
          have := (hasDerivAt_neg z).exp
          exact this.congr_deriv (by ring)
        have h1 : HasDerivAt (fun z : ℝ => Real.exp (-(z ^ 2 / 2)))
            (-z * Real.exp (-(z ^ 2 / 2))) z := by
          have ha : HasDerivAt (fun z : ℝ => -(z ^ 2 / 2)) (-z) z := by
            exact ((hasDerivAt_pow 2 z).div_const 2).neg.congr_deriv (by ring)
          exact ha.exp.congr_deriv (by ring)
        have h2 : HasDerivAt (fun z : ℝ => (Real.exp z + Real.exp (-z)) / 2)
            ((Real.exp z - Real.exp (-z)) / 2) z := by
          have hb := (Real.hasDerivAt_exp z).add hneg
          exact (hb.div_const 2).congr_deriv (by ring)
        exact (h1.mul h2).congr_deriv (by ring)
      have hanti : AntitoneOn F (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun z _ => (hdF z).continuousAt.continuousWithinAt)
          (fun z _ => (hdF z).differentiableAt.differentiableWithinAt)
          (fun z hz => by
            rw [(hdF z).deriv]
            have hz0 : 0 ≤ z := le_of_lt (by simpa [interior_Ici] using hz)
            have hsz := hstep z hz0
            have hexp : 0 ≤ Real.exp (-(z ^ 2 / 2)) := (Real.exp_pos _).le
            nlinarith)
      rw [← hF0]
      exact hanti (by simp) hx hx
    have := mul_le_mul_of_nonneg_left hF (Real.exp_pos (x ^ 2 / 2)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at this
    exact this
  rcases le_total 0 u with hu | hu
  · exact hnonneg u hu
  · have := hnonneg (-u) (by linarith)
    have hsq : (-u) ^ 2 = u ^ 2 := by ring
    rw [neg_neg, hsq, add_comm] at this
    exact this

lemma exp_le_linear_on_symm {c s u : ℝ} (hc : 0 < c) (hu : |u| ≤ c) :
    Real.exp (s * u) ≤
      ((c + u) / (2 * c)) * Real.exp (s * c) + ((c - u) / (2 * c)) * Real.exp (-(s * c)) := by
  have hu1 : -c ≤ u := (abs_le.mp hu).1
  have hu2 : u ≤ c := (abs_le.mp hu).2
  have ha : 0 ≤ (c + u) / (2 * c) := div_nonneg (by linarith) (by linarith)
  have hb : 0 ≤ (c - u) / (2 * c) := div_nonneg (by linarith) (by linarith)
  have hab : (c + u) / (2 * c) + (c - u) / (2 * c) = 1 := by field_simp [hc.ne']; ring
  have hcomb : (c + u) / (2 * c) * (s * c) + (c - u) / (2 * c) * (-(s * c)) = s * u := by
    field_simp [hc.ne']; ring
  have hconv := convexOn_exp.2 (Set.mem_univ (s * c)) (Set.mem_univ (-(s * c))) ha hb hab
  simpa only [smul_eq_mul, hcomb] using hconv

lemma avg_powersetCard_succ {X : Type*} [DecidableEq X] (S : Finset X) (t : ℕ)
    (ht : t + 1 ≤ S.card) (Φ : Finset X → ℝ) :
    avg (S.powersetCard (t + 1)) Φ =
      avg S (fun x => avg ((S.erase x).powersetCard t) (fun B => Φ (insert x B))) := by
  have hSpos : 0 < S.card := by omega
  have hsum : ∑ x ∈ S, ∑ B ∈ (S.erase x).powersetCard t, Φ (insert x B) =
      ((t + 1 : ℕ) : ℝ) * ∑ U ∈ S.powersetCard (t + 1), Φ U := by
    have hpair : ∑ x ∈ S, ∑ B ∈ (S.erase x).powersetCard t, Φ (insert x B) =
        ∑ U ∈ S.powersetCard (t + 1), ∑ x ∈ U, Φ U := by
      have hlhs : ∑ x ∈ S, ∑ B ∈ (S.erase x).powersetCard t, Φ (insert x B) =
          ∑ p ∈ S.sigma (fun x => (S.erase x).powersetCard t), Φ (insert p.1 p.2) :=
        (Finset.sum_sigma S (fun x => (S.erase x).powersetCard t) (fun p => Φ (insert p.1 p.2))).symm
      have hrhs : ∑ U ∈ S.powersetCard (t + 1), ∑ x ∈ U, Φ U =
          ∑ q ∈ (S.powersetCard (t + 1)).sigma (fun U => U), Φ q.1 :=
        (Finset.sum_sigma (S.powersetCard (t + 1)) (fun U => U) (fun q => Φ q.1)).symm
      rw [hlhs, hrhs]
      refine Finset.sum_bij (fun p _ => ⟨insert p.1 p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hxS, hBp⟩
        rcases Finset.mem_powersetCard.mp hBp with ⟨hBsub, hBcard⟩
        have hxB : p.1 ∉ p.2 := fun h => (Finset.notMem_erase p.1 S) (hBsub h)
        refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self p.1 p.2⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyB
          · exact hxS
          · exact Finset.erase_subset p.1 S (hBsub hyB)
        · rw [Finset.card_insert_of_notMem hxB, hBcard]
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_sigma.mp hp₁ with ⟨_, hB₁⟩
        rcases Finset.mem_sigma.mp hp₂ with ⟨_, hB₂⟩
        have hx₁ : p₁.1 ∉ p₁.2 := fun h => (Finset.notMem_erase p₁.1 S) ((Finset.mem_powersetCard.mp hB₁).1 h)
        have hx₂ : p₂.1 ∉ p₂.2 := fun h => (Finset.notMem_erase p₂.1 S) ((Finset.mem_powersetCard.mp hB₂).1 h)
        have h1 : insert p₁.1 p₁.2 = insert p₂.1 p₂.2 := congr_arg Sigma.fst heq
        have h2 : p₁.1 = p₂.1 := by
          have := congr_arg Sigma.snd heq
          simpa using this
        have h3 : p₁.2 = p₂.2 := by
          have := congr_arg (fun s => s.erase p₁.1) h1
          rw [Finset.erase_insert hx₁, h2, Finset.erase_insert hx₂] at this
          exact this
        exact Sigma.ext h2 (by simpa [h2] using h3)
      · intro q hq
        rcases Finset.mem_sigma.mp hq with ⟨hUp, hxU⟩
        rcases Finset.mem_powersetCard.mp hUp with ⟨hUsub, hUcard⟩
        refine ⟨⟨q.2, q.1.erase q.2⟩, Finset.mem_sigma.mpr ⟨hUsub hxU, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩, ?_⟩
        · exact Finset.erase_subset_erase q.2 hUsub
        · rw [Finset.card_erase_of_mem hxU, hUcard]; omega
        · exact Sigma.ext (Finset.insert_erase hxU) (by simp)
      · intro _ _; rfl
    rw [hpair]
    have hconst : ∀ U ∈ S.powersetCard (t + 1), ∑ _x ∈ U, Φ U = ((t + 1 : ℕ) : ℝ) * Φ U := by
      intro U hU
      rw [Finset.sum_const, (Finset.mem_powersetCard.mp hU).2, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
  unfold avg
  have hcard_each : ∀ x ∈ S, ((S.erase x).powersetCard t).card = Nat.choose (S.card - 1) t := by
    intro x hx
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem hx]
  have hcard_tot : (S.powersetCard (t + 1)).card = Nat.choose S.card (t + 1) :=
    Finset.card_powersetCard (t + 1) S
  have hchoose_id : S.card * Nat.choose (S.card - 1) t = (t + 1) * Nat.choose S.card (t + 1) := by
    cases hS : S.card with
    | zero => omega
    | succ m =>
      have h := Nat.add_one_mul_choose_eq m t
      have hm : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hm]
      linarith
  have hpos1 : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSpos
  have hpos2 : (0 : ℝ) < (Nat.choose (S.card - 1) t : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpos3 : (0 : ℝ) < (Nat.choose S.card (t + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos ht)
  have hchoose_r : (S.card : ℝ) * (Nat.choose (S.card - 1) t : ℝ) =
      ((t + 1 : ℕ) : ℝ) * (Nat.choose S.card (t + 1) : ℝ) := by
    exact_mod_cast hchoose_id
  rw [hcard_tot]
  have hrhs_pull : ∑ x ∈ S, (((S.erase x).powersetCard t).card : ℝ)⁻¹ *
        ∑ B ∈ (S.erase x).powersetCard t, Φ (insert x B) =
      (Nat.choose (S.card - 1) t : ℝ)⁻¹ *
        ∑ x ∈ S, ∑ B ∈ (S.erase x).powersetCard t, Φ (insert x B) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => by rw [hcard_each x hx]
  rw [hrhs_pull, hsum]
  field_simp [hpos1.ne', hpos2.ne', hpos3.ne']
  linear_combination hchoose_r * (∑ U ∈ S.powersetCard (t + 1), Φ U)

lemma powersetCard_mgf_bound {X : Type*} [DecidableEq X] (t : ℕ) :
    ∀ (S : Finset X), t ≤ S.card →
    ∀ (c : ℝ), 0 < c →
    ∀ (F : Finset X → ℝ),
      (∀ U ∈ S.powersetCard t, ∀ V ∈ S.powersetCard t, (U ∩ V).card = t - 1 → |F U - F V| ≤ c) →
      ∀ (s : ℝ),
        avg (S.powersetCard t) (fun U => Real.exp (s * (F U - avg (S.powersetCard t) F))) ≤
          Real.exp (s ^ 2 * c ^ 2 * (t : ℝ) / 2) := by
  induction t with
  | zero =>
    intro S _ c _ F _ s
    simp [avg]
  | succ t ih =>
    intro S ht c hc F hlip s
    set μ : ℝ := avg (S.powersetCard (t + 1)) F with hμ_def
    set g : X → ℝ := fun x => avg ((S.erase x).powersetCard t) (fun B => F (insert x B)) with hg_def
    have hμ_eq : μ = avg S g := avg_powersetCard_succ S t ht F
    have havg_split := avg_powersetCard_succ S t ht (fun U => Real.exp (s * (F U - μ)))
    rw [havg_split]
    have hstep_x : ∀ x ∈ S,
        avg ((S.erase x).powersetCard t) (fun B => Real.exp (s * (F (insert x B) - μ))) ≤
          Real.exp (s * (g x - μ)) * Real.exp (s ^ 2 * c ^ 2 * (t : ℝ) / 2) := by
      intro x hx
      have hcard_ex : t ≤ (S.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
      have hlip_x : ∀ B₁ ∈ (S.erase x).powersetCard t, ∀ B₂ ∈ (S.erase x).powersetCard t,
          (B₁ ∩ B₂).card = t - 1 → |F (insert x B₁) - F (insert x B₂)| ≤ c := by
        intro B₁ hB₁ B₂ hB₂ hinter
        rcases Finset.mem_powersetCard.mp hB₁ with ⟨hB₁sub, hB₁c⟩
        rcases Finset.mem_powersetCard.mp hB₂ with ⟨hB₂sub, hB₂c⟩
        have hx₁ : x ∉ B₁ := fun h => (Finset.notMem_erase x S) (hB₁sub h)
        have hx₂ : x ∉ B₂ := fun h => (Finset.notMem_erase x S) (hB₂sub h)
        have hU₁ : insert x B₁ ∈ S.powersetCard (t + 1) := by
          refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_insert_of_notMem hx₁, hB₁c]⟩
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyB
          · exact hx
          · exact Finset.erase_subset x S (hB₁sub hyB)
        have hU₂ : insert x B₂ ∈ S.powersetCard (t + 1) := by
          refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_insert_of_notMem hx₂, hB₂c]⟩
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyB
          · exact hx
          · exact Finset.erase_subset x S (hB₂sub hyB)
        cases t with
        | zero =>
          have h1 : B₁ = ∅ := Finset.card_eq_zero.mp hB₁c
          have h2 : B₂ = ∅ := Finset.card_eq_zero.mp hB₂c
          rw [h1, h2, sub_self, abs_zero]; exact hc.le
        | succ t' =>
          have hcap : insert x B₁ ∩ insert x B₂ = insert x (B₁ ∩ B₂) := by
            ext y; simp only [Finset.mem_inter, Finset.mem_insert]; tauto
          have hx12 : x ∉ B₁ ∩ B₂ := fun h => hx₁ (Finset.mem_inter.mp h).1
          have hcard_cap : (insert x B₁ ∩ insert x B₂).card = (t' + 1) := by
            rw [hcap, Finset.card_insert_of_notMem hx12, hinter]; omega
          exact hlip (insert x B₁) hU₁ (insert x B₂) hU₂ hcard_cap
      have hih_x : avg ((S.erase x).powersetCard t) (fun B => Real.exp (s * (F (insert x B) - g x))) ≤
          Real.exp (s ^ 2 * c ^ 2 * (t : ℝ) / 2) := by
        rw [hg_def]
        exact ih (S.erase x) hcard_ex c hc (fun B => F (insert x B)) hlip_x s
      have hfactor : avg ((S.erase x).powersetCard t) (fun B => Real.exp (s * (F (insert x B) - μ))) =
          Real.exp (s * (g x - μ)) *
            avg ((S.erase x).powersetCard t) (fun B => Real.exp (s * (F (insert x B) - g x))) := by
        unfold avg
        rw [← mul_assoc, mul_comm (Real.exp (s * (g x - μ))), mul_assoc]
        apply congrArg ((((S.erase x).powersetCard t).card : ℝ)⁻¹ * ·)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [← Real.exp_add]
        exact congrArg Real.exp (by ring)
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left hih_x (Real.exp_pos _).le
    have hg_diff : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ c := by
      intro x hx y hy
      by_cases hxy : x = y
      · subst hxy; rw [sub_self, abs_zero]; exact hc.le
      · let swap : Finset X → Finset X := fun B => if y ∈ B then insert x (B.erase y) else B
        have hgy : g y = avg ((S.erase x).powersetCard t) (fun B => F (insert y (swap B))) := by
          rw [hg_def]
          dsimp only
          unfold avg
          have hcard_eq : ((S.erase y).powersetCard t).card = ((S.erase x).powersetCard t).card := by
            rw [Finset.card_powersetCard, Finset.card_powersetCard,
              Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]
          rw [hcard_eq]
          congr 1
          symm
          refine Finset.sum_bij (fun B _ => swap B) ?_ ?_ ?_ ?_
          · intro B hB
            rcases Finset.mem_powersetCard.mp hB with ⟨hBsub, hBc⟩
            have hxB : x ∉ B := fun h => (Finset.notMem_erase x S) (hBsub h)
            dsimp only [swap]
            split_ifs with hyB
            · refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
              · intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact Finset.mem_erase.mpr ⟨hxy, hx⟩
                · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz').1,
                    Finset.erase_subset x S (hBsub (Finset.erase_subset y B hz'))⟩
              · have hxBe : x ∉ B.erase y := fun h => hxB (Finset.erase_subset y B h)
                rw [Finset.card_insert_of_notMem hxBe, Finset.card_erase_of_mem hyB]
                have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨y, hyB⟩
                omega
            · refine Finset.mem_powersetCard.mpr ⟨?_, hBc⟩
              intro z hz
              have hzne : z ≠ y := fun heq => hyB (heq ▸ hz)
              exact Finset.mem_erase.mpr ⟨hzne, Finset.erase_subset x S (hBsub hz)⟩
          · intro B₁ hB₁ B₂ hB₂ heq
            have hx₁ : x ∉ B₁ := fun h => (Finset.notMem_erase x S) ((Finset.mem_powersetCard.mp hB₁).1 h)
            have hx₂ : x ∉ B₂ := fun h => (Finset.notMem_erase x S) ((Finset.mem_powersetCard.mp hB₂).1 h)
            dsimp only [swap] at heq
            by_cases hy₁ : y ∈ B₁ <;> by_cases hy₂ : y ∈ B₂
            · simp only [hy₁, hy₂, ite_true] at heq
              have hx₁e : x ∉ B₁.erase y := fun h => hx₁ (Finset.erase_subset y B₁ h)
              have hx₂e : x ∉ B₂.erase y := fun h => hx₂ (Finset.erase_subset y B₂ h)
              have he : B₁.erase y = B₂.erase y := by
                have := congr_arg (fun s => s.erase x) heq
                simpa [Finset.erase_insert hx₁e, Finset.erase_insert hx₂e] using this
              rw [← Finset.insert_erase hy₁, ← Finset.insert_erase hy₂, he]
            · simp only [hy₁, hy₂, ite_true, ite_false] at heq
              exact absurd (heq ▸ Finset.mem_insert_self x (B₁.erase y)) hx₂
            · simp only [hy₁, hy₂, ite_true, ite_false] at heq
              exact absurd (heq.symm ▸ Finset.mem_insert_self x (B₂.erase y)) hx₁
            · simp only [hy₁, hy₂, ite_false] at heq
              exact heq
          · intro C hC
            rcases Finset.mem_powersetCard.mp hC with ⟨hCsub, hCc⟩
            have hyC : y ∉ C := fun h => (Finset.notMem_erase y S) (hCsub h)
            by_cases hxC : x ∈ C
            · refine ⟨insert y (C.erase x), Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
              · intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
                · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz').1,
                    Finset.erase_subset y S (hCsub (Finset.erase_subset x C hz'))⟩
              · have hyCe : y ∉ C.erase x := fun h => hyC (Finset.erase_subset x C h)
                rw [Finset.card_insert_of_notMem hyCe, Finset.card_erase_of_mem hxC]
                have hCpos : 0 < C.card := Finset.card_pos.mpr ⟨x, hxC⟩
                omega
              · have hyCe : y ∉ C.erase x := fun h => hyC (Finset.erase_subset x C h)
                dsimp only [swap]
                rw [if_pos (Finset.mem_insert_self y _), Finset.erase_insert hyCe,
                  Finset.insert_erase hxC]
            · refine ⟨C, Finset.mem_powersetCard.mpr ⟨?_, hCc⟩, ?_⟩
              · intro z hz
                have hzne : z ≠ x := fun heq => hxC (heq ▸ hz)
                exact Finset.mem_erase.mpr ⟨hzne, Finset.erase_subset y S (hCsub hz)⟩
              · dsimp only [swap]; rw [if_neg hyC]
          · intro _ _; rfl
        rw [hgy, hg_def]
        unfold avg
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        have hPpos : 0 < ((S.erase x).powersetCard t).card := by
          rw [Finset.card_powersetCard, Finset.card_erase_of_mem hx]
          exact Nat.choose_pos (by omega)
        have hPposR : (0 : ℝ) < (((S.erase x).powersetCard t).card : ℝ) := Nat.cast_pos.mpr hPpos
        have hterm_le : ∀ B ∈ (S.erase x).powersetCard t,
            |F (insert x B) - F (insert y (swap B))| ≤ c := by
          intro B hB
          rcases Finset.mem_powersetCard.mp hB with ⟨hBsub, hBc⟩
          have hxB : x ∉ B := fun h => (Finset.notMem_erase x S) (hBsub h)
          dsimp only [swap]
          by_cases hyB : y ∈ B
          · rw [if_pos hyB]
            have hseteq : insert y (insert x (B.erase y)) = insert x B := by
              rw [Finset.insert_comm, Finset.insert_erase hyB]
            rw [hseteq, sub_self, abs_zero]; exact hc.le
          · rw [if_neg hyB]
            have hUx : insert x B ∈ S.powersetCard (t + 1) := by
              refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_insert_of_notMem hxB, hBc]⟩
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hzB
              · exact hx
              · exact Finset.erase_subset x S (hBsub hzB)
            have hUy : insert y B ∈ S.powersetCard (t + 1) := by
              refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_insert_of_notMem hyB, hBc]⟩
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hzB
              · exact hy
              · exact Finset.erase_subset x S (hBsub hzB)
            have hcap : insert x B ∩ insert y B = B := by
              ext z; simp only [Finset.mem_inter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hz, h2 | hz2⟩
                · exact absurd h2 hxy
                · exact hz2
                · exact hz
                · exact hz
              · intro hz; exact ⟨Or.inr hz, Or.inr hz⟩
            have hcap_c : (insert x B ∩ insert y B).card = t := by rw [hcap, hBc]
            exact hlip (insert x B) hUx (insert y B) hUy (by simpa using hcap_c)
        calc (((S.erase x).powersetCard t).card : ℝ)⁻¹ *
              |∑ B ∈ (S.erase x).powersetCard t, (F (insert x B) - F (insert y (swap B)))|
            ≤ (((S.erase x).powersetCard t).card : ℝ)⁻¹ *
              ∑ B ∈ (S.erase x).powersetCard t, |F (insert x B) - F (insert y (swap B))| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                  (inv_nonneg.mpr hPposR.le)
          _ ≤ (((S.erase x).powersetCard t).card : ℝ)⁻¹ *
              ∑ _B ∈ (S.erase x).powersetCard t, c :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le)
                  (inv_nonneg.mpr hPposR.le)
          _ = c := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hPposR.ne']
    have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hg_bd : ∀ x ∈ S, |g x - μ| ≤ c := by
      intro x hx
      rw [hμ_eq]
      unfold avg
      have hrew : g x - (S.card : ℝ)⁻¹ * ∑ y ∈ S, g y =
          (S.card : ℝ)⁻¹ * ∑ y ∈ S, (g x - g y) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        field_simp [hSpos.ne']
      rw [hrew, abs_mul, abs_of_nonneg (inv_nonneg.mpr hSpos.le)]
      calc (S.card : ℝ)⁻¹ * |∑ y ∈ S, (g x - g y)|
          ≤ (S.card : ℝ)⁻¹ * ∑ y ∈ S, |g x - g y| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hSpos.le)
        _ ≤ (S.card : ℝ)⁻¹ * ∑ _y ∈ S, c :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => hg_diff x hx y hy)
              (inv_nonneg.mpr hSpos.le)
        _ = c := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hSpos.ne']
    have hstep_g : avg S (fun x => Real.exp (s * (g x - μ))) ≤ Real.exp (s ^ 2 * c ^ 2 / 2) := by
      unfold avg
      have hlin : ∑ x ∈ S, Real.exp (s * (g x - μ)) ≤
          ∑ x ∈ S, (((c + (g x - μ)) / (2 * c)) * Real.exp (s * c) +
            ((c - (g x - μ)) / (2 * c)) * Real.exp (-(s * c))) :=
        Finset.sum_le_sum fun x hx => exp_le_linear_on_symm hc (hg_bd x hx)
      have hzero_sum : ∑ x ∈ S, (g x - μ) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hμ_eq]
        unfold avg
        field_simp [hSpos.ne']
        ring
      have hsum_eval : ∑ x ∈ S, (((c + (g x - μ)) / (2 * c)) * Real.exp (s * c) +
            ((c - (g x - μ)) / (2 * c)) * Real.exp (-(s * c))) =
          (S.card : ℝ) * ((Real.exp (s * c) + Real.exp (-(s * c))) / 2) := by
        have h1 : ∀ x : X,
            ((c + (g x - μ)) / (2 * c)) * Real.exp (s * c) +
              ((c - (g x - μ)) / (2 * c)) * Real.exp (-(s * c)) =
            (Real.exp (s * c) + Real.exp (-(s * c))) / 2 +
              ((Real.exp (s * c) - Real.exp (-(s * c))) / (2 * c)) * (g x - μ) := by
          intro x; field_simp [hc.ne']; ring
        simp_rw [h1]
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hzero_sum,
          mul_zero, add_zero]
      calc (S.card : ℝ)⁻¹ * ∑ x ∈ S, Real.exp (s * (g x - μ))
          ≤ (S.card : ℝ)⁻¹ * ((S.card : ℝ) * ((Real.exp (s * c) + Real.exp (-(s * c))) / 2)) := by
            gcongr; linarith
        _ = (Real.exp (s * c) + Real.exp (-(s * c))) / 2 := by field_simp [hSpos.ne']
        _ ≤ Real.exp ((s * c) ^ 2 / 2) := cosh_le_exp_half_sq_aux (s * c)
        _ = Real.exp (s ^ 2 * c ^ 2 / 2) := by congr 1; ring
    have hmain : avg S (fun x => avg ((S.erase x).powersetCard t) (fun B => Real.exp (s * (F (insert x B) - μ)))) ≤
        avg S (fun x => Real.exp (s * (g x - μ))) * Real.exp (s ^ 2 * c ^ 2 * (t : ℝ) / 2) := by
      unfold avg
      rw [mul_assoc, Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep_x) (inv_nonneg.mpr hSpos.le)
    calc avg S (fun x => avg ((S.erase x).powersetCard t) (fun B => Real.exp (s * (F (insert x B) - μ))))
        ≤ avg S (fun x => Real.exp (s * (g x - μ))) * Real.exp (s ^ 2 * c ^ 2 * (t : ℝ) / 2) := hmain
      _ ≤ Real.exp (s ^ 2 * c ^ 2 / 2) * Real.exp (s ^ 2 * c ^ 2 * (t : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hstep_g (Real.exp_pos _).le
      _ = Real.exp (s ^ 2 * c ^ 2 * ((t + 1 : ℕ) : ℝ) / 2) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

theorem prove_claim_28 : claim_28 := by
  classical
  intro X _ _ t ht0 htX c lam hc hlam F hlip
  let P := (Finset.univ : Finset X).powersetCard t
  let μ : ℝ := avg P F
  have hcard_le : t ≤ (Finset.univ : Finset X).card := by simpa using htX
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by
    have : 0 < P.card := by
      dsimp [P]; rw [Finset.card_powersetCard]; exact Nat.choose_pos hcard_le
    exact Nat.cast_pos.mpr this
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht0
  have honeside : ∀ (sign : ℝ), |sign| = 1 →
      avg P (fun U => if lam ≤ sign * (F U - μ) then (1 : ℝ) else 0) ≤
        Real.exp (-(lam ^ 2) / (2 * c ^ 2 * (t : ℝ))) := by
    intro sign hsign
    let s : ℝ := sign * (lam / (c ^ 2 * (t : ℝ)))
    have hs2 : s ^ 2 = lam ^ 2 / (c ^ 2 * (t : ℝ)) ^ 2 := by
      dsimp [s]
      rw [mul_pow, show sign ^ 2 = 1 by rw [← sq_abs, hsign]; norm_num, one_mul, div_pow]
    have hmgf := powersetCard_mgf_bound t Finset.univ hcard_le c hc F hlip s
    have hmarkov : Real.exp (lam ^ 2 / (c ^ 2 * (t : ℝ))) *
        avg P (fun U => if lam ≤ sign * (F U - μ) then (1 : ℝ) else 0) ≤
        avg P (fun U => Real.exp (s * (F U - μ))) := by
      unfold avg
      rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun U _ => ?_) (inv_nonneg.mpr hPpos.le)
      split_ifs with hU
      · rw [mul_one]
        apply Real.exp_le_exp.mpr
        have heq : s * (F U - μ) = (lam / (c ^ 2 * (t : ℝ))) * (sign * (F U - μ)) := by
          dsimp [s]; ring
        rw [heq]
        have hpos_coef : 0 ≤ lam / (c ^ 2 * (t : ℝ)) := by positivity
        have := mul_le_mul_of_nonneg_left hU hpos_coef
        have hsq : lam / (c ^ 2 * (t : ℝ)) * lam = lam ^ 2 / (c ^ 2 * (t : ℝ)) := by ring
        linarith
      · rw [mul_zero]; exact (Real.exp_pos _).le
    have hcomb := hmarkov.trans hmgf
    have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-(lam ^ 2 / (c ^ 2 * (t : ℝ))))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hmul
    refine hmul.trans (Real.exp_le_exp.mpr ?_)
    rw [hs2]
    have hden : c ^ 2 * (t : ℝ) ≠ 0 := by positivity
    have heq : -(lam ^ 2 / (c ^ 2 * (t : ℝ))) +
          lam ^ 2 / (c ^ 2 * (t : ℝ)) ^ 2 * c ^ 2 * (t : ℝ) / 2 =
        -(lam ^ 2) / (2 * c ^ 2 * (t : ℝ)) := by
      field_simp [hc.ne', htpos.ne']; ring
    exact heq.le
  have hsplit : avg P (fun U => if lam ≤ |F U - μ| then (1 : ℝ) else 0) ≤
      avg P (fun U => if lam ≤ (1 : ℝ) * (F U - μ) then (1 : ℝ) else 0) +
      avg P (fun U => if lam ≤ (-1 : ℝ) * (F U - μ) then (1 : ℝ) else 0) := by
    unfold avg
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun U _ => ?_) (inv_nonneg.mpr hPpos.le)
    by_cases hU : lam ≤ |F U - μ|
    · rw [if_pos hU]
      rcases le_abs.mp hU with h1 | h2
      · rw [if_pos (by linarith)]; split_ifs <;> norm_num
      · rw [if_pos (show lam ≤ (-1 : ℝ) * (F U - μ) by linarith)]; split_ifs <;> norm_num
    · rw [if_neg hU]; split_ifs <;> norm_num
  have h1 := honeside 1 (by norm_num)
  have h2 := honeside (-1) (by norm_num)
  linarith

/-! ### Claim 29: Lemma 8.4 (L1Diff) -/

def claim_29 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (k : ℕ) (hk : 2 ≤ k)
    (S : Finset (Fin k → X)),
    IsHomogeneous S →
    ∀ (σ : ℕ), 0 < σ →
    (∀ x y : X, (S_1_k S hk x y).card = 0 ∨ (S_1_k S hk x y).card = σ) →
    (∀ x y : X, (K_set S hk x).card = (K_set S hk y).card) →
    ∀ (p α : ℝ), 0 < p → p ≤ 1 → 0 < α → α ≤ 1 →
    ∀ (μ : Fin k → X → ℝ),
      (∀ i x, 0 ≤ μ i x) →
      (∀ x, conv S ⟨0, by omega⟩
        (fun i => if i = ⟨k - 1, by omega⟩ then (fun _ => 1) else μ i) x ≤ 3 / 2) →
      (∀ x, conv S ⟨k - 1, by omega⟩
        (fun i => if i = ⟨0, by omega⟩ then (fun _ => 1) else μ i) x ≤ 3 / 2) →
      (∀ x y, W_fn S hk μ x y ≤ α * p * ((K_set S hk x).card : ℝ)) →
      let η : ℝ := 28 * α * Real.exp (-(1 / (14 * α)))
      binomProb p (fun U =>
        η < L1Norm (fun x =>
          conv S ⟨0, by omega⟩ (fun i => if i = ⟨k - 1, by omega⟩ then assocMeas p U else μ i) x -
          cappedConv S ⟨0, by omega⟩ (fun i => if i = ⟨k - 1, by omega⟩ then assocMeas p U else μ i) x)) ≤
        2 * (Fintype.card X : ℝ) * Real.exp (-(η ^ 2 * p * (Fintype.card X : ℝ) / 144)) +
          2 * Real.exp (-(p * (Fintype.card X : ℝ) / 4))

/-! ### Claim 30: Lemma 8.5 (ExtraCondHyper) -/

def claim_30 : Prop :=
  ∀ (r v k : ℕ) (edges : Fin k → Finset (Fin v)) (hbal : IsStrictlyRBalanced r v k edges),
    ∀ (α A : ℝ), 0 < α → 0 < A →
    ∃ (c C0 : ℝ) (n0 : ℕ), 0 < c ∧ 0 < C0 ∧
      ∀ (n : ℕ), n0 ≤ n → 0 < n →
        let S := labelledHypergraphCopies r n v k edges hbal.2.2.2.1
        ∀ (C : ℝ), C0 ≤ C → C ≤ (n : ℝ) ^ c →
          let p : ℝ := C * (n : ℝ) ^ (-(1 / mR r v k))
          p ≤ 1 →
          1 - (n : ℝ) ^ (-A) ≤
            multiBinomProb (m := k) p (fun U =>
              ∀ x y, W_fn S hbal.2.2.1 (fun i => assocMeas p (U i)) x y ≤
                α * p * ((K_set S hbal.2.2.1 x).card : ℝ))

/-! ### Claim 31: Lemma 8.7 (ExtraCondHyper2) -/

def claim_31 : Prop :=
  ∀ (r v k : ℕ) (edges : Fin k → Finset (Fin v)) (hbal : IsStrictlyRBalanced r v k edges),
    ∀ (α c : ℝ), 0 < α → 0 < c →
    ∃ (b B : ℝ) (n0 : ℕ), 0 < b ∧ 0 < B ∧
      ∀ (n : ℕ), n0 ≤ n → 0 < n →
        let S := labelledHypergraphCopies r n v k edges hbal.2.2.2.1
        ∀ (C : ℝ), (n : ℝ) ^ c ≤ C →
          let p : ℝ := C * (n : ℝ) ^ (-(1 / mR r v k))
          p ≤ 1 →
          1 - 2 * (n : ℝ) ^ v * Real.exp (-(B * (n : ℝ) ^ b)) ≤
            multiBinomProb (m := k) p (fun U =>
              ∀ x y, W_fn S hbal.2.2.1 (fun i => assocMeas p (U i)) x y ≤
                α * p * ((K_set S hbal.2.2.1 x).card : ℝ))

/-! ### Claim 32: Theorem 10.1 (Varnavides) -/

def claim_32 : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (δ : ℝ), 0 < δ →
    ∃ (n0 : ℕ) (c : ℝ), 0 < c ∧
      ∀ (n : ℕ) (hp : Nat.Prime n), n0 ≤ n →
        letI : NeZero n := ⟨hp.ne_zero⟩
        ∀ (B : Finset (ZMod n)),
          δ * (n : ℝ) ≤ (B.card : ℝ) →
          c * (n : ℝ) ^ 2 ≤
            (((Finset.univ : Finset (ZMod n × ZMod n)).filter
              (fun p => p.2 ≠ 0 ∧ ∀ j : Fin k, p.1 + (j.val : ZMod n) * p.2 ∈ B)).card : ℝ)

/-! ### Claim 33: Corollary 10.6 (ZnPolySzem) -/

def claim_33 : Prop :=
  ∀ (k r : ℕ), 0 < k → 0 < r → ∀ (δ : ℝ), 0 < δ →
    ∃ (n0 : ℕ) (c : ℝ), 0 < c ∧
      ∀ (n : ℕ) (hn : 0 < n), n0 ≤ n →
        letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
        ∀ (B : Finset (ZMod n)),
          δ * (n : ℝ) ≤ (B.card : ℝ) →
          c * (n : ℝ) ^ (1 + (r : ℝ)⁻¹) ≤
            ((((Finset.univ : Finset (ZMod n)) ×ˢ Finset.Icc 1 n).filter
              (fun p => (p.2 : ℝ) ≤ ((n : ℝ) / (k : ℝ)) ^ ((r : ℝ)⁻¹) ∧
                ∀ j : Fin k, p.1 + ((j.val * p.2 ^ r : ℕ) : ZMod n) ∈ B)).card : ℝ)

/-! ### Claim 34: Theorem 10.14 (triangleremoval) -/

def claim_34 : Prop :=
  ∀ (a : ℝ), 0 < a → ∃ (K : ℕ), 0 < K ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∃ (k : ℕ) (part : Fin k → Finset V) (P : Finset (Fin k × Fin k)),
        0 < k ∧ k ≤ K ∧
        (∀ v : V, ∃! i : Fin k, v ∈ part i) ∧
        (∀ i : Fin k, (part i).card = Nat.floor ((Fintype.card V : ℝ) / (k : ℝ)) ∨
          (part i).card = Nat.ceil ((Fintype.card V : ℝ) / (k : ℝ))) ∧
        (∀ i : Fin k, (i, i) ∈ P) ∧
        let E : Finset (Sym2 V) := P.biUnion (fun q => edgesBetween G (part q.1) (part q.2))
        (E.card : ℝ) ≤ a * (Fintype.card V : ℝ) ^ 2 ∧
        ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
          (∀ u v, G'.Adj u v ↔ G.Adj u v ∧ s(u, v) ∉ E) →
          ∀ h i j : Fin k,
            (edgesBetween G' (part h) (part i)).Nonempty →
            (edgesBetween G' (part i) (part j)).Nonempty →
            (edgesBetween G' (part h) (part j)).Nonempty →
            a ^ 3 * ((part h).card : ℝ) * ((part i).card : ℝ) * ((part j).card : ℝ) / 128 ≤
              (((part h ×ˢ (part i ×ˢ part j)).filter
                (fun t => G'.Adj t.1 t.2.1 ∧ G'.Adj t.2.1 t.2.2 ∧ G'.Adj t.1 t.2.2)).card : ℝ)

/-! ### Claim 35: Theorem 10.17 (simplexremoval) -/

def claim_35 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (a : ℝ), 0 < a →
    ∃ (K : ℕ) (cK : ℝ), 0 < K ∧ 0 < cK ∧
      ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
        (∀ e ∈ H, e.card = k) →
        ∃ (m : ℕ) (J : Fin m → Finset (Finset (Fin n))) (P : Finset (Fin k → Fin m)),
          m ≤ K ∧
          (∀ i, ∀ f ∈ J i, f.card = k - 1) ∧
          (∀ f : Finset (Fin n), f.card = k - 1 → ∃! i : Fin m, f ∈ J i) ∧
          (∀ i j : Fin m, (J i).card ≤ 2 * (J j).card) ∧
          (∀ t : Fin k → Fin m, ¬ Function.Injective t → t ∈ P) ∧
          let E : Finset (Finset (Fin n)) := P.biUnion (fun t => hyperEdgesIn H J t)
          (E.card : ℝ) ≤ a * (n : ℝ) ^ k ∧
          let H' : Finset (Finset (Fin n)) := H \ E
          ∀ (Juv : Fin (k + 1) → Fin (k + 1) → Fin m),
            (∀ u v, Juv u v = Juv v u) →
            (∀ u : Fin (k + 1),
              (hyperEdgesIn H' J (fun i : Fin k => Juv u (u.succAbove i))).Nonempty) →
            (1 / 2 : ℝ) * (a / 4) ^ (k + 1) * cK * (n : ℝ) ^ (k + 1) ≤
              (((Finset.univ : Finset (Fin (k + 1) → Fin n)).filter
                (fun x => Function.Injective x ∧
                  ∀ u : Fin (k + 1),
                    Finset.univ.image (fun i : Fin k => x (u.succAbove i)) ∈
                      hyperEdgesIn H' J (fun i : Fin k => Juv u (u.succAbove i)))).card : ℝ)

/-! ### Claim 36: Theorem 10.22 (RobustStab) -/

def claim_36 : Prop :=
  ∀ (δ : ℝ), 0 < δ →
  ∀ (vH : ℕ) (H : SimpleGraph (Fin vH)) [DecidableRel H.Adj],
    (3 : ℕ∞) ≤ H.chromaticNumber →
    ∃ (ε : ℝ), 0 < ε ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (((Finset.univ : Finset (Fin vH ↪ Fin n)).filter
          (fun φ => ∀ u v, H.Adj u v → G.Adj (φ u) (φ v))).card : ℝ) ≤
          ε * (n : ℝ) ^ vH →
        (1 - 1 / ((H.chromaticNumber.toNat : ℝ) - 1) - ε) * (Nat.choose n 2 : ℝ) ≤
          (G.edgeFinset.card : ℝ) →
        ∃ (G' : SimpleGraph (Fin n)) (_ : DecidableRel G'.Adj),
          G' ≤ G ∧
          ((G.edgeFinset \ G'.edgeFinset).card : ℝ) ≤ δ * (n : ℝ) ^ 2 ∧
          G'.Colorable (H.chromaticNumber.toNat - 1)

def cycle5Graph : SimpleGraph (Fin 5) where
  Adj i j := (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by fin_cases i <;> simp at h⟩

instance : DecidableRel cycle5Graph.Adj := fun i j => by
  unfold cycle5Graph; infer_instance

theorem refute_claim_36 : ¬ claim_36 := by
  intro hmain
  have hχ : (3 : ℕ∞) ≤ (⊤ : SimpleGraph (Fin 3)).chromaticNumber := by
    rw [SimpleGraph.chromaticNumber_top]; simp
  obtain ⟨ε, hε, hG⟩ := hmain (1 / 100) (by norm_num) 3 (⊤ : SimpleGraph (Fin 3)) hχ
  have hno_tri : ((Finset.univ : Finset (Fin 3 ↪ Fin 5)).filter
      (fun φ => ∀ u v : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u v →
        cycle5Graph.Adj (φ u) (φ v))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro φ _ hhom
    have h01 : cycle5Graph.Adj (φ 0) (φ 1) := hhom 0 1 (by decide)
    have h12 : cycle5Graph.Adj (φ 1) (φ 2) := hhom 1 2 (by decide)
    have h02 : cycle5Graph.Adj (φ 0) (φ 2) := hhom 0 2 (by decide)
    generalize φ 0 = a at h01 h02
    generalize φ 1 = b at h01 h12
    generalize φ 2 = c at h12 h02
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [cycle5Graph] at h01 h12 h02
  have hedges : cycle5Graph.edgeFinset.card = 5 := by decide
  have hχnat : (⊤ : SimpleGraph (Fin 3)).chromaticNumber.toNat = 3 := by
    rw [SimpleGraph.chromaticNumber_top]; simp
  have h1 : (((Finset.univ : Finset (Fin 3 ↪ Fin 5)).filter
      (fun φ => ∀ u v : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u v →
        cycle5Graph.Adj (φ u) (φ v))).card : ℝ) ≤ ε * (5 : ℝ) ^ 3 := by
    rw [hno_tri]; simp; positivity
  have h2 : (1 - 1 / (((⊤ : SimpleGraph (Fin 3)).chromaticNumber.toNat : ℝ) - 1) - ε) *
      (Nat.choose 5 2 : ℝ) ≤ (cycle5Graph.edgeFinset.card : ℝ) := by
    rw [hχnat, hedges]
    have hc52 : Nat.choose 5 2 = 10 := by decide
    rw [hc52]; norm_num; linarith
  obtain ⟨G', instG', hle, hrem, hcol⟩ := hG 5 cycle5Graph h1 h2
  have hrem0 : (cycle5Graph.edgeFinset \ G'.edgeFinset).card = 0 := by
    have hltR : ((cycle5Graph.edgeFinset \ G'.edgeFinset).card : ℝ) < (1 : ℕ) := by
      have : (1 / 100 : ℝ) * (5 : ℝ) ^ 2 < 1 := by norm_num
      push_cast; linarith
    have hltN : (cycle5Graph.edgeFinset \ G'.edgeFinset).card < 1 := Nat.cast_lt.mp hltR
    omega
  have heq : G' = cycle5Graph := by
    have hsub1 : cycle5Graph.edgeFinset ⊆ G'.edgeFinset := Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp hrem0)
    ext u v
    constructor
    · exact fun h => hle h
    · intro huv
      have hmem : s(u, v) ∈ cycle5Graph.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      exact SimpleGraph.mem_edgeFinset.mp (hsub1 hmem)
  rw [heq, hχnat] at hcol
  obtain ⟨f⟩ := hcol
  have h01 : f 0 ≠ f 1 := f.valid (by simp [cycle5Graph])
  have h12 : f 1 ≠ f 2 := f.valid (by simp [cycle5Graph])
  have h23 : f 2 ≠ f 3 := f.valid (by simp [cycle5Graph])
  have h34 : f 3 ≠ f 4 := f.valid (by simp [cycle5Graph])
  have h40 : f 4 ≠ f 0 := f.valid (by simp [cycle5Graph])
  generalize f 0 = c0 at h01 h40
  generalize f 1 = c1 at h01 h12
  generalize f 2 = c2 at h12 h23
  generalize f 3 = c3 at h23 h34
  generalize f 4 = c4 at h34 h40
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> fin_cases c4 <;>
    simp at h01 h12 h23 h34 h40

end Audit.A3450
