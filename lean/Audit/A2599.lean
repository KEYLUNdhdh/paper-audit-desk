import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A2599

open MeasureTheory RCLike
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal BigOperators MeasureTheory

noncomputable def auditInner (K : Type) [RCLike K] {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace K E] (x y : E) : K :=
  inner K y x

noncomputable def auditGap (K : Type) [RCLike K] {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace K E] (x y : E) : ℝ :=
  ‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖auditInner K x y‖ ^ 2

theorem audit_scalar (K : Type) [RCLike K] (u v : K) :
    re (u * conj v) ≤ (1 / 4 : ℝ) * ‖u + v‖ ^ 2 := by
  have h := normSq_nonneg (u - v)
  simp only [normSq_sub, normSq_add, ← normSq_eq_def'] at *
  linarith

theorem audit_inner_expand (K : Type) [RCLike K] {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace K E] (a A : K) (x y : E) :
    auditInner K (A • y - x) (x - a • y) =
      A * conj (auditInner K x y) - (↑(‖x‖ ^ 2) : K) -
        A * conj a * (↑(‖y‖ ^ 2) : K) + conj a * auditInner K x y := by
  unfold auditInner
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_self_eq_norm_sq_to_K, ← map_pow]
  rw [← inner_conj_symm (𝕜 := K) x y]
  ring

theorem audit_midpoint (K : Type) [RCLike K] {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace K E] (a A : K) (x y : E) :
    (0 ≤ re (auditInner K (A • y - x) (x - a • y))) ↔
      ‖x - ((a + A) / 2) • y‖ ≤ (1 / 2 : ℝ) * ‖A - a‖ * ‖y‖ := by
  let c : K := (a + A) / 2
  let d : K := (A - a) / 2
  let X := x - c • y
  let Y := d • y
  have hA : A = d + c := by dsimp [c, d]; ring
  have ha : a = c - d := by dsimp [c, d]; ring
  have h₁ : A • y - x = Y - X := by
    rw [hA, add_smul]
    dsimp [X, Y]
    abel
  have h₂ : x - a • y = Y + X := by
    rw [ha, sub_smul]
    dsimp [X, Y]
    abel
  have hnorm : ‖Y‖ = (1 / 2 : ℝ) * ‖A - a‖ * ‖y‖ := by
    dsimp [Y, d]
    rw [norm_smul, norm_div]
    norm_num [div_eq_mul_inv, mul_comm]
  change (0 ≤ re (auditInner K (A • y - x) (x - a • y))) ↔
    ‖X‖ ≤ (1 / 2 : ℝ) * ‖A - a‖ * ‖y‖
  rw [h₁, h₂, ← hnorm]
  have hexpand : re (auditInner K (Y - X) (Y + X)) = ‖Y‖ ^ 2 - ‖X‖ ^ 2 := by
    unfold auditInner
    rw [inner_add_left, inner_sub_right Y Y X, inner_sub_right X Y X]
    simp only [map_add, map_sub, inner_self_eq_norm_sq, inner_re_symm (𝕜 := K) Y X]
    ring
  rw [hexpand]
  constructor <;> intro h
  · by_contra hbad
    have hh := mul_pos (sub_pos.mpr (lt_of_not_ge hbad))
      (add_pos_of_pos_of_nonneg (lt_of_le_of_lt (norm_nonneg Y) (lt_of_not_ge hbad)) (norm_nonneg Y))
    nlinarith only [h, hh]
  · have hh := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (norm_nonneg Y) (norm_nonneg X))
    nlinarith only [hh]

theorem audit_bound (K : Type) [RCLike K] {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace K E] (a A : K) (x y : E)
    (h : 0 ≤ re (auditInner K (A • y - x) (x - a • y))) :
    0 ≤ auditGap K x y ∧ auditGap K x y ≤
      (1 / 4 : ℝ) * ‖A - a‖ ^ 2 * ‖y‖ ^ 4 := by
  constructor
  · unfold auditGap auditInner
    have hCS := norm_inner_le_norm (𝕜 := K) y x
    have hp := mul_nonneg (sub_nonneg.mpr hCS)
      (add_nonneg (mul_nonneg (norm_nonneg y) (norm_nonneg x)) (norm_nonneg (inner K y x)))
    nlinarith only [hp]
  · let z := auditInner K x y
    let q : K := (↑(‖y‖ ^ 2) : K)
    let u := A * q - z
    let v := z - a * q
    have heq : re (u * conj v) -
        ‖y‖ ^ 2 * re (auditInner K (A • y - x) (x - a • y)) = auditGap K x y := by
      rw [audit_inner_expand K a A x y]
      change re ((A * q - z) * conj (z - a * q)) -
        ‖y‖ ^ 2 * re (A * conj z - (↑(‖x‖ ^ 2) : K) - A * conj a * q + conj a * z) =
          ‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖z‖ ^ 2
      simp only [q, map_sub, map_mul, map_add, mul_re, mul_im, conj_re, conj_im,
        ofReal_re, ofReal_im, ← normSq_eq_def', normSq_apply]
      ring
    have huv : u + v = (A - a) * q := by dsimp [u, v]; ring
    have hs := audit_scalar K u v
    rw [huv, norm_mul] at hs
    simp only [q, norm_ofReal, abs_of_nonneg (sq_nonneg ‖y‖)] at hs
    have hn := mul_nonneg (sq_nonneg ‖y‖) h
    nlinarith only [heq, hs, hn]

def claim_1 : Prop :=
  ∀ (K : Type) [RCLike K],
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace K E] (a A : K) (x y : E),
      ((0 ≤ re (auditInner K (A • y - x) (x - a • y))) ↔
        ‖x - ((a + A) / 2) • y‖ ≤ (1 / 2 : ℝ) * ‖A - a‖ * ‖y‖) ∧
      ((0 ≤ re (auditInner K (A • y - x) (x - a • y))) →
        0 ≤ auditGap K x y ∧ auditGap K x y ≤ (1 / 4 : ℝ) * ‖A - a‖ ^ 2 * ‖y‖ ^ 4)) ∧
    (∀ C : ℝ,
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace K E] (a A : K) (x y : E),
        0 ≤ re (auditInner K (A • y - x) (x - a • y)) →
          auditGap K x y ≤ C * ‖A - a‖ ^ 2 * ‖y‖ ^ 4) → (1 / 4 : ℝ) ≤ C)

theorem prove_claim_1 : claim_1 := by
  intro K _
  constructor
  · intro E _ _ a A x y
    exact ⟨audit_midpoint K a A x y, audit_bound K a A x y⟩
  · intro C h
    let x : EuclideanSpace K (Fin 2) := EuclideanSpace.single 0 1
    let y : EuclideanSpace K (Fin 2) := EuclideanSpace.single 1 1
    have hx : ‖x‖ = 1 := by simp [x]
    have hy : ‖y‖ = 1 := by simp [y]
    have hxy : inner K x y = 0 := by simp [x, y, EuclideanSpace.inner_single_left]
    have hyx : inner K y x = 0 := by simp [x, y, EuclideanSpace.inner_single_left]
    have hcond : 0 ≤ re (auditInner K ((1 : K) • y - x) (x - (-1 : K) • y)) := by
      unfold auditInner
      simp [inner_add_left, inner_sub_right, hxy, hyx, inner_self_eq_norm_sq_to_K, hx, hy]
    have hh := h (EuclideanSpace K (Fin 2)) (-1) 1 x y hcond
    have hn : ‖(1 : K) - (-1)‖ = 2 := by
      rw [show (1 : K) - (-1) = 2 by ring, RCLike.norm_two]
    simp only [auditGap, auditInner, hx, hy, hyx, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0),
      one_pow, mul_one, sub_zero, hn] at hh
    linarith

noncomputable def auditPrinted (K : Type) [RCLike K] {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace K E] (a A : K) (x y : E) : ℝ :=
  re ((A * (↑(‖y‖ ^ 2) : K) - (↑‖auditInner K x y‖ : K)) *
    (conj (auditInner K x y) - conj a * (↑(‖y‖ ^ 2) : K)))

def claim_2 : Prop :=
  ∀ (K : Type) [RCLike K] (E : Type) [NormedAddCommGroup E] [InnerProductSpace K E]
    (a A : K) (x y : E),
    auditPrinted K a A x y - ‖y‖ ^ 2 * re (auditInner K (A • y - x) (x - a • y)) =
      auditGap K x y

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have hh := h ℝ ℝ 0 0 (-1) 1
  norm_num [auditPrinted, auditGap, auditInner, RCLike.re_to_real, RCLike.conj_to_real, real_inner_comm,
    Real.inner_apply, Real.norm_eq_abs] at hh

def claim_3 : Prop :=
  ∀ (K : Type) [RCLike K] (E : Type) [NormedAddCommGroup E] [InnerProductSpace K E]
    (a A : K) (x y : E), 0 ≤ re (auditInner K (A • y - x) (x - a • y)) →
      auditGap K x y ≤ auditPrinted K a A x y

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have hh := h ℝ ℝ (-2) 0 (-1) 1 (by
    norm_num [auditInner, RCLike.re_to_real, RCLike.conj_to_real, Real.inner_apply])
  norm_num [auditPrinted, auditGap, auditInner, RCLike.re_to_real, RCLike.conj_to_real, Real.inner_apply,
    Real.norm_eq_abs] at hh

def claim_4 : Prop :=
  ∀ (K : Type) [RCLike K] (u v : K), re (u * conj v) ≤ (1 / 4 : ℝ) * ‖u + v‖ ^ 2

theorem prove_claim_4 : claim_4 := audit_scalar

def claim_5 : Prop :=
  ∀ (K : Type) [RCLike K] (E : Type) [NormedAddCommGroup E] [InnerProductSpace K E]
    (a A : K) (x y : E), 0 ≤ re (auditInner K (A • y - x) (x - a • y)) →
      auditPrinted K a A x y ^ 2 ≤ (1 / 4 : ℝ) * ‖A - a‖ ^ 2 * ‖y‖ ^ 4

theorem refute_claim_5 : ¬ claim_5 := by
  intro h
  have hh := h ℝ ℝ (-2) 2 0 1 (by
    norm_num [auditInner, RCLike.re_to_real, RCLike.conj_to_real, Real.inner_apply])
  norm_num [auditPrinted, auditInner, RCLike.re_to_real, RCLike.conj_to_real, Real.inner_apply, Real.norm_eq_abs] at hh

def auditRealBounds (C m M X Y Z : ℝ) : Prop :=
  0 ≤ X * Y - Z ^ 2 ∧ X * Y - Z ^ 2 ≤ C * (M - m) ^ 2 * Y ^ 2

theorem audit_real_moments (m M X Y Z : ℝ) (hY : 0 ≤ Y)
    (hpos : ∀ t : ℝ, 0 ≤ X - 2 * t * Z + t ^ 2 * Y)
    (hprod : 0 ≤ (M + m) * Z - m * M * Y - X) :
    auditRealBounds (1 / 4) m M X Y Z := by
  unfold auditRealBounds
  constructor
  · rcases eq_or_lt_of_le hY with h0 | h0
    · have hz : Z = 0 := by
        by_contra hn
        have ht := hpos ((X + 1) / (2 * Z))
        rw [← h0, mul_zero, add_zero] at ht
        have he : 2 * ((X + 1) / (2 * Z)) * Z = X + 1 := by
          field_simp [hn]
        rw [he] at ht
        linarith
      rw [← h0, hz]
      norm_num
    · have ht := mul_nonneg hY (hpos (Z / Y))
      have he : Y * (X - 2 * (Z / Y) * Z + (Z / Y) ^ 2 * Y) = X * Y - Z ^ 2 := by
        field_simp [ne_of_gt h0]
        ring
      exact he ▸ ht
  · have h := mul_nonneg hY hprod
    nlinarith only [h, sq_nonneg (2 * Z - (m + M) * Y)]

theorem audit_function_bound {T : Type} (L : Submodule ℝ (T → ℝ)) (A : L →ₗ[ℝ] ℝ)
    (hA : Monotone A) (f g h : T → ℝ) (hh : 0 ≤ h)
    (hf : h * f ^ 2 ∈ L) (hg : h * g ^ 2 ∈ L) (hfg : h * f * g ∈ L)
    (m M : ℝ)
    (hprod : 0 ≤ (M + m) * A ⟨h * f * g, hfg⟩ -
      m * M * A ⟨h * g ^ 2, hg⟩ - A ⟨h * f ^ 2, hf⟩) :
    auditRealBounds (1 / 4) m M (A ⟨h * f ^ 2, hf⟩)
      (A ⟨h * g ^ 2, hg⟩) (A ⟨h * f * g, hfg⟩) := by
  let F : L := ⟨h * f ^ 2, hf⟩
  let G : L := ⟨h * g ^ 2, hg⟩
  let B : L := ⟨h * f * g, hfg⟩
  have hG : 0 ≤ A G := by
    rw [← map_zero A]
    apply hA
    intro x
    change 0 ≤ h x * (g x) ^ 2
    exact mul_nonneg (hh x) (sq_nonneg _)
  apply audit_real_moments m M (A F) (A G) (A B) hG _ hprod
  intro t
  have ht : 0 ≤ F - (2 * t) • B + t ^ 2 • G := by
    intro x
    change 0 ≤ h x * f x ^ 2 - (2 * t) * (h x * f x * g x) + t ^ 2 * (h x * g x ^ 2)
    have he : h x * f x ^ 2 - (2 * t) * (h x * f x * g x) + t ^ 2 * (h x * g x ^ 2) =
        h x * (f x - t * g x) ^ 2 := by ring
    rw [he]
    exact mul_nonneg (hh x) (sq_nonneg _)
  have ht' := hA ht
  simpa only [map_zero, map_add, map_sub, map_smul, smul_eq_mul] using ht'

theorem audit_function_hprod {T : Type} (L : Submodule ℝ (T → ℝ)) (A : L →ₗ[ℝ] ℝ)
    (hA : Monotone A) (f g h : T → ℝ) (hh : 0 ≤ h)
    (hf : h * f ^ 2 ∈ L) (hg : h * g ^ 2 ∈ L) (hfg : h * f * g ∈ L)
    (m M : ℝ) (hm : m • g ≤ f) (hM : f ≤ M • g) :
    0 ≤ (M + m) * A ⟨h * f * g, hfg⟩ -
      m * M * A ⟨h * g ^ 2, hg⟩ - A ⟨h * f ^ 2, hf⟩ := by
  let F : L := ⟨h * f ^ 2, hf⟩
  let G : L := ⟨h * g ^ 2, hg⟩
  let B : L := ⟨h * f * g, hfg⟩
  have hp : 0 ≤ (M + m) • B - (m * M) • G - F := by
    intro x
    change 0 ≤ (M + m) * (h x * f x * g x) - (m * M) * (h x * g x ^ 2) - h x * f x ^ 2
    have he : (M + m) * (h x * f x * g x) - (m * M) * (h x * g x ^ 2) - h x * f x ^ 2 =
        h x * ((M * g x - f x) * (f x - m * g x)) := by ring
    rw [he]
    exact mul_nonneg (hh x) (mul_nonneg (sub_nonneg.mpr (hM x)) (sub_nonneg.mpr (hm x)))
  have hp' := hA hp
  simpa only [map_zero, map_sub, map_smul, smul_eq_mul] using hp'

noncomputable def auditTwoPoint : (⊤ : Submodule ℝ (Bool → ℝ)) →ₗ[ℝ] ℝ where
  toFun f := f.val false + f.val true
  map_add' f g := by change f.val false + g.val false + (f.val true + g.val true) = _; abel
  map_smul' r f := by change r * f.val false + r * f.val true = r * (f.val false + f.val true); ring

theorem auditTwoPoint_mono : Monotone auditTwoPoint := by
  intro f g h
  exact add_le_add (h false) (h true)

def auditFunctionalBound (C : ℝ) : Prop :=
  ∀ (T : Type) (L : Submodule ℝ (T → ℝ)) (A : L →ₗ[ℝ] ℝ), Monotone A →
  ∀ (f g h : T → ℝ) (hh : h ∈ L), 0 < A ⟨h, hh⟩ → 0 ≤ h →
  ∀ (hf : h * f ^ 2 ∈ L) (hg : h * g ^ 2 ∈ L) (hfg : h * f * g ∈ L)
    (m M : ℝ), m • g ≤ f → f ≤ M • g →
    auditRealBounds C m M (A ⟨h * f ^ 2, hf⟩) (A ⟨h * g ^ 2, hg⟩) (A ⟨h * f * g, hfg⟩)

def claim_6 : Prop :=
  auditFunctionalBound (1 / 4) ∧ ∀ C : ℝ, auditFunctionalBound C → (1 / 4 : ℝ) ≤ C

theorem prove_claim_6 : claim_6 := by
  constructor
  · intro T L A hA f g h _ _ hh hf hg hfg m M hm hM
    exact audit_function_bound L A hA f g h hh hf hg hfg m M
      (audit_function_hprod L A hA f g h hh hf hg hfg m M hm hM)
  · intro C h
    let f : Bool → ℝ := fun i => if i then 1 else -1
    have hm : (-1 : ℝ) • (1 : Bool → ℝ) ≤ f := by
      intro b
      cases b <;> change (-1 : ℝ) * 1 ≤ f _ <;> norm_num [f]
    have hM : f ≤ (1 : ℝ) • (1 : Bool → ℝ) := by
      intro b
      cases b <;> change f _ ≤ (1 : ℝ) * 1 <;> norm_num [f]
    have hp := (h Bool ⊤ auditTwoPoint auditTwoPoint_mono f 1 1
      (Submodule.mem_top) (by norm_num [auditTwoPoint]) (by intro b; exact zero_le_one)
      (Submodule.mem_top) (Submodule.mem_top) (Submodule.mem_top) (-1) 1 hm hM).2
    norm_num [auditTwoPoint, f] at hp
    linarith

def auditUnweightedFunctionalBound (C : ℝ) : Prop :=
  ∀ (T : Type) (L : Submodule ℝ (T → ℝ)) (A : L →ₗ[ℝ] ℝ), Monotone A →
  ∀ (f g : T → ℝ) (hf : f ^ 2 ∈ L) (hg : g ^ 2 ∈ L) (hfg : f * g ∈ L)
    (m M : ℝ), m • g ≤ f → f ≤ M • g →
    auditRealBounds C m M (A ⟨f ^ 2, hf⟩) (A ⟨g ^ 2, hg⟩) (A ⟨f * g, hfg⟩)

def claim_7 : Prop :=
  auditUnweightedFunctionalBound (1 / 4) ∧
    ∀ C : ℝ, auditUnweightedFunctionalBound C → (1 / 4 : ℝ) ≤ C

theorem prove_claim_7 : claim_7 := by
  constructor
  · intro T L A hA f g hf hg hfg m M hm hM
    have h1 : (0 : T → ℝ) ≤ 1 := fun _ => zero_le_one
    have hF : 1 * f ^ 2 ∈ L := by simpa only [one_mul] using hf
    have hG : 1 * g ^ 2 ∈ L := by simpa only [one_mul] using hg
    have hB : 1 * f * g ∈ L := by simpa only [one_mul] using hfg
    simpa only [one_mul] using audit_function_bound L A hA f g 1 h1 hF hG hB m M
      (audit_function_hprod L A hA f g 1 h1 hF hG hB m M hm hM)
  · intro C h
    let f : Bool → ℝ := fun i => if i then 1 else -1
    have hm : (-1 : ℝ) • (1 : Bool → ℝ) ≤ f := by
      intro b
      cases b <;> change (-1 : ℝ) * 1 ≤ f _ <;> norm_num [f]
    have hM : f ≤ (1 : ℝ) • (1 : Bool → ℝ) := by
      intro b
      cases b <;> change f _ ≤ (1 : ℝ) * 1 <;> norm_num [f]
    have hp := (h Bool ⊤ auditTwoPoint auditTwoPoint_mono f 1
      (Submodule.mem_top) (Submodule.mem_top) (Submodule.mem_top) (-1) 1 hm hM).2
    norm_num [auditTwoPoint, f] at hp
    linarith

def claim_8 : Prop :=
  ∀ (T : Type) (L : Submodule ℝ (T → ℝ)) (A : L →ₗ[ℝ] ℝ), Monotone A →
  ∀ (f g h : T → ℝ) (hh : h ∈ L), 0 < A ⟨h, hh⟩ → 0 ≤ h →
  ∀ (hf : h * f ^ 2 ∈ L) (hg : h * g ^ 2 ∈ L) (hfg : h * f * g ∈ L) (m M : ℝ),
    0 ≤ ((M + m) * A ⟨h * f * g, hfg⟩ - m * M * A ⟨h * g ^ 2, hg⟩ -
      A ⟨h * f ^ 2, hf⟩) / A ⟨h, hh⟩ →
    auditRealBounds (1 / 4) m M (A ⟨h * f ^ 2, hf⟩) (A ⟨h * g ^ 2, hg⟩) (A ⟨h * f * g, hfg⟩)

theorem prove_claim_8 : claim_8 := by
  intro T L A hA f g h hL hApos hh hf hg hfg m M hp
  apply audit_function_bound L A hA f g h hh hf hg hfg m M
  have h := mul_nonneg hp hApos.le
  simpa only [div_mul_cancel₀ _ hApos.ne'] using h
noncomputable def auditCond {K T : Type} [RCLike K] (a A : K) (f g : T → K) (t : T) : ℝ :=
  re ((A * g t - f t) * conj (f t - a * g t))

noncomputable def auditNormSq {K T : Type} [RCLike K] (f : T → K) (t : T) : ℝ :=
  ‖f t‖ ^ 2

noncomputable def auditCross {K T : Type} [RCLike K] (f g : T → K) (t : T) : K :=
  f t * conj (g t)

noncomputable def auditWeight {T : Type} [MeasurableSpace T]
    (μ : Measure T) (w : T → ℝ≥0) : Measure T :=
  μ.withDensity (fun t => ↑(w t))

def auditNumericBounds {K : Type} [RCLike K] (C : ℝ) (a A : K) (X Y : ℝ) (Z : K) : Prop :=
  0 ≤ X * Y - ‖Z‖ ^ 2 ∧ X * Y - ‖Z‖ ^ 2 ≤ C * ‖A - a‖ ^ 2 * Y ^ 2

theorem audit_integrable_cross {K T : Type} [RCLike K] [MeasurableSpace T] {ν : Measure T}
    {f g : T → K} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Integrable (auditCross f g) ν := by
  refine (L2.integrable_inner (𝕜 := K) (hg.toLp g) (hf.toLp f)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t hft hgt
  simp [auditCross, RCLike.inner_apply, hft, hgt]

theorem audit_integrable_cond {K T : Type} [RCLike K] [MeasurableSpace T] {ν : Measure T}
    {f g : T → K} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (a A : K) :
    Integrable (auditCond a A f g) ν := by
  exact (audit_integrable_cross ((hg.const_smul A).sub hf) (hf.sub (hg.const_smul a))).re

theorem audit_integral_inner {K T : Type} [RCLike K] [MeasurableSpace T] {ν : Measure T}
    {f g : T → K} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    auditInner K (hf.toLp f) (hg.toLp g) = ∫ t, auditCross f g t ∂ν := by
  unfold auditInner
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t hft hgt
  simp [auditCross, RCLike.inner_apply, hft, hgt]

theorem audit_integral_norm {K T : Type} [RCLike K] [MeasurableSpace T] {ν : Measure T}
    {f : T → K} (hf : MemLp f 2 ν) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, auditNormSq f t ∂ν := by
  rw [← inner_self_eq_norm_sq (𝕜 := K)]
  change re (auditInner K (hf.toLp f) (hf.toLp f)) = _
  rw [audit_integral_inner hf hf, ← integral_re (audit_integrable_cross hf hf)]
  congr 1
  funext t
  simp only [auditCross, auditNormSq, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

theorem audit_integral_cond {K T : Type} [RCLike K] [MeasurableSpace T] {ν : Measure T}
    {f g : T → K} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (a A : K) :
    re (auditInner K (A • hg.toLp g - hf.toLp f) (hf.toLp f - a • hg.toLp g)) =
      ∫ t, auditCond a A f g t ∂ν := by
  rw [← MemLp.toLp_const_smul A hg, ← MemLp.toLp_const_smul a hg, ← MemLp.toLp_sub,
    ← MemLp.toLp_sub, audit_integral_inner,
    ← integral_re (audit_integrable_cross ((hg.const_smul A).sub hf) (hf.sub (hg.const_smul a)))]
  rfl

theorem audit_integral_result {K T : Type} [RCLike K] [MeasurableSpace T] {ν : Measure T}
    (a A : K) {f g : T → K} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ((0 ≤ ∫ t, auditCond a A f g t ∂ν) ↔
      (∫ t, auditNormSq (f - ((a + A) / 2) • g) t ∂ν) ≤
        (1 / 4 : ℝ) * ‖A - a‖ ^ 2 * (∫ t, auditNormSq g t ∂ν)) ∧
    ((0 ≤ ∫ t, auditCond a A f g t ∂ν) →
      auditNumericBounds (1 / 4) a A (∫ t, auditNormSq f t ∂ν)
        (∫ t, auditNormSq g t ∂ν) (∫ t, auditCross f g t ∂ν)) := by
  have hn := audit_integral_norm (hf.sub (hg.const_smul ((a + A) / 2)))
  rw [MemLp.toLp_sub hf (hg.const_smul ((a + A) / 2)),
    MemLp.toLp_const_smul ((a + A) / 2) hg] at hn
  have he := audit_integral_cond hf hg a A
  rw [← he, ← audit_integral_norm hf, ← audit_integral_norm hg, ← audit_integral_inner hf hg, ← hn]
  constructor
  · rw [audit_midpoint K a A]
    have hn₁ := norm_nonneg (hf.toLp f - ((a + A) / 2) • hg.toLp g)
    have hn₂ : 0 ≤ (1 / 2 : ℝ) * ‖A - a‖ * ‖hg.toLp g‖ :=
      mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _)
    constructor
    · intro h
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hn₂ hn₁)]
    · intro h
      by_contra hb
      have hh := mul_pos (sub_pos.mpr (lt_of_not_ge hb))
        (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hn₂ (lt_of_not_ge hb)) hn₂)
      nlinarith only [h, hh]
  · intro h
    simpa only [auditGap, auditNumericBounds, ← pow_mul, Nat.reduceMul] using
      audit_bound K a A (hf.toLp f) (hg.toLp g) h

def claim_9 : Prop :=
  ∀ (K : Type) [RCLike K] (T : Type) [MeasurableSpace T] (μ : Measure T)
    (w : T → ℝ≥0), Measurable w →
    ∀ (a A : K) (f g : T → K), MemLp f 2 (auditWeight μ w) → MemLp g 2 (auditWeight μ w) →
    ((0 ≤ ∫ t, auditCond a A f g t ∂(auditWeight μ w)) ↔
      (∫ t, auditNormSq (f - ((a + A) / 2) • g) t ∂(auditWeight μ w)) ≤
        (1 / 4 : ℝ) * ‖A - a‖ ^ 2 * (∫ t, auditNormSq g t ∂(auditWeight μ w))) ∧
    ((0 ≤ ∫ t, auditCond a A f g t ∂(auditWeight μ w)) →
      auditNumericBounds (1 / 4) a A (∫ t, auditNormSq f t ∂(auditWeight μ w))
        (∫ t, auditNormSq g t ∂(auditWeight μ w)) (∫ t, auditCross f g t ∂(auditWeight μ w)))

theorem prove_claim_9 : claim_9 := by
  intro K _ T _ μ w _ a A f g hf hg
  exact audit_integral_result a A hf hg

def claim_10 : Prop :=
  ∀ (K : Type) [RCLike K] (T : Type) [MeasurableSpace T] (μ : Measure T)
    (w : T → ℝ≥0), Measurable w →
    ∀ (a A : K) (f g : T → K), MemLp f 2 (auditWeight μ w) → MemLp g 2 (auditWeight μ w) →
      (∀ᵐ t ∂μ, 0 ≤ auditCond a A f g t) →
        0 ≤ ∫ t, auditCond a A f g t ∂(auditWeight μ w)

theorem prove_claim_10 : claim_10 := by
  intro K _ T _ μ w hw a A f g _ _ h
  unfold auditWeight
  rw [integral_withDensity_eq_integral_smul hw]
  apply integral_nonneg_of_ae
  filter_upwards [h] with t ht
  exact mul_nonneg (w t).coe_nonneg ht

def claim_11 : Prop :=
  ∀ (K : Type) [RCLike K] (T : Type) [MeasurableSpace T] (μ : Measure T)
    (a A : K) (f g : T → K), MemLp f 2 μ → MemLp g 2 μ →
    ((0 ≤ ∫ t, auditCond a A f g t ∂μ) ↔
      (∫ t, auditNormSq (f - ((a + A) / 2) • g) t ∂μ) ≤
        (1 / 4 : ℝ) * ‖A - a‖ ^ 2 * (∫ t, auditNormSq g t ∂μ)) ∧
    ((0 ≤ ∫ t, auditCond a A f g t ∂μ) →
      auditNumericBounds (1 / 4) a A (∫ t, auditNormSq f t ∂μ)
        (∫ t, auditNormSq g t ∂μ) (∫ t, auditCross f g t ∂μ))

theorem prove_claim_11 : claim_11 := by
  intro K _ T _ μ a A f g hf hg
  exact audit_integral_result a A hf hg

theorem audit_real_point {T : Type} (a A : ℝ) (f g : T → ℝ) (t : T)
    (h₁ : a * g t ≤ f t) (h₂ : f t ≤ A * g t) : 0 ≤ auditCond a A f g t := by
  exact mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁)

def claim_12 : Prop :=
  ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) (a A : ℝ), a < A →
    ∀ (f g : T → ℝ), (∀ᵐ t ∂μ, a * g t ≤ f t ∧ f t ≤ A * g t) →
    (∀ w : T → ℝ≥0, Measurable w →
      MemLp f 2 (auditWeight μ w) → MemLp g 2 (auditWeight μ w) →
      0 ≤ ∫ t, auditCond a A f g t ∂(auditWeight μ w)) ∧
    (MemLp f 2 μ → MemLp g 2 μ → 0 ≤ ∫ t, auditCond a A f g t ∂μ)

theorem prove_claim_12 : claim_12 := by
  intro T _ μ a A _ f g h
  have hp : ∀ᵐ t ∂μ, 0 ≤ auditCond a A f g t := by
    filter_upwards [h] with t ht
    exact audit_real_point a A f g t ht.1 ht.2
  exact ⟨fun w hw hf hg => prove_claim_10 ℝ T μ w hw a A f g hf hg hp,
    fun _ _ => integral_nonneg_of_ae hp⟩
theorem audit_seq_mem {K : Type} [RCLike K] (w : ℕ → ℝ≥0) (f : ℕ → K)
    (hf : Summable (fun i => (w i : ℝ) * auditNormSq f i)) :
    MemLp f 2 (auditWeight Measure.count w) := by
  have hw : Measurable w := measurable_of_countable _
  have hfm : StronglyMeasurable f := StronglyMeasurable.of_discrete
  apply (memLp_two_iff_integrable_sq_norm (hfm.aestronglyMeasurable)).mpr
  apply (integrable_withDensity_iff_integrable_smul hw).mpr
  apply integrable_count_iff.mpr
  simpa only [Real.norm_eq_abs, NNReal.smul_def, smul_eq_mul, abs_of_nonneg
    (mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)), auditNormSq] using hf

theorem audit_integral_tsum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (w : ℕ → ℝ≥0) (f : ℕ → E)
    (hf : Integrable f (auditWeight Measure.count w)) :
    ∫ i, f i ∂(auditWeight Measure.count w) = ∑' i, (w i : ℝ) • f i := by
  have hw : Measurable w := measurable_of_countable _
  unfold auditWeight
  rw [integral_withDensity_eq_integral_smul hw,
    integral_countable ((integrable_withDensity_iff_integrable_smul hw).mp hf)]
  simp only [count_real_singleton, one_smul, NNReal.smul_def]

theorem audit_seq_bound {K : Type} [RCLike K] (w : ℕ → ℝ≥0)
    (a A : K) (f g : ℕ → K) (hf : Summable (fun i => (w i : ℝ) * auditNormSq f i))
    (hg : Summable (fun i => (w i : ℝ) * auditNormSq g i))
    (h : 0 ≤ ∑' i, (w i : ℝ) * auditCond a A f g i) :
    auditNumericBounds (1 / 4) a A (∑' i, (w i : ℝ) * auditNormSq f i)
      (∑' i, (w i : ℝ) * auditNormSq g i) (∑' i, (w i : ℝ) • auditCross f g i) := by
  have hfm := audit_seq_mem w f hf
  have hgm := audit_seq_mem w g hg
  have hfn : Integrable (auditNormSq f) (auditWeight Measure.count w) :=
    (memLp_two_iff_integrable_sq_norm hfm.aestronglyMeasurable).mp hfm
  have hgn : Integrable (auditNormSq g) (auditWeight Measure.count w) :=
    (memLp_two_iff_integrable_sq_norm hgm.aestronglyMeasurable).mp hgm
  have hi := (audit_integral_result a A hfm hgm).2
  rw [audit_integral_tsum w _ (audit_integrable_cond hfm hgm a A),
    audit_integral_tsum w _ hfn, audit_integral_tsum w _ hgn,
    audit_integral_tsum w _ (audit_integrable_cross hfm hgm)] at hi
  exact hi h

def auditSeqBound (C : ℝ) : Prop :=
  ∀ (K : Type) [RCLike K] (w : ℕ → ℝ≥0) (a A : K) (f g : ℕ → K),
    Summable (fun i => (w i : ℝ) * auditNormSq f i) →
    Summable (fun i => (w i : ℝ) * auditNormSq g i) →
    (0 ≤ ∑' i, (w i : ℝ) * auditCond a A f g i) →
      auditNumericBounds C a A (∑' i, (w i : ℝ) * auditNormSq f i)
        (∑' i, (w i : ℝ) * auditNormSq g i) (∑' i, (w i : ℝ) • auditCross f g i)

def claim_13 : Prop :=
  auditSeqBound (1 / 4) ∧ ∀ C : ℝ, auditSeqBound C → (1 / 4 : ℝ) ≤ C

theorem prove_claim_13 : claim_13 := by
  constructor
  · intro K _ w a A f g hf hg h
    exact audit_seq_bound w a A f g hf hg h
  · intro C h
    let f : ℕ → ℝ := fun i => if i = 0 then 1 else 0
    let g : ℕ → ℝ := fun i => if i = 1 then 1 else 0
    have hf : ∀ i, auditNormSq f i = if i = 0 then 1 else 0 := by
      intro i
      by_cases hi : i = 0 <;> simp [auditNormSq, f, hi]
    have hg : ∀ i, auditNormSq g i = if i = 1 then 1 else 0 := by
      intro i
      by_cases hi : i = 1 <;> simp [auditNormSq, g, hi]
    have hz : ∀ i, auditCross f g i = 0 := by
      intro i
      by_cases hi : i = 0
      · subst i
        norm_num [auditCross, f, g]
      · simp [auditCross, f, hi]
    have hp : ∀ i, auditCond (-1 : ℝ) 1 f g i =
        (if i = 1 then 1 else 0) - (if i = 0 then 1 else 0) := by
      intro i
      by_cases h₀ : i = 0
      · subst i
        norm_num [auditCond, f, g]
      · by_cases h₁ : i = 1
        · subst i
          norm_num [auditCond, f, g]
        · simp [auditCond, f, g, h₀, h₁]
    have hs (j : ℕ) : Summable (fun i : ℕ => if i = j then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {j}) (by intro i hi; simpa using hi)
    have hv (j : ℕ) : (∑' i : ℕ, if i = j then (1 : ℝ) else 0) = 1 := by
      rw [tsum_eq_single j (fun i hi => ite_eq_right hi), ite_eq_left rfl]
    have hcond : 0 ≤ ∑' i, (1 : ℝ) * auditCond (-1 : ℝ) 1 f g i := by
      simp_rw [one_mul, hp]
      rw [(hs 1).tsum_sub (hs 0), hv, hv, sub_self]
    have hb := (h ℝ (fun _ => 1) (-1) 1 f g
      (by simpa only [NNReal.coe_one, one_mul, hf] using hs 0)
      (by simpa only [NNReal.coe_one, one_mul, hg] using hs 1)
      (by simpa only [NNReal.coe_one] using hcond)).2
    simp_rw [NNReal.coe_one, one_mul, one_smul, hf, hg, hz, hv] at hb
    norm_num [Real.norm_eq_abs] at hb
    linarith

def claim_14 : Prop :=
  ∀ (K : Type) [RCLike K] (w : ℕ → ℝ≥0) (a A : K) (f g : ℕ → K),
    Summable (fun i => (w i : ℝ) * auditNormSq f i) →
    Summable (fun i => (w i : ℝ) * auditNormSq g i) →
    (∀ i, 0 ≤ auditCond a A f g i) →
    0 ≤ ∑' i, (w i : ℝ) * auditCond a A f g i

theorem prove_claim_14 : claim_14 := by
  intro K _ w a A f g _ _ h
  exact tsum_nonneg (fun i => mul_nonneg (w i).coe_nonneg (h i))

def claim_15 : Prop :=
  ∀ (K : Type) [RCLike K] (a A : K) (f g : ℕ → K),
    Summable (auditNormSq f) → Summable (auditNormSq g) →
    (0 ≤ ∑' i, auditCond a A f g i) →
      auditNumericBounds (1 / 4) a A (∑' i, auditNormSq f i)
        (∑' i, auditNormSq g i) (∑' i, auditCross f g i)

theorem prove_claim_15 : claim_15 := by
  intro K _ a A f g hf hg h
  simpa only [NNReal.coe_one, one_mul, one_smul] using
    audit_seq_bound (fun _ => 1) a A f g
      (by simpa only [NNReal.coe_one, one_mul] using hf)
      (by simpa only [NNReal.coe_one, one_mul] using hg)
      (by simpa only [NNReal.coe_one, one_mul] using h)

def claim_16 : Prop :=
  ∀ (a A : ℝ), a < A →
    ∀ (f g : ℕ → ℝ), (∀ i, a * g i ≤ f i ∧ f i ≤ A * g i) →
    (∀ w : ℕ → ℝ≥0, Summable (fun i => (w i : ℝ) * auditNormSq f i) →
      Summable (fun i => (w i : ℝ) * auditNormSq g i) →
      0 ≤ ∑' i, (w i : ℝ) * auditCond a A f g i) ∧
    (Summable (auditNormSq f) → Summable (auditNormSq g) → 0 ≤ ∑' i, auditCond a A f g i)

theorem prove_claim_16 : claim_16 := by
  intro a A _ f g h
  have hp (i : ℕ) := audit_real_point a A f g i (h i).1 (h i).2
  exact ⟨fun w hf hg => prove_claim_14 ℝ w a A f g hf hg hp, fun _ _ => tsum_nonneg hp⟩

noncomputable def auditForm {T : Type} {L : Submodule ℝ (T → ℝ)} (A : L →ₗ[ℝ] ℝ)
    (h : T → ℝ) (hh : h ∈ L) (hp : ∀ f g : L, f.val * g.val * h ∈ L) (f g : L) : ℝ :=
  A ⟨f.val * g.val * h, hp f g⟩ / A ⟨h, hh⟩

def claim_17 : Prop :=
  ∀ (T : Type) (L : Submodule ℝ (T → ℝ)) (A : L →ₗ[ℝ] ℝ), Monotone A →
  ∀ (h : T → ℝ) (hh : h ∈ L), 0 ≤ h → 0 < A ⟨h, hh⟩ →
  ∀ (hp : ∀ f g : L, f.val * g.val * h ∈ L), (∀ f : L, f.val * h ∈ L) →
  (∀ f : L, 0 ≤ auditForm A h hh hp f f) ∧
  (∀ (a b : ℝ) (f g k : L), auditForm A h hh hp (a • f + b • g) k =
    a * auditForm A h hh hp f k + b * auditForm A h hh hp g k) ∧
  (∀ f g : L, auditForm A h hh hp f g = auditForm A h hh hp g f)

theorem prove_claim_17 : claim_17 := by
  intro T L A hA h hh hnon hpos hp _
  refine ⟨?_, ?_, ?_⟩
  · intro f
    unfold auditForm
    apply div_nonneg _ hpos.le
    rw [← map_zero A]
    apply hA
    intro t
    change 0 ≤ (f.val t * f.val t) * h t
    exact mul_nonneg (mul_self_nonneg _) (hnon t)
  · intro a b f g k
    unfold auditForm
    have he : (⟨(a • f + b • g : L).val * k.val * h, hp (a • f + b • g) k⟩ : L) =
        a • (⟨f.val * k.val * h, hp f k⟩ : L) + b • (⟨g.val * k.val * h, hp g k⟩ : L) := by
      apply Subtype.ext
      funext t
      change (a * f.val t + b * g.val t) * k.val t * h t =
        a * (f.val t * k.val t * h t) + b * (g.val t * k.val t * h t)
      ring
    rw [he, map_add, map_smul, map_smul, add_div, smul_eq_mul, smul_eq_mul, mul_div_assoc,
      mul_div_assoc]
  · intro f g
    have he : (⟨f.val * g.val * h, hp f g⟩ : L) = ⟨g.val * f.val * h, hp g f⟩ := by
      apply Subtype.ext
      exact congrArg (fun p : T → ℝ => p * h) (mul_comm f.val g.val)
    unfold auditForm
    rw [he]






def claim_18 : Prop :=
  ∀ (K : Type) [RCLike K] (E : Type) [NormedAddCommGroup E] [InnerProductSpace K E]
    (C : ℝ), 0 < C →
    (∀ (a A : K) (x y : E), 0 ≤ re (auditInner K (A • y - x) (x - a • y)) →
       auditGap K x y ≤ C * ‖A - a‖ ^ 2 * ‖y‖ ^ 4) →
    ∀ (a A : K), a ≠ A →
    ∀ (y m : E), ‖y‖ = 1 → ‖m‖ = 1 → auditInner K m y = 0 →
      let x := ((A + a) / 2) • y + ((A - a) / 2) • m
      ‖x‖ ^ 2 - ‖auditInner K x y‖ ^ 2 ≤ C * ‖A - a‖ ^ 2

theorem prove_claim_18 : claim_18 := by
  intro K _ E _ _ C _ hC a A _ y m hy hm _
  let x := ((A + a) / 2) • y + ((A - a) / 2) • m
  change ‖x‖ ^ 2 - ‖auditInner K x y‖ ^ 2 ≤ C * ‖A - a‖ ^ 2
  have hx : 0 ≤ re (auditInner K (A • y - x) (x - a • y)) := by
    apply (audit_midpoint K a A x y).mpr
    have he : x - ((a + A) / 2) • y = ((A - a) / 2) • m := by
      dsimp [x]
      rw [add_comm A a]
      abel
    rw [he, norm_smul, hm, hy, mul_one, mul_one, norm_div, RCLike.norm_two]
    rw [div_eq_mul_inv, mul_comm]
    norm_num
  simpa only [auditGap, hy, one_pow, mul_one] using hC a A x y hx

end Audit.A2599
