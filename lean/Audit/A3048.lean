import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Basic

set_option autoImplicit false

namespace Audit.A3048

open scoped Matrix BigOperators ComplexOrder

def toep3 (a b c d u : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(u : ℂ), (a : ℂ) - (b : ℂ) * Complex.I, (c : ℂ) - (d : ℂ) * Complex.I;
     (a : ℂ) + (b : ℂ) * Complex.I, (u : ℂ), (a : ℂ) - (b : ℂ) * Complex.I;
     (c : ℂ) + (d : ℂ) * Complex.I, (a : ℂ) + (b : ℂ) * Complex.I, (u : ℂ)]

def toep3DetPoly (a b c d u : ℝ) : ℝ :=
  2 * a ^ 2 * c - 2 * a ^ 2 * u + 4 * a * b * d - 2 * b ^ 2 * c - 2 * b ^ 2 * u -
    c ^ 2 * u - d ^ 2 * u + u ^ 3

def toep3PosCone : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {p | (toep3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).PosSemidef}

def toep3DetZero : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {p | toep3DetPoly p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = 0}

/-- Lemma 3.2: The positive cone O_+ of self-adjoint 3x3 Toeplitz matrices is the closure of the
connected component of (0,0,0,0,1) in the complement of the determinant hypersurface H. -/
def claim_1 : Prop :=
  toep3PosCone = closure (connectedComponentIn toep3DetZeroᶜ (0, 0, 0, 0, 1))

def IsConeFace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F K : ConvexCone ℝ E) : Prop :=
  (F : Set E) ⊆ (K : Set E) ∧ ∀ x ∈ F, ∀ y ∈ K, x - y ∈ K → y ∈ F

def IsExtremeRay {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : ConvexCone ℝ E) (x : E) : Prop :=
  x ∈ K ∧ x ≠ 0 ∧ ∀ y ∈ K, x - y ∈ K → ∃ t : ℝ, 0 ≤ t ∧ y = t • x

/-- Proposition 4.11: The extreme rays of a face F in a convex cone K are extreme rays in K. -/
def claim_2 : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (K F : ConvexCone ℝ E),
    IsConeFace F K → ∀ x : E, IsExtremeRay F x → IsExtremeRay K x

def IsToeplitz {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i₁ j₁ i₂ j₂ : Fin n, (i₁ : ℤ) - (j₁ : ℤ) = (i₂ : ℤ) - (j₂ : ℤ) → T i₁ j₁ = T i₂ j₂

def IsCirculant {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ i₁ j₁ i₂ j₂ : Fin m,
    (((i₁ : ℤ) - (j₁ : ℤ) : ℤ) : ZMod m) = (((i₂ : ℤ) - (j₂ : ℤ) : ℤ) : ZMod m) →
    C i₁ j₁ = C i₂ j₂

def compressMatrix {n m : ℕ} (hnm : n ≤ m) (C : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  C.submatrix (Fin.castLE hnm) (Fin.castLE hnm)

/-- Proposition 5.2: For m >= 2n - 1 (n > 0), every n x n Toeplitz matrix is the upper-left
n x n compression P_n C P_n of an m x m circulant matrix C, and compression C*(C_m) -> C(S^1)^(n)
is completely positive. -/
def claim_3 : Prop :=
  ∀ (n m : ℕ) (hn : 0 < n) (hm : 2 * n - 1 ≤ m),
    let hnm : n ≤ m := by omega
    (∀ T : Matrix (Fin n) (Fin n) ℂ, IsToeplitz T →
      ∃ C : Matrix (Fin m) (Fin m) ℂ, IsCirculant C ∧ compressMatrix hnm C = T) ∧
    (∀ C : Matrix (Fin m) (Fin m) ℂ, IsCirculant C → IsToeplitz (compressMatrix hnm C)) ∧
    (∀ (k : ℕ) (X : Matrix (Fin k × Fin m) (Fin k × Fin m) ℂ),
      (∀ a b : Fin k, IsCirculant (fun i j => X (a, i) (b, j))) →
      X.PosSemidef →
      (X.submatrix (Prod.map id (Fin.castLE hnm)) (Prod.map id (Fin.castLE hnm))).PosSemidef)

def shiftMatrix (p : ℕ) : Matrix (ZMod p) (ZMod p) ℂ :=
  fun i j => if i = j + 1 then 1 else 0

def toeplitzSubmodule (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {T | IsToeplitz T}
  add_mem' hA hB i₁ j₁ i₂ j₂ h := by simp [hA i₁ j₁ i₂ j₂ h, hB i₁ j₁ i₂ j₂ h]
  zero_mem' _ _ _ _ _ := rfl
  smul_mem' c _ hA i₁ j₁ i₂ j₂ h := by simp [hA i₁ j₁ i₂ j₂ h]

def padToeplitz {n p : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : Matrix (ZMod p) (ZMod p) ℂ :=
  fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then T ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

noncomputable def phiMap (n : ℕ) [NeZero (2 * n - 1)] :
    (ZMod (2 * n - 1) → toeplitzSubmodule n) →ₗ[ℂ]
      Matrix (ZMod (2 * n - 1)) (ZMod (2 * n - 1)) ℂ where
  toFun x :=
    ∑ k : ZMod (2 * n - 1),
      (shiftMatrix (2 * n - 1)) ^ k.val * padToeplitz (x k).1 *
        ((shiftMatrix (2 * n - 1))⁻¹) ^ k.val
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpad : padToeplitz (p := 2 * n - 1) ((x k).1 + (y k).1) =
        padToeplitz (x k).1 + padToeplitz (y k).1 := by
      ext i j
      by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> simp [padToeplitz, hi, hj]
    change (shiftMatrix (2 * n - 1)) ^ k.val * padToeplitz ((x k).1 + (y k).1) *
        ((shiftMatrix (2 * n - 1))⁻¹) ^ k.val = _
    rw [hpad, Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpad : padToeplitz (p := 2 * n - 1) (c • (x k).1) = c • padToeplitz (x k).1 := by
      ext i j
      by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> simp [padToeplitz, hi, hj]
    change (shiftMatrix (2 * n - 1)) ^ k.val * padToeplitz (c • (x k).1) *
        ((shiftMatrix (2 * n - 1))⁻¹) ^ k.val = _
    rw [hpad, Matrix.mul_smul, Matrix.smul_mul]

/-- Proposition 5.3: If 2n - 1 is prime, phi is a completely positive bijection from
l^infinity(C_{2n-1}) otimes_min C(S^1)^(n) onto M_{2n-1}(C). -/
def claim_4 : Prop :=
  ∀ (n : ℕ) (hp : Nat.Prime (2 * n - 1)),
    haveI : NeZero (2 * n - 1) := ⟨hp.ne_zero⟩
    Function.Bijective (phiMap n) ∧
    ∀ (m : ℕ) (X : Fin m → Fin m → ZMod (2 * n - 1) → toeplitzSubmodule n),
      Matrix.PosSemidef (fun (a : Fin m × ZMod (2 * n - 1) × Fin n)
          (b : Fin m × ZMod (2 * n - 1) × Fin n) =>
        if a.2.1 = b.2.1 then (X a.1 b.1 a.2.1).1 a.2.2 b.2.2 else 0) →
      Matrix.PosSemidef (fun (a : Fin m × ZMod (2 * n - 1))
          (b : Fin m × ZMod (2 * n - 1)) =>
        phiMap n (X a.1 b.1) a.2 b.2)

/-- Lemma 5.4: For cyclic group C_{2n-1} of prime order p = 2n - 1:
(i) for nonempty proper X subset C_{2n-1} and character chi, sum_{g in X} chi(g) != 0;
(ii) for a self-adjoint idempotent 0 < Q < 1 in l^infinity(C_{2n-1}), the conjugates S^k Q S^{-k}
span l^infinity(C_{2n-1}). -/
def claim_5 : Prop :=
  ∀ (n : ℕ) (hp : Nat.Prime (2 * n - 1)),
    haveI : NeZero (2 * n - 1) := ⟨hp.ne_zero⟩
    (∀ (X : Finset (ZMod (2 * n - 1))), X.Nonempty → X ≠ Finset.univ →
      ∀ (χ : AddChar (ZMod (2 * n - 1)) ℂ), (∑ g ∈ X, χ g) ≠ 0) ∧
    (∀ (q : ZMod (2 * n - 1) → ℂ),
      (Matrix.diagonal q)ᴴ = Matrix.diagonal q →
      Matrix.diagonal q * Matrix.diagonal q = Matrix.diagonal q →
      (Matrix.diagonal q).PosSemidef →
      (1 - Matrix.diagonal q).PosSemidef →
      Matrix.diagonal q ≠ 0 →
      Matrix.diagonal q ≠ 1 →
      Submodule.span ℂ
        (Set.range (fun k : ZMod (2 * n - 1) =>
          (shiftMatrix (2 * n - 1)) ^ k.val * Matrix.diagonal q *
            ((shiftMatrix (2 * n - 1))⁻¹) ^ k.val)) =
      LinearMap.range (Matrix.diagonalLinearMap (ZMod (2 * n - 1)) ℂ ℂ))

/-! ### Proof of claim_1 (Lemma 3.2) -/

private lemma toep3_isHermitian (a b c d u : ℝ) : (toep3 a b c d u).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toep3, Matrix.conjTranspose_apply, sub_eq_add_neg]

private lemma toep3_quad_re (a b c d u : ℝ) (x : Fin 3 → ℂ) :
    (star x ⬝ᵥ toep3 a b c d u *ᵥ x).re =
      u * ((x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2 +
            (x 2).re ^ 2 + (x 2).im ^ 2) +
      2 * (a * ((x 0).re * (x 1).re + (x 0).im * (x 1).im +
                (x 1).re * (x 2).re + (x 1).im * (x 2).im) +
           b * ((x 0).re * (x 1).im - (x 0).im * (x 1).re +
                (x 1).re * (x 2).im - (x 1).im * (x 2).re) +
           c * ((x 0).re * (x 2).re + (x 0).im * (x 2).im) +
           d * ((x 0).re * (x 2).im - (x 0).im * (x 2).re)) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply, Complex.star_def,
    toep3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
    Fin.succ_zero_eq_one, Function.comp_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.mul_im, Complex.sub_im]
  ring

private lemma toep3_quad_im (a b c d u : ℝ) (x : Fin 3 → ℂ) :
    (star x ⬝ᵥ toep3 a b c d u *ᵥ x).im = 0 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply, Complex.star_def,
    toep3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
    Fin.succ_zero_eq_one, Function.comp_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.mul_im, Complex.sub_im]
  ring

private lemma toep3_posDef_iff (a b c d u : ℝ) :
    (toep3 a b c d u).PosDef ↔
      0 < u ∧ 0 < u ^ 2 - a ^ 2 - b ^ 2 ∧ 0 < toep3DetPoly a b c d u := by
  have hherm := toep3_isHermitian a b c d u
  have hpos_iff : (toep3 a b c d u).PosDef ↔
      ∀ x : Fin 3 → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ toep3 a b c d u *ᵥ x).re := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨fun ⟨_, h⟩ x hx => ?_, fun h => ⟨hherm, fun x hx => ?_⟩⟩
    · have hlt := h hx
      rw [Complex.lt_def] at hlt
      exact hlt.1
    · rw [Complex.lt_def]
      exact ⟨h x hx, (toep3_quad_im a b c d u x).symm⟩
  rw [hpos_iff]
  constructor
  · intro h
    have hu : 0 < u := by
      have h0 := h ![1, 0, 0] (by intro hc; simpa using congrFun hc 0)
      rw [toep3_quad_re] at h0
      simpa using h0
    have h2 : 0 < u ^ 2 - a ^ 2 - b ^ 2 := by
      let x : Fin 3 → ℂ := ![-(a : ℂ) + (b : ℂ) * Complex.I, (u : ℂ), 0]
      have hx : x ≠ 0 := by
        intro hc
        have h1' : (u : ℂ) = 0 := by simpa [x] using congrFun hc 1
        have hu0 : u = 0 := Complex.ofReal_eq_zero.mp h1'
        linarith
      have h1 := h x hx
      rw [toep3_quad_re] at h1
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Fin.succ_zero_eq_one, Function.comp_apply,
        Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.neg_im,
        Complex.mul_im, Complex.zero_re, Complex.zero_im] at h1
      nlinarith
    have h3 : 0 < toep3DetPoly a b c d u := by
      let m2 : ℝ := u ^ 2 - a ^ 2 - b ^ 2
      let p1 : ℝ := a * u - a * c - b * d
      let q1 : ℝ := -(b * u + b * c - a * d)
      let x1 : ℂ := ⟨-(p1 / m2), -(q1 / m2)⟩
      let x0 : ℂ := ⟨-(a * x1.re + b * x1.im + c) / u, -(-b * x1.re + a * x1.im - d) / u⟩
      let x : Fin 3 → ℂ := ![x0, x1, 1]
      have hx : x ≠ 0 := by
        intro hc
        have h2' : (1 : ℂ) = 0 := by simpa [x] using congrFun hc 2
        exact one_ne_zero h2'
      have h1 := h x hx
      have hval : (star x ⬝ᵥ toep3 a b c d u *ᵥ x).re = toep3DetPoly a b c d u / m2 := by
        rw [toep3_quad_re]
        simp only [x, x0, x1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.vecHead, Matrix.vecTail, Fin.succ_zero_eq_one, Function.comp_apply,
          Complex.one_re, Complex.one_im]
        have hu0 : u ≠ 0 := hu.ne'
        have hm20 : m2 ≠ 0 := h2.ne'
        dsimp only [toep3DetPoly, m2, p1, q1] at hu0 hm20 ⊢
        field_simp [hu0, hm20]
        ring
      rw [hval] at h1
      exact (div_pos_iff_of_pos_right h2).mp h1
    exact ⟨hu, h2, h3⟩
  · rintro ⟨hu, h2, h3⟩ x hx
    set m2 : ℝ := u ^ 2 - a ^ 2 - b ^ 2
    set y0r : ℝ := (x 0).re + (a * (x 1).re + b * (x 1).im + c * (x 2).re + d * (x 2).im) / u
    set y0i : ℝ := (x 0).im + (-b * (x 1).re + a * (x 1).im - d * (x 2).re + c * (x 2).im) / u
    set p1 : ℝ := a * u - a * c - b * d
    set q1 : ℝ := -(b * u + b * c - a * d)
    set y1r : ℝ := (x 1).re + (p1 * (x 2).re - q1 * (x 2).im) / m2
    set y1i : ℝ := (x 1).im + (q1 * (x 2).re + p1 * (x 2).im) / m2
    set y2r : ℝ := (x 2).re
    set y2i : ℝ := (x 2).im
    have hdecomp : (star x ⬝ᵥ toep3 a b c d u *ᵥ x).re =
        u * (y0r ^ 2 + y0i ^ 2) + (m2 / u) * (y1r ^ 2 + y1i ^ 2) +
        (toep3DetPoly a b c d u / m2) * (y2r ^ 2 + y2i ^ 2) := by
      rw [toep3_quad_re]
      have hu0 : u ≠ 0 := hu.ne'
      have hm20 : m2 ≠ 0 := h2.ne'
      dsimp only [toep3DetPoly, y0r, y0i, y1r, y1i, y2r, y2i, m2, p1, q1] at hu0 hm20 ⊢
      field_simp [hu0, hm20]
      ring
    rw [hdecomp]
    have hcoeff2 : 0 < m2 / u := div_pos h2 hu
    have hcoeff3 : 0 < toep3DetPoly a b c d u / m2 := div_pos h3 h2
    have hnonneg1 : 0 ≤ u * (y0r ^ 2 + y0i ^ 2) := by positivity
    have hnonneg2 : 0 ≤ (m2 / u) * (y1r ^ 2 + y1i ^ 2) := by positivity
    have hnonneg3 : 0 ≤ (toep3DetPoly a b c d u / m2) * (y2r ^ 2 + y2i ^ 2) := by positivity
    by_contra hle
    push Not at hle
    have hz1 : u * (y0r ^ 2 + y0i ^ 2) = 0 := by linarith
    have hz2 : (m2 / u) * (y1r ^ 2 + y1i ^ 2) = 0 := by linarith
    have hz3 : (toep3DetPoly a b c d u / m2) * (y2r ^ 2 + y2i ^ 2) = 0 := by linarith
    have hsq0 : y0r ^ 2 + y0i ^ 2 = 0 := (mul_eq_zero.mp hz1).resolve_left hu.ne'
    have hsq1 : y1r ^ 2 + y1i ^ 2 = 0 := (mul_eq_zero.mp hz2).resolve_left hcoeff2.ne'
    have hsq2 : y2r ^ 2 + y2i ^ 2 = 0 := (mul_eq_zero.mp hz3).resolve_left hcoeff3.ne'
    have hy0r : y0r = 0 :=
      sq_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsq0).1
    have hy0i : y0i = 0 :=
      sq_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsq0).2
    have hy1r : y1r = 0 :=
      sq_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsq1).1
    have hy1i : y1i = 0 :=
      sq_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsq1).2
    have hy2r : y2r = 0 :=
      sq_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsq2).1
    have hy2i : y2i = 0 :=
      sq_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsq2).2
    have hx1r : (x 1).re = 0 := by simpa [y1r, y2r, y2i, hy2r, hy2i] using hy1r
    have hx1i : (x 1).im = 0 := by simpa [y1i, y2r, y2i, hy2r, hy2i] using hy1i
    have hx0r : (x 0).re = 0 := by simpa [y0r, y2r, y2i, hy2r, hy2i, hx1r, hx1i] using hy0r
    have hx0i : (x 0).im = 0 := by simpa [y0i, y2r, y2i, hy2r, hy2i, hx1r, hx1i] using hy0i
    apply hx
    ext i
    fin_cases i
    · exact Complex.ext hx0r hx0i
    · exact Complex.ext hx1r hx1i
    · exact Complex.ext hy2r hy2i

private lemma toep3_det_nonpos_of_minor_eq_zero {a b c d u : ℝ}
    (hu : 0 < u) (hm : u ^ 2 - a ^ 2 - b ^ 2 = 0) :
    toep3DetPoly a b c d u ≤ 0 := by
  have hsq : a ^ 2 + b ^ 2 = u ^ 2 := by linarith
  have hrew : u * toep3DetPoly a b c d u =
      -((a ^ 2 - b ^ 2 - u * c) ^ 2 + (2 * a * b - u * d) ^ 2) := by
    dsimp only [toep3DetPoly]
    have h1 : (a ^ 2 + b ^ 2) ^ 2 = u ^ 4 := by
      calc (a ^ 2 + b ^ 2) ^ 2 = (u ^ 2) ^ 2 := by rw [hsq]
        _ = u ^ 4 := by ring
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2 - u * c), sq_nonneg (2 * a * b - u * d)]
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2 - u * c), sq_nonneg (2 * a * b - u * d)]

private lemma toep3_cont_minor :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.2.2.2.2 ^ 2 - p.1 ^ 2 - p.2.1 ^ 2) := by
  have hc1 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.1) := continuous_fst
  have hc2 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
  have hc5 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  exact ((hc5.pow 2).sub (hc1.pow 2)).sub (hc2.pow 2)

private lemma toep3_cont_det :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      toep3DetPoly p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have hc1 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.1) := continuous_fst
  have hc2 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
  have hc3 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hc4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.2.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hc5 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  unfold toep3DetPoly
  exact (((((((continuous_const.mul (hc1.pow 2)).mul hc3).sub
    ((continuous_const.mul (hc1.pow 2)).mul hc5)).add
    (((continuous_const.mul hc1).mul hc2).mul hc4)).sub
    ((continuous_const.mul (hc2.pow 2)).mul hc3)).sub
    ((continuous_const.mul (hc2.pow 2)).mul hc5)).sub
    ((hc3.pow 2).mul hc5)).sub ((hc4.pow 2).mul hc5) |>.add (hc5.pow 3)

private lemma toep3_linear_comb (p q : ℝ × ℝ × ℝ × ℝ × ℝ) (s t : ℝ) :
    toep3 (s * p.1 + t * q.1) (s * p.2.1 + t * q.2.1) (s * p.2.2.1 + t * q.2.2.1)
      (s * p.2.2.2.1 + t * q.2.2.2.1) (s * p.2.2.2.2 + t * q.2.2.2.2) =
    (s : ℝ) • toep3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 +
    (t : ℝ) • toep3 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toep3, Complex.real_smul] <;> ring

private def toep3PosDefSet : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {p | (toep3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).PosDef}

private lemma toep3PosDefSet_open : IsOpen toep3PosDefSet := by
  have hc5 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hEq : toep3PosDefSet =
      {p : ℝ × ℝ × ℝ × ℝ × ℝ | 0 < p.2.2.2.2} ∩
      {p : ℝ × ℝ × ℝ × ℝ × ℝ | 0 < p.2.2.2.2 ^ 2 - p.1 ^ 2 - p.2.1 ^ 2} ∩
      {p : ℝ × ℝ × ℝ × ℝ × ℝ | 0 < toep3DetPoly p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} := by
    ext p
    simp only [toep3PosDefSet, Set.mem_ofPred_eq, Set.mem_inter_iff, toep3_posDef_iff, and_assoc]
  rw [hEq]
  exact ((isOpen_lt continuous_const hc5).inter (isOpen_lt continuous_const toep3_cont_minor)).inter
    (isOpen_lt continuous_const toep3_cont_det)

private lemma toep3PosDefSet_convex : Convex ℝ toep3PosDefSet := by
  intro p hp q hq s t hs ht hst
  have hp' : (toep3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).PosDef := hp
  have hq' : (toep3 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2).PosDef := hq
  change (toep3 (s * p.1 + t * q.1) (s * p.2.1 + t * q.2.1) (s * p.2.2.1 + t * q.2.2.1)
      (s * p.2.2.2.1 + t * q.2.2.2.1) (s * p.2.2.2.2 + t * q.2.2.2.2)).PosDef
  rw [toep3_linear_comb]
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have ht1 : t = 1 := by linarith
    subst ht1
    simpa using hq'
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hs1 : s = 1 := by linarith
      subst hs1
      simpa using hp'
    · exact (hp'.smul hs_pos).add (hq'.smul ht_pos)

private lemma toep3PosDefSet_closed_in_compl :
    closure toep3PosDefSet ∩ toep3DetZeroᶜ ⊆ toep3PosDefSet := by
  have hc5 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  rintro ⟨a, b, c, d, u⟩ ⟨hcl, hdet_ne⟩
  simp only [Set.mem_compl_iff, toep3DetZero, Set.mem_ofPred_eq] at hdet_ne
  obtain ⟨f, hf_mem, hf_lim⟩ := mem_closure_iff_seq_limit.mp hcl
  have hu_ge : 0 ≤ u :=
    ge_of_tendsto ((hc5.tendsto (a, b, c, d, u)).comp hf_lim)
      (Filter.Eventually.of_forall fun n =>
        le_of_lt ((toep3_posDef_iff (f n).1 (f n).2.1 (f n).2.2.1 (f n).2.2.2.1 (f n).2.2.2.2).mp
          (hf_mem n)).1)
  have hm_ge : 0 ≤ u ^ 2 - a ^ 2 - b ^ 2 :=
    ge_of_tendsto ((toep3_cont_minor.tendsto (a, b, c, d, u)).comp hf_lim)
      (Filter.Eventually.of_forall fun n =>
        le_of_lt ((toep3_posDef_iff (f n).1 (f n).2.1 (f n).2.2.1 (f n).2.2.2.1 (f n).2.2.2.2).mp
          (hf_mem n)).2.1)
  have hd_ge : 0 ≤ toep3DetPoly a b c d u :=
    ge_of_tendsto ((toep3_cont_det.tendsto (a, b, c, d, u)).comp hf_lim)
      (Filter.Eventually.of_forall fun n =>
        le_of_lt ((toep3_posDef_iff (f n).1 (f n).2.1 (f n).2.2.1 (f n).2.2.2.1 (f n).2.2.2.2).mp
          (hf_mem n)).2.2)
  have hd_pos : 0 < toep3DetPoly a b c d u := lt_of_le_of_ne hd_ge (Ne.symm hdet_ne)
  have hu_pos : 0 < u := by
    rcases eq_or_lt_of_le hu_ge with hu0 | hpos
    · have hu0' : u = 0 := hu0.symm
      have hm0 : 0 ≤ -a ^ 2 - b ^ 2 := by
        rw [hu0'] at hm_ge
        linarith only [hm_ge]
      have ha0 : a = 0 := sq_eq_zero_iff.mp (by linarith only [hm0, sq_nonneg a, sq_nonneg b])
      have hb0 : b = 0 := sq_eq_zero_iff.mp (by linarith only [hm0, sq_nonneg a, sq_nonneg b])
      simp [toep3DetPoly, hu0', ha0, hb0] at hd_pos
    · exact hpos
  have hm_pos : 0 < u ^ 2 - a ^ 2 - b ^ 2 := by
    rcases eq_or_lt_of_le hm_ge with hzero | hpos
    · exfalso
      have hle : toep3DetPoly a b c d u ≤ 0 :=
        toep3_det_nonpos_of_minor_eq_zero hu_pos hzero.symm
      linarith only [hle, hd_pos]
    · exact hpos
  exact (toep3_posDef_iff a b c d u).mpr ⟨hu_pos, hm_pos, hd_pos⟩

theorem prove_claim_1 : claim_1 := by
  let p0 : ℝ × ℝ × ℝ × ℝ × ℝ := (0, 0, 0, 0, 1)
  have hp0_mem : p0 ∈ toep3PosDefSet := by
    simp only [toep3PosDefSet, Set.mem_ofPred_eq, p0, toep3_posDef_iff, toep3DetPoly]
    norm_num
  have hP_sub_compl : toep3PosDefSet ⊆ toep3DetZeroᶜ := by
    intro p hp
    simp only [toep3PosDefSet, Set.mem_ofPred_eq, toep3_posDef_iff] at hp
    simp only [Set.mem_compl_iff, toep3DetZero, Set.mem_ofPred_eq]
    linarith [hp.2.2]
  have hP_conn : IsConnected toep3PosDefSet := ⟨⟨p0, hp0_mem⟩, toep3PosDefSet_convex.isPreconnected⟩
  have hP_sub_cc : toep3PosDefSet ⊆ connectedComponentIn toep3DetZeroᶜ p0 :=
    hP_conn.isPreconnected.subset_connectedComponentIn hp0_mem hP_sub_compl
  have hcc_sub_P : connectedComponentIn toep3DetZeroᶜ p0 ⊆ toep3PosDefSet := by
    have hcc_conn : IsPreconnected (connectedComponentIn toep3DetZeroᶜ p0) :=
      isPreconnected_connectedComponentIn
    have hcc_sub_compl : connectedComponentIn toep3DetZeroᶜ p0 ⊆ toep3DetZeroᶜ :=
      connectedComponentIn_subset toep3DetZeroᶜ p0
    have hdisj : connectedComponentIn toep3DetZeroᶜ p0 ⊆
        toep3PosDefSet ∪ (closure toep3PosDefSet)ᶜ := by
      intro p hp
      by_cases h : p ∈ closure toep3PosDefSet
      · exact Or.inl (toep3PosDefSet_closed_in_compl ⟨h, hcc_sub_compl hp⟩)
      · exact Or.inr h
    by_contra hnot
    obtain ⟨q, hq_cc, hq_notP⟩ := Set.not_subset.mp hnot
    have hq_notcl : q ∈ (closure toep3PosDefSet)ᶜ := by
      intro hcl
      exact hq_notP (toep3PosDefSet_closed_in_compl ⟨hcl, hcc_sub_compl hq_cc⟩)
    have hne1 : (connectedComponentIn toep3DetZeroᶜ p0 ∩ toep3PosDefSet).Nonempty :=
      ⟨p0, mem_connectedComponentIn (hP_sub_compl hp0_mem), hp0_mem⟩
    have hne2 : (connectedComponentIn toep3DetZeroᶜ p0 ∩ (closure toep3PosDefSet)ᶜ).Nonempty :=
      ⟨q, hq_cc, hq_notcl⟩
    obtain ⟨r, _, hrP, hrnotcl⟩ :=
      hcc_conn toep3PosDefSet (closure toep3PosDefSet)ᶜ
        toep3PosDefSet_open isClosed_closure.isOpen_compl hdisj hne1 hne2
    exact hrnotcl (subset_closure hrP)
  have hcc_eq : connectedComponentIn toep3DetZeroᶜ p0 = toep3PosDefSet :=
    Set.Subset.antisymm hcc_sub_P hP_sub_cc
  unfold claim_1
  change {p : ℝ × ℝ × ℝ × ℝ × ℝ | (toep3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).PosSemidef} =
      closure (connectedComponentIn toep3DetZeroᶜ p0)
  rw [hcc_eq]
  apply Set.Subset.antisymm
  · rintro ⟨a, b, c, d, u⟩ hpsd
    have hpsd' : (toep3 a b c d u).PosSemidef := hpsd
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    refine ⟨(a, b, c, d, u + δ), ?_, ?_⟩
    · change (toep3 a b c d (u + δ)).PosDef
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨toep3_isHermitian a b c d (u + δ), fun x hx => ?_⟩
      have hnonneg : 0 ≤ (star x ⬝ᵥ toep3 a b c d u *ᵥ x).re :=
        (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd').2 x)).1
      have hnorm_pos : 0 < (x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2 +
          (x 2).re ^ 2 + (x 2).im ^ 2 := by
        have hge : 0 ≤ (x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2 +
            (x 2).re ^ 2 + (x 2).im ^ 2 := by positivity
        refine lt_of_le_of_ne hge (fun hzero => hx ?_)
        have hzero' : (x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2 +
            (x 2).re ^ 2 + (x 2).im ^ 2 = 0 := hzero.symm
        have h0r : (x 0).re = 0 := sq_eq_zero_iff.mp (by
          linarith only [hzero', sq_nonneg (x 0).re, sq_nonneg (x 0).im,
            sq_nonneg (x 1).re, sq_nonneg (x 1).im, sq_nonneg (x 2).re, sq_nonneg (x 2).im])
        have h0i : (x 0).im = 0 := sq_eq_zero_iff.mp (by
          linarith only [hzero', sq_nonneg (x 0).re, sq_nonneg (x 0).im,
            sq_nonneg (x 1).re, sq_nonneg (x 1).im, sq_nonneg (x 2).re, sq_nonneg (x 2).im])
        have h1r : (x 1).re = 0 := sq_eq_zero_iff.mp (by
          linarith only [hzero', sq_nonneg (x 0).re, sq_nonneg (x 0).im,
            sq_nonneg (x 1).re, sq_nonneg (x 1).im, sq_nonneg (x 2).re, sq_nonneg (x 2).im])
        have h1i : (x 1).im = 0 := sq_eq_zero_iff.mp (by
          linarith only [hzero', sq_nonneg (x 0).re, sq_nonneg (x 0).im,
            sq_nonneg (x 1).re, sq_nonneg (x 1).im, sq_nonneg (x 2).re, sq_nonneg (x 2).im])
        have h2r : (x 2).re = 0 := sq_eq_zero_iff.mp (by
          linarith only [hzero', sq_nonneg (x 0).re, sq_nonneg (x 0).im,
            sq_nonneg (x 1).re, sq_nonneg (x 1).im, sq_nonneg (x 2).re, sq_nonneg (x 2).im])
        have h2i : (x 2).im = 0 := sq_eq_zero_iff.mp (by
          linarith only [hzero', sq_nonneg (x 0).re, sq_nonneg (x 0).im,
            sq_nonneg (x 1).re, sq_nonneg (x 1).im, sq_nonneg (x 2).re, sq_nonneg (x 2).im])
        ext i
        fin_cases i
        · exact Complex.ext h0r h0i
        · exact Complex.ext h1r h1i
        · exact Complex.ext h2r h2i
      have hre_add : (star x ⬝ᵥ toep3 a b c d (u + δ) *ᵥ x).re =
          (star x ⬝ᵥ toep3 a b c d u *ᵥ x).re +
          δ * ((x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2 +
            (x 2).re ^ 2 + (x 2).im ^ 2) := by
        rw [toep3_quad_re, toep3_quad_re]
        ring
      rw [Complex.lt_def]
      refine ⟨?_, (toep3_quad_im a b c d (u + δ) x).symm⟩
      rw [hre_add, Complex.zero_re]
      have hmul : 0 < δ * ((x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2 +
          (x 2).re ^ 2 + (x 2).im ^ 2) := mul_pos hδ hnorm_pos
      linarith only [hnonneg, hmul]
    · simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_add_cancel_left, abs_neg,
        abs_of_pos hδ, max_eq_right (le_of_lt hδ)]
      exact half_lt_self hε
  · have hP_sub_psd : toep3PosDefSet ⊆ toep3PosCone := fun p hp => hp.posSemidef
    have hpsd_closed : IsClosed toep3PosCone := by
      have hc1 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.1) := continuous_fst
      have hc2 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
      have hc3 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.2.2.1) :=
        continuous_fst.comp (continuous_snd.comp continuous_snd)
      have hc4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.2.2.2.1) :=
        continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
      have hc5 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.2.2.2.2) :=
        continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
      have hEq : toep3PosCone =
          ⋂ x : Fin 3 → ℂ, {p : ℝ × ℝ × ℝ × ℝ × ℝ |
            0 ≤ (star x ⬝ᵥ toep3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 *ᵥ x).re} := by
        ext ⟨a, b, c, d, u⟩
        simp only [toep3PosCone, Set.mem_ofPred_eq, Set.mem_iInter,
          Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨fun ⟨_, h⟩ x => (Complex.le_def.mp (h x)).1, fun h => ⟨toep3_isHermitian _ _ _ _ _, fun x => ?_⟩⟩
        rw [Complex.le_def]
        exact ⟨h x, (toep3_quad_im a b c d u x).symm⟩
      rw [hEq]
      refine isClosed_iInter fun x => ?_
      have hcont : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
          (star x ⬝ᵥ toep3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 *ᵥ x).re) := by
        simp_rw [toep3_quad_re]
        exact (hc5.mul continuous_const).add
          (continuous_const.mul
            ((((hc1.mul continuous_const).add (hc2.mul continuous_const)).add
              (hc3.mul continuous_const)).add (hc4.mul continuous_const)))
      exact isClosed_Ici.preimage hcont
    exact closure_minimal hP_sub_psd hpsd_closed

/-! ### Proof of claim_2 (Proposition 4.11) -/

theorem prove_claim_2 : claim_2 := by
  intro E _ _ K F hface x hx
  refine ⟨hface.1 hx.1, hx.2.1, fun y hyK hxyK => ?_⟩
  have hyF : y ∈ F := hface.2 x hx.1 y hyK hxyK
  have hxyF : x - y ∈ F := hface.2 x hx.1 (x - y) hxyK (by simpa using hyK)
  exact hx.2.2 y hyF hxyF

/-! ### Proof of claim_3 (Proposition 5.2) -/

theorem prove_claim_3 : claim_3 := by
  intro n m hn hm
  have hnm : n ≤ m := by omega
  have hm_pos : 0 < m := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      let r : ℕ := ((i.val + m - j.val) % m)
      if h1 : r < n then T ⟨r, h1⟩ ⟨0, hn⟩
      else if h2 : m - r < n then T ⟨0, hn⟩ ⟨m - r, h2⟩
      else 0
    refine ⟨C, ?_, ?_⟩
    · intro i₁ j₁ i₂ j₂ hmod
      have heq_r : (i₁.val + m - j₁.val) % m = (i₂.val + m - j₂.val) % m := by
        have h1 : (((i₁.val + m - j₁.val : ℕ) : ℤ) : ZMod m) =
            (((i₂.val + m - j₂.val : ℕ) : ℤ) : ZMod m) := by
          have hij1 : ((i₁.val + m - j₁.val : ℕ) : ℤ) = (i₁ : ℤ) - (j₁ : ℤ) + (m : ℤ) := by
            omega
          have hij2 : ((i₂.val + m - j₂.val : ℕ) : ℤ) = (i₂ : ℤ) - (j₂ : ℤ) + (m : ℤ) := by
            omega
          rw [hij1, hij2]
          simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
          exact hmod
        have : NeZero m := ⟨hm_pos.ne'⟩
        have h2 : (((i₁.val + m - j₁.val) % m : ℕ) : ZMod m) =
            (((i₂.val + m - j₂.val) % m : ℕ) : ZMod m) := by
          simpa [ZMod.natCast_mod] using h1
        have h3 := congrArg ZMod.val h2
        rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hm_pos),
          ZMod.val_natCast_of_lt (Nat.mod_lt _ hm_pos)] at h3
        exact h3
      simp only [C, heq_r]
    · ext i j
      rw [compressMatrix, Matrix.submatrix_apply]
      dsimp only [C, Fin.val_castLE]
      by_cases hij : j.val ≤ i.val
      · have hr : (i.val + m - j.val) % m = i.val - j.val := by
          have : i.val + m - j.val = (i.val - j.val) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        split_ifs with h1 h2
        · apply hT
          simp only [hr]
          omega
        · omega
        · omega
      · have hr : (i.val + m - j.val) % m = m - (j.val - i.val) := by
          have : i.val + m - j.val = m - (j.val - i.val) := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        split_ifs with h1 h2
        · omega
        · apply hT
          simp only [hr]
          omega
        · omega
  · intro C hC i₁ j₁ i₂ j₂ hdiff
    apply hC
    simp only [Fin.val_castLE, hdiff]
  · intro k X _ hX
    exact hX.submatrix (Prod.map id (Fin.castLE hnm))

/-! ### Helper lemmas for Lemma 5.4 and Proposition 5.3 -/

private lemma shiftMatrix_mul_conjTranspose (p : ℕ) [NeZero p] :
    shiftMatrix p * (shiftMatrix p)ᴴ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, shiftMatrix, Matrix.one_apply]
  rw [Finset.sum_eq_single (i - 1)]
  · by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  · intro b _ hb
    have hi : i ≠ b + 1 := by
      intro h
      apply hb
      rw [h]
      ring
    simp [hi]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private lemma shiftMatrix_conjTranspose_mul (p : ℕ) [NeZero p] :
    (shiftMatrix p)ᴴ * shiftMatrix p = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, shiftMatrix, Matrix.one_apply]
  rw [Finset.sum_eq_single (j + 1)]
  · by_cases hij : i = j
    · subst hij
      simp
    · have hi : j + 1 ≠ i + 1 := by
        intro h
        apply hij
        simpa using h.symm
      simp [hij, hi]
  · intro b _ hb
    simp [hb]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private lemma shiftMatrix_inv_eq_conjTranspose (p : ℕ) [NeZero p] :
    (shiftMatrix p)⁻¹ = (shiftMatrix p)ᴴ := by
  exact Matrix.inv_eq_right_inv (shiftMatrix_mul_conjTranspose p)

private lemma shiftMatrix_pow_apply (p : ℕ) [NeZero p] (k : ℕ) (i j : ZMod p) :
    ((shiftMatrix p) ^ k) i j = if i = j + (k : ZMod p) then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, shiftMatrix]
    rw [Finset.sum_eq_single (j + 1)]
    · have hcomm : j + 1 + (k : ZMod p) = j + ((k + 1 : ℕ) : ZMod p) := by
        push_cast
        ring
      rw [hcomm]
      simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact (h (Finset.mem_univ _)).elim

private lemma shiftMatrix_conjTranspose_pow_apply (p : ℕ) [NeZero p] (k : ℕ) (i j : ZMod p) :
    (((shiftMatrix p)ᴴ) ^ k) i j = if j = i + (k : ZMod p) then 1 else 0 := by
  have h1 : ((shiftMatrix p)ᴴ) ^ k = ((shiftMatrix p) ^ k)ᴴ := by
    rw [Matrix.conjTranspose_pow]
  rw [h1, Matrix.conjTranspose_apply, shiftMatrix_pow_apply]
  split_ifs <;> simp

private lemma shiftMatrix_pow_conj_diagonal (p : ℕ) [NeZero p] (k : ℕ) (q : ZMod p → ℂ) :
    (shiftMatrix p) ^ k * Matrix.diagonal q * ((shiftMatrix p)⁻¹) ^ k =
      Matrix.diagonal (fun i => q (i - (k : ZMod p))) := by
  rw [shiftMatrix_inv_eq_conjTranspose]
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, shiftMatrix_pow_apply,
    shiftMatrix_conjTranspose_pow_apply]
  rw [Finset.sum_eq_single (j - (k : ZMod p))]
  · rw [Finset.sum_eq_single (j - (k : ZMod p))]
    · have hj : j - (k : ZMod p) + (k : ZMod p) = j := sub_add_cancel j _
      by_cases hij : i = j
      · subst hij
        simp [hj]
      · simp [hj, hij]
    · intro b _ hb
      simp [hb]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · intro b _ hb
    have hjb : j ≠ b + (k : ZMod p) := by
      intro h
      apply hb
      rw [h]
      ring
    simp [hjb]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private lemma addChar_sum_ne_zero_of_prime {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    (X : Finset (ZMod p)) (hXne : X.Nonempty) (hXtop : X ≠ Finset.univ)
    (χ : AddChar (ZMod p) ℂ) :
    (∑ g ∈ X, χ g) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  set ξ : ℂ := χ 1
  have hξ_pow : ξ ^ p = 1 := by
    have h1 : (p : ℕ) • (1 : ZMod p) = 0 := by simp
    have h2 : χ ((p : ℕ) • (1 : ZMod p)) = (χ 1) ^ p := AddChar.map_nsmul_eq_pow χ p 1
    rw [h1, AddChar.map_zero_eq_one] at h2
    exact h2.symm
  by_cases hξ1 : ξ = 1
  · have htriv : ∀ g : ZMod p, χ g = 1 := by
      intro g
      have hg : g = g.val • (1 : ZMod p) := by simp
      rw [hg, AddChar.map_nsmul_eq_pow, show χ 1 = ξ from rfl, hξ1, one_pow]
    simp only [htriv, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_ne_zero]
    exact hXne.card_pos.ne'
  · have hprim : IsPrimitiveRoot ξ p := by
      rw [IsPrimitiveRoot.iff_def]
      refine ⟨hξ_pow, fun l hl => ?_⟩
      have hdvd_ord : orderOf ξ ∣ p := orderOf_dvd_iff_pow_eq_one.mpr hξ_pow
      have hord_ne1 : orderOf ξ ≠ 1 := fun h1 => hξ1 (orderOf_eq_one_iff.mp h1)
      have hord_eq : orderOf ξ = p := (hp.eq_one_or_self_of_dvd _ hdvd_ord).resolve_left hord_ne1
      rw [← hord_eq]
      exact orderOf_dvd_iff_pow_eq_one.mpr hl
    let A : Polynomial ℚ := ∑ g ∈ X, Polynomial.X ^ g.val
    have hA_eval : Polynomial.aeval ξ A = ∑ g ∈ X, χ g := by
      simp only [A, map_sum, map_pow, Polynomial.aeval_X]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hg : g = g.val • (1 : ZMod p) := by simp
      conv_rhs => rw [hg, AddChar.map_nsmul_eq_pow]
    intro hzero
    rw [← hA_eval] at hzero
    have hmin : minpoly ℚ ξ = Polynomial.cyclotomic p ℚ :=
      (Polynomial.cyclotomic_eq_minpoly_rat hprim hp.pos).symm
    have hdvd : Polynomial.cyclotomic p ℚ ∣ A := by
      rw [← hmin]
      exact minpoly.dvd ℚ ξ hzero
    obtain ⟨Q, hQ⟩ := hdvd
    have hcyc : Polynomial.cyclotomic p ℚ = ∑ i ∈ Finset.range p, Polynomial.X ^ i :=
      Polynomial.cyclotomic_prime ℚ p
    have hsum_coeff : ∀ {ι : Type} (s : Finset ι) (f : ι → Polynomial ℚ) (k : ℕ),
        (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
      intro ι s f k
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Polynomial.coeff_add, ih, Finset.sum_cons]
    have hA_coeff : ∀ k : ℕ, A.coeff k = if hk : k < p then (if ((k : ZMod p) ∈ X) then 1 else 0) else 0 := by
      intro k
      dsimp only [A]
      rw [hsum_coeff]
      simp only [Polynomial.coeff_X_pow]
      by_cases hk : k < p
      · simp only [hk, ↓reduceDIte]
        by_cases hm : (k : ZMod p) ∈ X
        · simp only [hm, ↓reduceIte]
          rw [Finset.sum_eq_single (k : ZMod p)]
          · rw [ZMod.val_natCast_of_lt hk]
            simp
          · intro b _ hb
            have hne : k ≠ b.val := by
              intro h
              apply hb
              rw [h, ZMod.natCast_zmod_val]
            simp [hne]
          · intro h; exact (h hm).elim
        · simp only [hm, ↓reduceIte]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hne : k ≠ b.val := by
            intro h
            apply hm
            rw [h, ZMod.natCast_zmod_val]
            exact hb
          simp [hne]
      · simp only [hk, ↓reduceDIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : k ≠ b.val := by
          have := ZMod.val_lt b
          omega
        simp [hne]
    have hdegA : A.natDegree < p := by
      by_cases hA0 : A = 0
      · rw [hA0, Polynomial.natDegree_zero]
        exact hp.pos
      · by_contra hge
        have hzero_lc : A.coeff A.natDegree = 0 := by
          rw [hA_coeff A.natDegree]
          simp [hge]
        exact Polynomial.leadingCoeff_ne_zero.mpr hA0 hzero_lc
    have hdeg_cyc : (Polynomial.cyclotomic p ℚ).natDegree = p - 1 := by
      rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      rw [hQ0, mul_zero] at hQ
      obtain ⟨g0, hg0⟩ := hXne
      have hc := congrArg (fun f : Polynomial ℚ => f.coeff g0.val) hQ
      rw [hA_coeff g0.val] at hc
      simp only [ZMod.val_lt g0, ↓reduceDIte, ZMod.natCast_zmod_val, hg0, ↓reduceIte,
        Polynomial.coeff_zero] at hc
      norm_num at hc
    have hQ_deg : Q.natDegree = 0 := by
      have hcyc_ne : Polynomial.cyclotomic p ℚ ≠ 0 := Polynomial.cyclotomic_ne_zero p ℚ
      have hmul_deg := Polynomial.natDegree_mul hcyc_ne hQ_ne
      rw [← hQ, hdeg_cyc] at hmul_deg
      omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hQ_deg
    have hAc : A = Polynomial.C c * Polynomial.cyclotomic p ℚ := by
      rw [hQ, ← hc, mul_comm]
    obtain ⟨g1, hg1⟩ := hXne
    have hnotall : ∃ g2 : ZMod p, g2 ∉ X := by
      by_contra hall
      push Not at hall
      apply hXtop
      ext g
      simp [hall g]
    obtain ⟨g2, hg2⟩ := hnotall
    have hc1 : A.coeff g1.val = c := by
      rw [hAc, hcyc, Polynomial.coeff_C_mul, hsum_coeff]
      simp [Polynomial.coeff_X_pow, Finset.mem_range.mpr (ZMod.val_lt g1)]
    have hc2 : A.coeff g2.val = c := by
      rw [hAc, hcyc, Polynomial.coeff_C_mul, hsum_coeff]
      simp [Polynomial.coeff_X_pow, Finset.mem_range.mpr (ZMod.val_lt g2)]
    rw [hA_coeff g1.val] at hc1
    simp only [ZMod.val_lt g1, ↓reduceDIte, ZMod.natCast_zmod_val, hg1, ↓reduceIte] at hc1
    rw [hA_coeff g2.val] at hc2
    simp only [ZMod.val_lt g2, ↓reduceDIte, ZMod.natCast_zmod_val, hg2, ↓reduceIte] at hc2
    linarith

private lemma span_shifts_eq_top_of_prime {p : ℕ} (hp : Nat.Prime p)
    (q : ZMod p → ℂ)
    (hq01 : ∀ g : ZMod p, q g = 0 ∨ q g = 1)
    (hne0 : q ≠ 0) (hne1 : q ≠ fun _ => 1) :
    Submodule.span ℂ (Set.range (fun k : ZMod p => fun i : ZMod p => q (i - k))) = ⊤ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let X : Finset (ZMod p) := Finset.univ.filter (fun g => q g = 1)
  have hXne : X.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne0
    funext g
    rcases hq01 g with h0 | h1
    · exact h0
    · exfalso
      have : g ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ g, h1⟩
      rw [hempty] at this
      exact Finset.notMem_empty g this
  have hXtop : X ≠ Finset.univ := by
    intro htop
    apply hne1
    funext g
    have : g ∈ X := by rw [htop]; exact Finset.mem_univ g
    exact (Finset.mem_filter.mp this).2
  set S : Submodule ℂ (ZMod p → ℂ) :=
    Submodule.span ℂ (Set.range (fun k : ZMod p => fun i : ZMod p => q (i - k)))
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hζ_pow : ζ ^ p = 1 := by
    rw [← Complex.exp_nat_mul]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hmul : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hp0]
    rw [hmul, Complex.exp_two_pi_mul_I]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hm1 : (m : ℂ) * (p : ℂ) = 1 := by
      have h2 : (m : ℂ) * (p : ℂ) * (2 * Real.pi * Complex.I) = 2 * Real.pi * Complex.I := by
        calc (m : ℂ) * (p : ℂ) * (2 * Real.pi * Complex.I)
            = (p : ℂ) * ((m : ℂ) * (2 * Real.pi * Complex.I)) := by ring
          _ = (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) := by rw [← hm]
          _ = 2 * Real.pi * Complex.I := mul_div_cancel₀ _ hp0
      have h2' : ((m : ℂ) * (p : ℂ) - 1) * (2 * Real.pi * Complex.I) = 0 := by
        linear_combination h2
      rcases mul_eq_zero.mp h2' with hmp | h2pi
      · exact sub_eq_zero.mp hmp
      · exfalso
        exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI h2pi
    have hm_int : m * (p : ℤ) = 1 := by exact_mod_cast hm1
    have hp_ge2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    have : (p : ℤ) ∣ 1 := ⟨m, by linarith⟩
    have := Int.le_of_dvd one_pos this
    linarith
  have hchar_mem : ∀ r : ZMod p, (fun i : ZMod p => ζ ^ (r * i).val) ∈ S := by
    intro r
    let χ : AddChar (ZMod p) ℂ :=
      { toFun := fun g => ζ ^ (r * g).val
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun a b => by
          rw [mul_add, ← pow_add]
          have hmod : (r * a + r * b).val = ((r * a).val + (r * b).val) % p := by
            rw [ZMod.val_add]
          have hdiv := Nat.div_add_mod ((r * a).val + (r * b).val) p
          rw [← hdiv, pow_add, pow_mul, hζ_pow, one_pow, one_mul, hmod] }
    let χneg : AddChar (ZMod p) ℂ :=
      { toFun := fun g => χ (-g)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun a b => by rw [neg_add, AddChar.map_add_eq_mul] }
    have hsum_ne : (∑ h ∈ X, χneg h) ≠ 0 :=
      addChar_sum_ne_zero_of_prime hp X hXne hXtop χneg
    have hlin : (∑ k : ZMod p, χ k • (fun i : ZMod p => q (i - k))) =
        (∑ h ∈ X, χneg h) • (fun i : ZMod p => χ i) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hchg : (∑ k : ZMod p, χ k * q (i - k)) = ∑ h : ZMod p, χ (i - h) * q h := by
        refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun k => ?_
        simp [Equiv.subLeft_apply]
      rw [hchg]
      have hfilt : (∑ h : ZMod p, χ (i - h) * q h) = ∑ h ∈ X, χ (i - h) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g => q g = 1)]
        have h1 : (∑ h ∈ Finset.univ.filter (fun g => q g = 1), χ (i - h) * q h) =
            ∑ h ∈ X, χ (i - h) := by
          refine Finset.sum_congr rfl fun h hh => ?_
          rw [(Finset.mem_filter.mp hh).2, mul_one]
        have h2 : (∑ h ∈ Finset.univ.filter (fun g => ¬ q g = 1), χ (i - h) * q h) = 0 := by
          refine Finset.sum_eq_zero fun h hh => ?_
          have hne1' := (Finset.mem_filter.mp hh).2
          rcases hq01 h with h0 | h1'
          · rw [h0, mul_zero]
          · exact (hne1' h1').elim
        rw [h1, h2, add_zero]
      rw [hfilt, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, mul_comm]
      rfl
    have hmem_sum : (∑ k : ZMod p, χ k • (fun i : ZMod p => q (i - k))) ∈ S :=
      Submodule.sum_mem S fun k _ =>
        Submodule.smul_mem S _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [hlin] at hmem_sum
    have hmem_chi : (fun i : ZMod p => χ i) ∈ S := by
      have := Submodule.smul_mem S (∑ h ∈ X, χneg h)⁻¹ hmem_sum
      rwa [inv_smul_smul₀ hsum_ne] at this
    exact hmem_chi
  rw [eq_top_iff]
  intro f _
  have hf_eq : f = ∑ a : ZMod p, f a • (Pi.single a (1 : ℂ)) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hf_eq]
  refine Submodule.sum_mem S fun a _ => Submodule.smul_mem S (f a) ?_
  have hdelta : Pi.single a (1 : ℂ) =
      ((p : ℂ)⁻¹) • ∑ r : ZMod p, ζ ^ (-(r * a)).val • (fun i : ZMod p => ζ ^ (r * i).val) := by
    funext i
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.single_apply]
    have hpow_comb : ∀ r : ZMod p,
        ζ ^ (-(r * a)).val * ζ ^ (r * i).val = ζ ^ (r * (i - a)).val := by
      intro r
      rw [← pow_add]
      have hval : (r * (i - a)).val = ((-(r * a)).val + (r * i).val) % p := by
        rw [← ZMod.val_add]
        congr 1
        ring
      have hdiv := Nat.div_add_mod ((-(r * a)).val + (r * i).val) p
      rw [← hdiv, pow_add, pow_mul, hζ_pow, one_pow, one_mul, hval]
    simp_rw [hpow_comb]
    by_cases hia : i = a
    · subst hia
      simp [Nat.cast_ne_zero.mpr hp.ne_zero]
    · have hne0' : i - a ≠ 0 := sub_ne_zero.mpr hia
      have hsum0 : (∑ r : ZMod p, ζ ^ (r * (i - a)).val) = 0 := by
        have hequiv : (∑ r : ZMod p, ζ ^ (r * (i - a)).val) = ∑ s : ZMod p, ζ ^ s.val := by
          refine Fintype.sum_equiv (Equiv.mulRight₀ (i - a) hne0') _ _ fun r => rfl
        rw [hequiv]
        have hrange : (∑ s : ZMod p, ζ ^ s.val) = ∑ k ∈ Finset.range p, ζ ^ k := by
          refine Finset.sum_bij (fun s _ => s.val) (fun s _ => Finset.mem_range.mpr (ZMod.val_lt s))
            (fun s₁ _ s₂ _ h => by simpa using congrArg (fun k : ℕ => (k : ZMod p)) h)
            (fun k hk => ⟨(k : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
            (fun _ _ => rfl)
        rw [hrange]
        have hgeom := geom_sum_mul ζ p
        rw [hζ_pow, sub_self] at hgeom
        exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)
      rw [hsum0, mul_zero]
      simp [hia]
  rw [hdelta]
  exact Submodule.smul_mem S _ (Submodule.sum_mem S fun r _ =>
    Submodule.smul_mem S _ (hchar_mem r))

/-! ### Proof of claim_5 (Lemma 5.4) -/

theorem prove_claim_5 : claim_5 := by
  intro n hp
  have : NeZero (2 * n - 1) := ⟨hp.ne_zero⟩
  refine ⟨fun X hXne hXtop χ => addChar_sum_ne_zero_of_prime hp X hXne hXtop χ, ?_⟩
  intro q _ hq_idem _ _ hne0 hne1
  have hq01 : ∀ g : ZMod (2 * n - 1), q g = 0 ∨ q g = 1 := by
    intro g
    have hg := congrFun (congrFun hq_idem g) g
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hg
    have : q g * (q g - 1) = 0 := by linear_combination hg
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hqne0 : q ≠ 0 := by
    intro h
    apply hne0
    rw [h]
    exact Matrix.diagonal_zero
  have hqne1 : q ≠ fun _ => 1 := by
    intro h
    apply hne1
    rw [h]
    exact Matrix.diagonal_one
  have hspan_fun := span_shifts_eq_top_of_prime hp q hq01 hqne0 hqne1
  have hset : Set.range (fun k : ZMod (2 * n - 1) =>
      (shiftMatrix (2 * n - 1)) ^ k.val * Matrix.diagonal q *
        ((shiftMatrix (2 * n - 1))⁻¹) ^ k.val) =
      (Matrix.diagonalLinearMap (ZMod (2 * n - 1)) ℂ ℂ) ''
        Set.range (fun k : ZMod (2 * n - 1) => fun i : ZMod (2 * n - 1) => q (i - k)) := by
    ext M
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      change Matrix.diagonal (fun i => q (i - k)) = _
      rw [shiftMatrix_pow_conj_diagonal, ZMod.natCast_zmod_val]
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      change _ = Matrix.diagonal (fun i => q (i - k))
      rw [shiftMatrix_pow_conj_diagonal, ZMod.natCast_zmod_val]
  rw [hset, ← Submodule.map_span, hspan_fun, Submodule.map_top]

/-! ### Proof of claim_4 (Proposition 5.3) -/

private lemma finrank_toeplitzSubmodule (n : ℕ) (hn : 0 < n) :
    Module.finrank ℂ (toeplitzSubmodule n) = 2 * n - 1 := by
  let e : toeplitzSubmodule n ≃ₗ[ℂ] (Fin (2 * n - 1) → ℂ) :=
    { toFun := fun T d =>
        if h : d.val < n then T.1 ⟨d.val, h⟩ ⟨0, hn⟩
        else T.1 ⟨0, hn⟩ ⟨d.val - (n - 1), by omega⟩
      map_add' := fun A B => by
        ext d; by_cases h : d.val < n <;> simp [h]
      map_smul' := fun c A => by
        ext d; by_cases h : d.val < n <;> simp [h]
      invFun := fun v =>
        ⟨fun i j =>
          if h : j.val ≤ i.val then v ⟨i.val - j.val, by omega⟩
          else v ⟨(j.val - i.val) + (n - 1), by omega⟩, by
          intro i₁ j₁ i₂ j₂ hdiff
          dsimp only
          by_cases h1 : j₁.val ≤ i₁.val
          · have h2 : j₂.val ≤ i₂.val := by omega
            simp only [h1, h2, ↓reduceDIte]
            congr 1; ext; dsimp; omega
          · have h2 : ¬ j₂.val ≤ i₂.val := by omega
            simp only [h1, h2, ↓reduceDIte]
            congr 1; ext; dsimp; omega⟩
      left_inv := fun T => by
        ext i j
        dsimp only
        by_cases h : j.val ≤ i.val
        · have hlt : i.val - j.val < n := by omega
          simp only [h, hlt, ↓reduceDIte]
          apply T.2
          dsimp; omega
        · have hnotlt : ¬ j.val - i.val + (n - 1) < n := by omega
          simp only [h, hnotlt, ↓reduceDIte]
          apply T.2
          dsimp; omega
      right_inv := fun v => by
        ext d
        dsimp only
        by_cases h : d.val < n
        · simp only [h, Nat.zero_le, ↓reduceDIte, Nat.sub_zero, Fin.eta]
        · have hnotle : ¬ d.val - (n - 1) ≤ 0 := by omega
          simp only [h, hnotle, ↓reduceDIte]
          congr 1; ext; dsimp; omega }
  rw [e.finrank_eq, Module.finrank_fin_fun]

theorem prove_claim_4 : claim_4 := by
  intro n hp
  have : NeZero (2 * n - 1) := ⟨hp.ne_zero⟩
  have hn2 : 2 ≤ n := by
    have := hp.two_le
    omega
  have hn : 0 < n := by omega
  set p : ℕ := 2 * n - 1
  have hp_eq : p = 2 * n - 1 := rfl
  refine ⟨?_, ?_⟩
  · have hdim : Module.finrank ℂ (ZMod p → toeplitzSubmodule n) =
        Module.finrank ℂ (Matrix (ZMod p) (ZMod p) ℂ) := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, ZMod.card,
        smul_eq_mul, finrank_toeplitzSubmodule n hn, Module.finrank_matrix,
        Module.finrank_self, ZMod.card, mul_one]
    suffices hsurj : Function.Surjective (phiMap n) from
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩
    have hsurj_diag : ∀ j : ZMod p, ∀ d : ZMod p → ℂ,
        ((shiftMatrix p) ^ j.val * Matrix.diagonal d) ∈ LinearMap.range (phiMap n) := by
      intro j d
      let r : ℤ := if j.val < n then (j.val : ℤ) else (j.val : ℤ) - (p : ℤ)
      have hr_bound : -(n : ℤ) + 1 ≤ r ∧ r ≤ (n : ℤ) - 1 := by
        have hjlt := ZMod.val_lt j
        dsimp only [r]
        split_ifs <;> omega
      have hr_cast : (r : ZMod p) = j := by
        dsimp only [r]
        split_ifs
        · simp
        · simp [Int.cast_sub]
      let τ : toeplitzSubmodule n :=
        ⟨fun a b => if (a : ℤ) - (b : ℤ) = r then 1 else 0, by
          intro i₁ j₁ i₂ j₂ hdiff
          dsimp only
          rw [hdiff]⟩
      let q : ZMod p → ℂ := fun c =>
        if c.val < n ∧ (c + j).val < n then 1 else 0
      have hpad_τ : padToeplitz (p := p) τ.1 = (shiftMatrix p) ^ j.val * Matrix.diagonal q := by
        ext a b
        simp only [padToeplitz, τ, Matrix.mul_apply, shiftMatrix_pow_apply, Matrix.diagonal_apply,
          q, ZMod.natCast_zmod_val]
        rw [Finset.sum_eq_single b]
        · by_cases ha : a.val < n
          · simp only [ha, ↓reduceDIte]
            by_cases hb : b.val < n
            · simp only [hb, ↓reduceDIte]
              have hab_iff : ((a.val : ℤ) - (b.val : ℤ) = r) ↔
                  (a = b + j ∧ b.val < n ∧ (b + j).val < n) := by
                constructor
                · intro hsub
                  have ha_eq : a = b + j := by
                    have h1 : ((a.val : ℤ) : ZMod p) = ((b.val : ℤ) : ZMod p) + (r : ZMod p) := by
                      rw [← Int.cast_add, ← hsub]
                      ring_nf
                    simpa [hr_cast] using h1
                  refine ⟨ha_eq, hb, ?_⟩
                  rwa [← ha_eq]
                · rintro ⟨ha_eq, -, hbj⟩
                  have hmod : ((a.val : ℤ) - (b.val : ℤ) : ZMod p) = (r : ZMod p) := by
                    rw [hr_cast, ha_eq]
                    simp
                  have hdiv : (p : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ) - r) := by
                    have : (((a.val : ℤ) - (b.val : ℤ) - r : ℤ) : ZMod p) = 0 := by
                      simpa [sub_eq_zero] using hmod
                    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
                  obtain ⟨t, ht⟩ := hdiv
                  have hpZ : (p : ℤ) = 2 * (n : ℤ) - 1 := by omega
                  have ht0 : t = 0 := by
                    by_contra htnz
                    rcases lt_or_gt_of_ne htnz with hlt | hgt
                    · have : (p : ℤ) * t ≤ -(p : ℤ) := by nlinarith
                      omega
                    · have : (p : ℤ) ≤ (p : ℤ) * t := by nlinarith
                      omega
                  subst ht0
                  rw [mul_zero] at ht
                  omega
              by_cases hsub : (a.val : ℤ) - (b.val : ℤ) = r
              · simp only [hsub, ↓reduceIte]
                obtain ⟨h1, _, h3⟩ := hab_iff.mp hsub
                simp [h1, h3]
              · simp only [hsub, ↓reduceIte]
                by_cases h1 : a = b + j
                · by_cases h23 : b.val < n ∧ (b + j).val < n
                  · exact (hsub (hab_iff.mpr ⟨h1, h23⟩)).elim
                  · exfalso
                    exact h23 ⟨hb, by rwa [← h1]⟩
                · simp [h1]
            · simp only [hb, ↓reduceDIte]
              simp
          · simp only [ha, ↓reduceDIte]
            by_cases h1 : a = b + j
            · have hnot : ¬ (b.val < n ∧ (b + j).val < n) := by
                rw [← h1]
                exact fun h => ha h.2
              simp [h1, hnot]
            · simp [h1]
        · intro c _ hc
          simp [hc]
        · intro h
          exact (h (Finset.mem_univ _)).elim
      have hq01 : ∀ c : ZMod p, q c = 0 ∨ q c = 1 := by
        intro c
        dsimp only [q]
        split_ifs <;> simp
      have hqne0 : q ≠ 0 := by
        intro hq0
        by_cases hj : j.val < n
        · have h0 := congrFun hq0 (0 : ZMod p)
          simp only [q, ZMod.val_zero, zero_add, Pi.zero_apply, hn, hj, and_self, ↓reduceIte] at h0
          exact one_ne_zero h0
        · let c0 : ZMod p := ((n - 1 : ℕ) : ZMod p)
          have hc0 : c0.val = n - 1 := ZMod.val_natCast_of_lt (by omega)
          have hcj : (c0 + j).val = (n - 1) + j.val - p := by
            have hjlt := ZMod.val_lt j
            rw [ZMod.val_add, hc0]
            have h1 : n - 1 + j.val = (n - 1 + j.val - p) + p := by omega
            conv_lhs => rw [h1]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h0 := congrFun hq0 c0
          have hjlt := ZMod.val_lt j
          have hcond : c0.val < n ∧ (c0 + j).val < n := ⟨by omega, by omega⟩
          simp only [q, hcond, Pi.zero_apply] at h0
          exact one_ne_zero h0
      have hqne1 : q ≠ fun _ => 1 := by
        intro hq1
        let c1 : ZMod p := ((n : ℕ) : ZMod p)
        have hc1 : c1.val = n := ZMod.val_natCast_of_lt (by omega)
        have h1 := congrFun hq1 c1
        simp only [q, hc1, lt_irrefl, false_and, ↓reduceIte] at h1
        exact zero_ne_one h1
      have hspan := span_shifts_eq_top_of_prime hp q hq01 hqne0 hqne1
      have hd_mem : d ∈ Submodule.span ℂ
          (Set.range (fun k : ZMod p => fun c : ZMod p => q (c - k))) := by
        rw [hspan]
        trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hd_mem
      obtain ⟨f, hf⟩ := hd_mem
      refine ⟨fun k => f k • τ, ?_⟩
      change ∑ k : ZMod p, (shiftMatrix p) ^ k.val * padToeplitz (f k • τ.1) *
          ((shiftMatrix p)⁻¹) ^ k.val = (shiftMatrix p) ^ j.val * Matrix.diagonal d
      have hterm : ∀ k : ZMod p,
          (shiftMatrix p) ^ k.val * padToeplitz (p := p) (f k • τ.1) *
            ((shiftMatrix p)⁻¹) ^ k.val =
          (shiftMatrix p) ^ j.val *
            (f k • Matrix.diagonal (fun c : ZMod p => q (c - k))) := by
        intro k
        have hpad_smul : padToeplitz (p := p) (f k • τ.1) = f k • padToeplitz (p := p) τ.1 := by
          ext a b
          by_cases ha : a.val < n <;> by_cases hb : b.val < n <;> simp [padToeplitz, ha, hb]
        rw [hpad_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hpad_τ]
        congr 1
        have hcomm : (shiftMatrix p) ^ k.val * (shiftMatrix p) ^ j.val =
            (shiftMatrix p) ^ j.val * (shiftMatrix p) ^ k.val := by
          rw [← pow_add, ← pow_add, add_comm]
        calc (shiftMatrix p) ^ k.val * ((shiftMatrix p) ^ j.val * Matrix.diagonal q) *
              ((shiftMatrix p)⁻¹) ^ k.val
            = ((shiftMatrix p) ^ k.val * (shiftMatrix p) ^ j.val) * Matrix.diagonal q *
              ((shiftMatrix p)⁻¹) ^ k.val := by simp [Matrix.mul_assoc]
          _ = (shiftMatrix p) ^ j.val *
              ((shiftMatrix p) ^ k.val * Matrix.diagonal q * ((shiftMatrix p)⁻¹) ^ k.val) := by
                rw [hcomm]; simp [Matrix.mul_assoc]
          _ = (shiftMatrix p) ^ j.val * Matrix.diagonal (fun c => q (c - k)) := by
                rw [shiftMatrix_pow_conj_diagonal, ZMod.natCast_zmod_val]
      simp_rw [hterm]
      rw [← Matrix.mul_sum]
      congr 1
      ext a b
      have hfa := congrFun hf a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hfa
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab
        simpa using hfa
      · simp [hab]
    intro M
    have hM_decomp : M = ∑ j : ZMod p,
        (shiftMatrix p) ^ j.val * Matrix.diagonal (fun c : ZMod p => M (c + j) c) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.mul_apply, shiftMatrix_pow_apply, Matrix.diagonal_apply,
        ZMod.natCast_zmod_val]
      rw [Finset.sum_eq_single (a - b)]
      · rw [Finset.sum_eq_single b]
        · have hab : b + (a - b) = a := add_sub_cancel b a
          simp [hab]
        · intro c _ hcb
          simp [hcb]
        · intro h
          exact (h (Finset.mem_univ _)).elim
      · intro j _ hj
        rw [Finset.sum_eq_single b]
        · have hne : a ≠ b + j := by
            intro h
            apply hj
            rw [h]
            ring
          simp [hne]
        · intro c _ hcb
          simp [hcb]
        · intro h
          exact (h (Finset.mem_univ _)).elim
      · intro h
        exact (h (Finset.mem_univ _)).elim
    rw [hM_decomp]
    exact Submodule.sum_mem (LinearMap.range (phiMap n)) fun j _ =>
      hsurj_diag j (fun c => M (c + j) c)
  · intro m X hX
    let Y : Matrix (Fin m × ZMod p × Fin n) (Fin m × ZMod p × Fin n) ℂ :=
      fun a b => if a.2.1 = b.2.1 then (X a.1 b.1 a.2.1).1 a.2.2 b.2.2 else 0
    have hY : Y.PosSemidef := hX
    have hsum_eq : (fun (a : Fin m × ZMod p) (b : Fin m × ZMod p) =>
          phiMap n (X a.1 b.1) a.2 b.2) =
        ∑ k : ZMod p,
          let B : Matrix (Fin m × ZMod p) (Fin m × ZMod p × Fin n) ℂ :=
            fun a c =>
              if a.1 = c.1 ∧ c.2.1 = k then
                (shiftMatrix p ^ k.val) a.2 (c.2.2.val : ZMod p)
              else 0
          B * Y * Bᴴ := by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      simp only [Matrix.sum_apply, phiMap, LinearMap.coe_mk, AddHom.coe_mk,
        shiftMatrix_inv_eq_conjTranspose]
      refine Finset.sum_congr rfl fun k _ => ?_
      let B : Matrix (Fin m × ZMod p) (Fin m × ZMod p × Fin n) ℂ :=
        fun a c =>
          if a.1 = c.1 ∧ c.2.1 = k then
            (shiftMatrix p ^ k.val) a.2 (c.2.2.val : ZMod p)
          else 0
      change ((shiftMatrix p ^ k.val * padToeplitz (p := p) (X a1 b1 k).1 *
            ((shiftMatrix p)ᴴ) ^ k.val) a2 b2) = (B * Y * Bᴴ) (a1, a2) (b1, b2)
      have hlhs : ((shiftMatrix p ^ k.val * padToeplitz (p := p) (X a1 b1 k).1 *
            ((shiftMatrix p)ᴴ) ^ k.val) a2 b2) =
          ∑ r : Fin n, ∑ s : Fin n,
            (shiftMatrix p ^ k.val) a2 (r.val : ZMod p) *
            (X a1 b1 k).1 r s *
            star ((shiftMatrix p ^ k.val) b2 (s.val : ZMod p)) := by
        simp only [Matrix.mul_apply, padToeplitz, shiftMatrix_conjTranspose_pow_apply,
          shiftMatrix_pow_apply]
        have hstep1 :
            (∑ x : ZMod p,
              (∑ y : ZMod p,
                (if a2 = y + (k.val : ZMod p) then (1 : ℂ) else 0) *
                (if hy : y.val < n then
                  if hx : x.val < n then (X a1 b1 k).1 ⟨y.val, hy⟩ ⟨x.val, hx⟩ else 0
                 else 0)) *
              (if b2 = x + (k.val : ZMod p) then (1 : ℂ) else 0)) =
            (if hy : (a2 - (k.val : ZMod p)).val < n then
              if hx : (b2 - (k.val : ZMod p)).val < n then
                (X a1 b1 k).1 ⟨(a2 - (k.val : ZMod p)).val, hy⟩ ⟨(b2 - (k.val : ZMod p)).val, hx⟩
              else 0
             else 0) := by
          rw [Finset.sum_eq_single (b2 - (k.val : ZMod p))]
          · have hb2 : b2 - (k.val : ZMod p) + (k.val : ZMod p) = b2 := sub_add_cancel b2 _
            simp only [hb2, ↓reduceIte, mul_one]
            rw [Finset.sum_eq_single (a2 - (k.val : ZMod p))]
            · have ha2 : a2 - (k.val : ZMod p) + (k.val : ZMod p) = a2 := sub_add_cancel a2 _
              simp only [ha2, ↓reduceIte, one_mul]
            · intro y _ hy
              have hne : a2 ≠ y + (k.val : ZMod p) := by
                intro h; apply hy; rw [h]; ring
              simp only [hne, ↓reduceIte, zero_mul]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro x _ hx
            have hne : b2 ≠ x + (k.val : ZMod p) := by
              intro h; apply hx; rw [h]; ring
            simp only [hne, ↓reduceIte, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hstep2 :
            (∑ r : Fin n, ∑ s : Fin n,
              (if a2 = (r.val : ZMod p) + (k.val : ZMod p) then (1 : ℂ) else 0) *
              (X a1 b1 k).1 r s *
              star (if b2 = (s.val : ZMod p) + (k.val : ZMod p) then (1 : ℂ) else 0)) =
            (if hy : (a2 - (k.val : ZMod p)).val < n then
              if hx : (b2 - (k.val : ZMod p)).val < n then
                (X a1 b1 k).1 ⟨(a2 - (k.val : ZMod p)).val, hy⟩ ⟨(b2 - (k.val : ZMod p)).val, hx⟩
              else 0
             else 0) := by
          by_cases hy : (a2 - (k.val : ZMod p)).val < n
          · simp only [hy, ↓reduceDIte]
            rw [Finset.sum_eq_single (⟨(a2 - (k.val : ZMod p)).val, hy⟩ : Fin n)]
            · have ha2 : ((a2 - (k.val : ZMod p)).val : ZMod p) + (k.val : ZMod p) = a2 := by
                rw [ZMod.natCast_zmod_val]; ring
              by_cases hx : (b2 - (k.val : ZMod p)).val < n
              · simp only [hx, ↓reduceDIte]
                rw [Finset.sum_eq_single (⟨(b2 - (k.val : ZMod p)).val, hx⟩ : Fin n)]
                · have hb2 : ((b2 - (k.val : ZMod p)).val : ZMod p) + (k.val : ZMod p) = b2 := by
                    rw [ZMod.natCast_zmod_val]; ring
                  simp only [ha2, hb2, ↓reduceIte, one_mul, star_one, mul_one]
                · intro s _ hs
                  have hne : b2 ≠ (s.val : ZMod p) + (k.val : ZMod p) := by
                    intro h
                    apply hs
                    ext
                    have h1 : (s.val : ZMod p) = b2 - (k.val : ZMod p) := by rw [h]; ring
                    have h2 := congrArg ZMod.val h1
                    rw [ZMod.val_natCast_of_lt (by omega)] at h2
                    exact h2
                  simp only [hne, ↓reduceIte, star_zero, mul_zero]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · simp only [hx, ↓reduceDIte]
                refine Finset.sum_eq_zero fun s _ => ?_
                have hne : b2 ≠ (s.val : ZMod p) + (k.val : ZMod p) := by
                  intro h
                  have h1 : (s.val : ZMod p) = b2 - (k.val : ZMod p) := by rw [h]; ring
                  have h2 := congrArg ZMod.val h1
                  rw [ZMod.val_natCast_of_lt (by omega)] at h2
                  exact hx (h2 ▸ s.isLt)
                simp only [hne, ↓reduceIte, star_zero, mul_zero]
            · intro r _ hr
              refine Finset.sum_eq_zero fun s _ => ?_
              have hne : a2 ≠ (r.val : ZMod p) + (k.val : ZMod p) := by
                intro h
                apply hr
                ext
                have h1 : (r.val : ZMod p) = a2 - (k.val : ZMod p) := by rw [h]; ring
                have h2 := congrArg ZMod.val h1
                rw [ZMod.val_natCast_of_lt (by omega)] at h2
                exact h2
              simp only [hne, ↓reduceIte, zero_mul]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp only [hy, ↓reduceDIte]
            refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
            have hne : a2 ≠ (r.val : ZMod p) + (k.val : ZMod p) := by
              intro h
              have h1 : (r.val : ZMod p) = a2 - (k.val : ZMod p) := by rw [h]; ring
              have h2 := congrArg ZMod.val h1
              rw [ZMod.val_natCast_of_lt (by omega)] at h2
              exact hy (h2 ▸ r.isLt)
            simp only [hne, ↓reduceIte, zero_mul]
        rw [hstep1, ← hstep2]
      rw [hlhs, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single b1]
      · rw [Fintype.sum_prod_type, Fintype.sum_eq_single k]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single a1]
          · rw [Fintype.sum_prod_type, Fintype.sum_eq_single k]
            · rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Matrix.conjTranspose_apply]
              simp [B, Y]
            · intro k' hk'
              refine Finset.sum_eq_zero fun r _ => ?_
              simp [B, Y, hk']
          · intro a1' ha1'
            refine Finset.sum_eq_zero fun c _ => ?_
            simp [B, Y, Ne.symm ha1']
        · intro k' hk'
          refine Finset.sum_eq_zero fun s _ => ?_
          rw [Matrix.conjTranspose_apply]
          simp [B, hk']
      · intro b1' hb1'
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [Matrix.conjTranspose_apply]
        simp [B, Ne.symm hb1']
    rw [hsum_eq]
    exact Matrix.posSemidef_sum Finset.univ fun k _ => hY.mul_mul_conjTranspose_same _

end Audit.A3048
