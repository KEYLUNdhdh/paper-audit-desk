import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic

set_option autoImplicit false

namespace Audit.A2670

abbrev Tensor3 (I₁ I₂ I₃ : ℕ) := Fin I₁ → Fin I₂ → Fin I₃ → ℝ

abbrev Block3 (I₁ I₂ I₃ : ℕ) := Fin 3 → Tensor3 I₁ I₂ I₃

def inner3 {I₁ I₂ I₃ : ℕ} (X Y : Tensor3 I₁ I₂ I₃) : ℝ :=
  ∑ i : Fin I₁, ∑ j : Fin I₂, ∑ k : Fin I₃, X i j k * Y i j k

noncomputable def frobNorm3 {I₁ I₂ I₃ : ℕ} (X : Tensor3 I₁ I₂ I₃) : ℝ :=
  Real.sqrt (inner3 X X)

def l1Norm3 {I₁ I₂ I₃ : ℕ} (X : Tensor3 I₁ I₂ I₃) : ℝ :=
  ∑ i : Fin I₁, ∑ j : Fin I₂, ∑ k : Fin I₃, |X i j k|

def innerBlock {I₁ I₂ I₃ : ℕ} (F G : Block3 I₁ I₂ I₃) : ℝ :=
  ∑ d : Fin 3, inner3 (F d) (G d)

noncomputable def frobNormBlock {I₁ I₂ I₃ : ℕ} (F : Block3 I₁ I₂ I₃) : ℝ :=
  Real.sqrt (innerBlock F F)

def l1NormBlock {I₁ I₂ I₃ : ℕ} (F : Block3 I₁ I₂ I₃) : ℝ :=
  ∑ d : Fin 3, l1Norm3 (F d)

def mode1Prod {r₁ r₂ r₃ I₁ : ℕ} (C : Tensor3 r₁ r₂ r₃) (U₁ : Matrix (Fin I₁) (Fin r₁) ℝ) :
    Tensor3 I₁ r₂ r₃ :=
  fun i₁ i₂ i₃ => ∑ k : Fin r₁, C k i₂ i₃ * U₁ i₁ k

def mode2Prod {I₁ r₂ r₃ I₂ : ℕ} (C : Tensor3 I₁ r₂ r₃) (U₂ : Matrix (Fin I₂) (Fin r₂) ℝ) :
    Tensor3 I₁ I₂ r₃ :=
  fun i₁ i₂ i₃ => ∑ k : Fin r₂, C i₁ k i₃ * U₂ i₂ k

def mode3Prod {I₁ I₂ r₃ I₃ : ℕ} (C : Tensor3 I₁ I₂ r₃) (U₃ : Matrix (Fin I₃) (Fin r₃) ℝ) :
    Tensor3 I₁ I₂ I₃ :=
  fun i₁ i₂ i₃ => ∑ k : Fin r₃, C i₁ i₂ k * U₃ i₃ k

def tuckerProd {I₁ I₂ I₃ r₁ r₂ r₃ : ℕ} (C : Tensor3 r₁ r₂ r₃)
    (U₁ : Matrix (Fin I₁) (Fin r₁) ℝ) (U₂ : Matrix (Fin I₂) (Fin r₂) ℝ)
    (U₃ : Matrix (Fin I₃) (Fin r₃) ℝ) : Tensor3 I₁ I₂ I₃ :=
  mode3Prod (mode2Prod (mode1Prod C U₁) U₂) U₃

def prevIdx {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val = 0 then ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) Nat.one_pos⟩
  else ⟨i.val - 1, by omega⟩

def diff3D {I₁ I₂ I₃ : ℕ} (w₁ w₂ w₃ : ℝ) (X : Tensor3 I₁ I₂ I₃) : Block3 I₁ I₂ I₃
  | ⟨0, _⟩ => fun i j k => w₁ * (X i j k - X i j (prevIdx k))
  | ⟨1, _⟩ => fun i j k => w₂ * (X i j k - X i (prevIdx j) k)
  | ⟨2, _⟩ => fun i j k => w₃ * (X i j k - X (prevIdx i) j k)

noncomputable def softThreshPrinted (Δ x : ℝ) : ℝ :=
  if x > Δ then x - Δ else if x < Δ then x + Δ else 0

noncomputable def softThreshIntended (Δ x : ℝ) : ℝ :=
  if x > Δ then x - Δ else if x < -Δ then x + Δ else 0

noncomputable def applyTensor3 {I₁ I₂ I₃ : ℕ} (f : ℝ → ℝ) (X : Tensor3 I₁ I₂ I₃) :
    Tensor3 I₁ I₂ I₃ :=
  fun i j k => f (X i j k)

noncomputable def applyBlock3 {I₁ I₂ I₃ : ℕ} (f : ℝ → ℝ) (F : Block3 I₁ I₂ I₃) :
    Block3 I₁ I₂ I₃ :=
  fun d i j k => f (F d i j k)

/-- Section III.C Step 1: Equivalence of the X-subproblem from Eq. (5) to the Tucker approximation problem. -/
def claim_1 : Prop :=
  ∀ (I₁ I₂ I₃ r₁ r₂ r₃ : ℕ), r₁ ≤ I₁ → r₂ ≤ I₂ → r₃ ≤ I₃ →
  ∀ (μ : ℝ), 0 < μ →
  ∀ (Y S N Z Γ₁ Γ₂ : Tensor3 I₁ I₂ I₃)
    (C : Tensor3 r₁ r₂ r₃)
    (U₁ : Matrix (Fin I₁) (Fin r₁) ℝ)
    (U₂ : Matrix (Fin I₂) (Fin r₂) ℝ)
    (U₃ : Matrix (Fin I₃) (Fin r₃) ℝ),
    U₁.transpose * U₁ = 1 → U₂.transpose * U₂ = 1 → U₃.transpose * U₃ = 1 →
    let obj1 (X : Tensor3 I₁ I₂ I₃) : ℝ :=
      inner3 Γ₁ (Y - X - S - N) + inner3 Γ₂ (X - Z) +
      (μ / 2) * (frobNorm3 (Y - X - S - N) ^ 2 + frobNorm3 (X - Z) ^ 2)
    let M : Tensor3 I₁ I₂ I₃ :=
      fun i j k => (1 / 2 : ℝ) * (Y i j k - S i j k - N i j k + Z i j k + (Γ₁ i j k - Γ₂ i j k) / μ)
    let obj2 (X : Tensor3 I₁ I₂ I₃) : ℝ :=
      μ * frobNorm3 (X - M) ^ 2
    ((∀ (C' : Tensor3 r₁ r₂ r₃)
        (U₁' : Matrix (Fin I₁) (Fin r₁) ℝ)
        (U₂' : Matrix (Fin I₂) (Fin r₂) ℝ)
        (U₃' : Matrix (Fin I₃) (Fin r₃) ℝ),
        U₁'.transpose * U₁' = 1 → U₂'.transpose * U₂' = 1 → U₃'.transpose * U₃' = 1 →
        obj1 (tuckerProd C U₁ U₂ U₃) ≤ obj1 (tuckerProd C' U₁' U₂' U₃')) ↔
     (∀ (C' : Tensor3 r₁ r₂ r₃)
        (U₁' : Matrix (Fin I₁) (Fin r₁) ℝ)
        (U₂' : Matrix (Fin I₂) (Fin r₂) ℝ)
        (U₃' : Matrix (Fin I₃) (Fin r₃) ℝ),
        U₁'.transpose * U₁' = 1 → U₂'.transpose * U₂' = 1 → U₃'.transpose * U₃' = 1 →
        obj2 (tuckerProd C U₁ U₂ U₃) ≤ obj2 (tuckerProd C' U₁' U₂' U₃')))

/-- Section III.C Step 2: Optimality equivalence of the Z-subproblem with the linear system. -/
def claim_2 : Prop :=
  ∀ (I₁ I₂ I₃ : ℕ) (μ : ℝ), 0 < μ →
  ∀ (Dw : Tensor3 I₁ I₂ I₃ →ₗ[ℝ] Block3 I₁ I₂ I₃)
    (DwAdj : Block3 I₁ I₂ I₃ →ₗ[ℝ] Tensor3 I₁ I₂ I₃),
    (∀ (U : Tensor3 I₁ I₂ I₃) (V : Block3 I₁ I₂ I₃), innerBlock (Dw U) V = inner3 U (DwAdj V)) →
  ∀ (X Γ₂ : Tensor3 I₁ I₂ I₃) (F Γ₃ : Block3 I₁ I₂ I₃) (Z : Tensor3 I₁ I₂ I₃),
    let obj (W : Tensor3 I₁ I₂ I₃) : ℝ :=
      inner3 Γ₂ (X - W) + innerBlock Γ₃ (Dw W - F) +
      (μ / 2) * (frobNorm3 (X - W) ^ 2 + frobNormBlock (Dw W - F) ^ 2)
    ((∀ W : Tensor3 I₁ I₂ I₃, obj Z ≤ obj W) ↔
     μ • Z + μ • DwAdj (Dw Z) = μ • X + μ • DwAdj F + Γ₂ - DwAdj Γ₃)

/-- Section III.C Step 3, Eq. (8) (as printed): F-subproblem update using the printed soft-thresholding formula. -/
def claim_3 : Prop :=
  ∀ (I₁ I₂ I₃ : ℕ), 0 < I₁ → 0 < I₂ → 0 < I₃ →
  ∀ (τ μ w₁ w₂ w₃ : ℝ), 0 < τ → 0 < μ → 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ →
  ∀ (Z : Tensor3 I₁ I₂ I₃) (Γ₃ : Block3 I₁ I₂ I₃),
    let DZ : Block3 I₁ I₂ I₃ := diff3D w₁ w₂ w₃ Z
    let Fstar : Block3 I₁ I₂ I₃ :=
      applyBlock3 (softThreshPrinted (τ / μ)) (DZ + (1 / μ) • Γ₃)
    let obj (F : Block3 I₁ I₂ I₃) : ℝ :=
      τ * l1NormBlock F + innerBlock Γ₃ (DZ - F) + (μ / 2) * frobNormBlock (DZ - F) ^ 2
    ∀ F : Block3 I₁ I₂ I₃, obj Fstar ≤ obj F

/-- Section III.C Step 3, Eq. (8) (intended): F-subproblem update with corrected threshold condition x < -Delta. -/
def claim_4 : Prop :=
  ∀ (I₁ I₂ I₃ : ℕ), 0 < I₁ → 0 < I₂ → 0 < I₃ →
  ∀ (τ μ w₁ w₂ w₃ : ℝ), 0 < τ → 0 < μ → 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ →
  ∀ (Z : Tensor3 I₁ I₂ I₃) (Γ₃ : Block3 I₁ I₂ I₃),
    let DZ : Block3 I₁ I₂ I₃ := diff3D w₁ w₂ w₃ Z
    let Fstar : Block3 I₁ I₂ I₃ :=
      applyBlock3 (softThreshIntended (τ / μ)) (DZ + (1 / μ) • Γ₃)
    let obj (F : Block3 I₁ I₂ I₃) : ℝ :=
      τ * l1NormBlock F + innerBlock Γ₃ (DZ - F) + (μ / 2) * frobNormBlock (DZ - F) ^ 2
    ∀ F : Block3 I₁ I₂ I₃, obj Fstar ≤ obj F

/-- Section III.C Step 4: Completing-the-square equivalence for the S-subproblem. -/
def claim_5 : Prop :=
  ∀ (I₁ I₂ I₃ : ℕ) (lam μ : ℝ), 0 < μ →
  ∀ (Y X N Γ₁ S : Tensor3 I₁ I₂ I₃),
    let obj1 (T : Tensor3 I₁ I₂ I₃) : ℝ :=
      lam * l1Norm3 T + inner3 Γ₁ (Y - X - T - N) + (μ / 2) * frobNorm3 (Y - X - T - N) ^ 2
    let obj2 (T : Tensor3 I₁ I₂ I₃) : ℝ :=
      lam * l1Norm3 T + (μ / 2) * frobNorm3 (T - (Y - X - N + (1 / μ) • Γ₁)) ^ 2
    ((∀ T : Tensor3 I₁ I₂ I₃, obj1 S ≤ obj1 T) ↔
     (∀ T : Tensor3 I₁ I₂ I₃, obj2 S ≤ obj2 T))

/-- Section III.C Step 5: Completing-the-square equivalence and unique closed-form minimizer for the N-subproblem. -/
def claim_6 : Prop :=
  ∀ (I₁ I₂ I₃ : ℕ) (β μ : ℝ), 0 ≤ β → 0 < μ →
  ∀ (Y X S Γ₁ N : Tensor3 I₁ I₂ I₃),
    let obj1 (W : Tensor3 I₁ I₂ I₃) : ℝ :=
      β * frobNorm3 W ^ 2 + inner3 Γ₁ (Y - X - S - W) + (μ / 2) * frobNorm3 (Y - X - S - W) ^ 2
    let Nstar : Tensor3 I₁ I₂ I₃ :=
      (1 / (μ + 2 * β)) • (μ • (Y - X - S) + Γ₁)
    let obj2 (W : Tensor3 I₁ I₂ I₃) : ℝ :=
      (β + μ / 2) * frobNorm3 (W - Nstar) ^ 2
    ((∀ W : Tensor3 I₁ I₂ I₃, obj1 N ≤ obj1 W) ↔
     (∀ W : Tensor3 I₁ I₂ I₃, obj2 N ≤ obj2 W)) ∧
    ((∀ W : Tensor3 I₁ I₂ I₃, obj1 N ≤ obj1 W) ↔ N = Nstar)

/-- Section III.D: Equivalence of the approximate-model X-subproblem to the Tucker approximation problem. -/
def claim_7 : Prop :=
  ∀ (I₁ I₂ I₃ r₁ r₂ r₃ : ℕ), r₁ ≤ I₁ → r₂ ≤ I₂ → r₃ ≤ I₃ →
  ∀ (μ : ℝ), 0 < μ →
  ∀ (Y S Z Γ₁ Γ₂ : Tensor3 I₁ I₂ I₃)
    (C : Tensor3 r₁ r₂ r₃)
    (U₁ : Matrix (Fin I₁) (Fin r₁) ℝ)
    (U₂ : Matrix (Fin I₂) (Fin r₂) ℝ)
    (U₃ : Matrix (Fin I₃) (Fin r₃) ℝ),
    U₁.transpose * U₁ = 1 → U₂.transpose * U₂ = 1 → U₃.transpose * U₃ = 1 →
    let obj1 (X : Tensor3 I₁ I₂ I₃) : ℝ :=
      inner3 Γ₁ (Y - X - S) + inner3 Γ₂ (X - Z) +
      (μ / 2) * (frobNorm3 (Y - X - S) ^ 2 + frobNorm3 (X - Z) ^ 2)
    let M : Tensor3 I₁ I₂ I₃ :=
      fun i j k => (1 / 2 : ℝ) * (Y i j k - S i j k + Z i j k + (Γ₁ i j k - Γ₂ i j k) / μ)
    let obj2 (X : Tensor3 I₁ I₂ I₃) : ℝ :=
      μ * frobNorm3 (X - M) ^ 2
    ((∀ (C' : Tensor3 r₁ r₂ r₃)
        (U₁' : Matrix (Fin I₁) (Fin r₁) ℝ)
        (U₂' : Matrix (Fin I₂) (Fin r₂) ℝ)
        (U₃' : Matrix (Fin I₃) (Fin r₃) ℝ),
        U₁'.transpose * U₁' = 1 → U₂'.transpose * U₂' = 1 → U₃'.transpose * U₃' = 1 →
        obj1 (tuckerProd C U₁ U₂ U₃) ≤ obj1 (tuckerProd C' U₁' U₂' U₃')) ↔
     (∀ (C' : Tensor3 r₁ r₂ r₃)
        (U₁' : Matrix (Fin I₁) (Fin r₁) ℝ)
        (U₂' : Matrix (Fin I₂) (Fin r₂) ℝ)
        (U₃' : Matrix (Fin I₃) (Fin r₃) ℝ),
        U₁'.transpose * U₁' = 1 → U₂'.transpose * U₂' = 1 → U₃'.transpose * U₃' = 1 →
        obj2 (tuckerProd C U₁ U₂ U₃) ≤ obj2 (tuckerProd C' U₁' U₂' U₃')))

/-- Section III.D, Eq. (16) (as printed): Approximate-model S-subproblem update using the printed soft-thresholding formula. -/
def claim_8 : Prop :=
  ∀ (I₁ I₂ I₃ : ℕ), 0 < I₁ → 0 < I₂ → 0 < I₃ →
  ∀ (lam μ : ℝ), 0 < lam → 0 < μ →
  ∀ (Y X Γ₁ : Tensor3 I₁ I₂ I₃),
    let Sstar : Tensor3 I₁ I₂ I₃ :=
      applyTensor3 (softThreshPrinted (lam / μ)) (Y - X + (1 / μ) • Γ₁)
    let obj (S : Tensor3 I₁ I₂ I₃) : ℝ :=
      lam * l1Norm3 S + inner3 Γ₁ (Y - X - S) + (μ / 2) * frobNorm3 (Y - X - S) ^ 2
    ∀ S : Tensor3 I₁ I₂ I₃, obj Sstar ≤ obj S

/-- Section III.D, Eq. (16) (intended): Approximate-model S-subproblem update with corrected threshold condition x < -Delta. -/
def claim_9 : Prop :=
  ∀ (I₁ I₂ I₃ : ℕ), 0 < I₁ → 0 < I₂ → 0 < I₃ →
  ∀ (lam μ : ℝ), 0 < lam → 0 < μ →
  ∀ (Y X Γ₁ : Tensor3 I₁ I₂ I₃),
    let Sstar : Tensor3 I₁ I₂ I₃ :=
      applyTensor3 (softThreshIntended (lam / μ)) (Y - X + (1 / μ) • Γ₁)
    let obj (S : Tensor3 I₁ I₂ I₃) : ℝ :=
      lam * l1Norm3 S + inner3 Γ₁ (Y - X - S) + (μ / 2) * frobNorm3 (Y - X - S) ^ 2
    ∀ S : Tensor3 I₁ I₂ I₃, obj Sstar ≤ obj S

private theorem inner3_self_nonneg {I₁ I₂ I₃ : ℕ} (X : Tensor3 I₁ I₂ I₃) :
    0 ≤ inner3 X X := by
  unfold inner3
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => mul_self_nonneg (X i j k)

private theorem frobNorm3_sq {I₁ I₂ I₃ : ℕ} (X : Tensor3 I₁ I₂ I₃) :
    frobNorm3 X ^ 2 = inner3 X X :=
  Real.sq_sqrt (inner3_self_nonneg X)

private theorem innerBlock_self_nonneg {I₁ I₂ I₃ : ℕ} (F : Block3 I₁ I₂ I₃) :
    0 ≤ innerBlock F F := by
  unfold innerBlock
  exact Finset.sum_nonneg fun d _ => inner3_self_nonneg (F d)

private theorem frobNormBlock_sq {I₁ I₂ I₃ : ℕ} (F : Block3 I₁ I₂ I₃) :
    frobNormBlock F ^ 2 = innerBlock F F :=
  Real.sq_sqrt (innerBlock_self_nonneg F)

private theorem inner3_self_eq_zero {I₁ I₂ I₃ : ℕ} (X : Tensor3 I₁ I₂ I₃)
    (h : inner3 X X = 0) : X = 0 := by
  funext i j k
  unfold inner3 at h
  have h1 : ∀ a ∈ (Finset.univ : Finset (Fin I₁)),
      ∑ b : Fin I₂, ∑ c : Fin I₃, X a b c * X a b c = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => mul_self_nonneg (X a b c)).mp h
  have h2 : ∀ b ∈ (Finset.univ : Finset (Fin I₂)),
      ∑ c : Fin I₃, X i b c * X i b c = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      Finset.sum_nonneg fun c _ => mul_self_nonneg (X i b c)).mp (h1 i (Finset.mem_univ i))
  have h3 : ∀ c ∈ (Finset.univ : Finset (Fin I₃)),
      X i j c * X i j c = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_self_nonneg (X i j c)).mp
      (h2 j (Finset.mem_univ j))
  exact mul_self_eq_zero.mp (h3 k (Finset.mem_univ k))

private theorem x_subproblem_diff {I₁ I₂ I₃ : ℕ} (μ : ℝ) (hμ : 0 < μ)
    (A Z Γ₁ Γ₂ X₁ X₂ : Tensor3 I₁ I₂ I₃) :
    let obj1 (X : Tensor3 I₁ I₂ I₃) : ℝ :=
      inner3 Γ₁ (A - X) + inner3 Γ₂ (X - Z) +
      (μ / 2) * (frobNorm3 (A - X) ^ 2 + frobNorm3 (X - Z) ^ 2)
    let M : Tensor3 I₁ I₂ I₃ :=
      fun i j k => (1 / 2 : ℝ) * (A i j k + Z i j k + (Γ₁ i j k - Γ₂ i j k) / μ)
    let obj2 (X : Tensor3 I₁ I₂ I₃) : ℝ :=
      μ * frobNorm3 (X - M) ^ 2
    obj1 X₁ - obj1 X₂ = obj2 X₁ - obj2 X₂ := by
  dsimp only
  rw [frobNorm3_sq, frobNorm3_sq, frobNorm3_sq, frobNorm3_sq, frobNorm3_sq, frobNorm3_sq]
  unfold inner3
  have hμne : μ ≠ 0 := ne_of_gt hμ
  simp only [Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  field_simp [hμne]
  ring

theorem prove_claim_1 : claim_1 := by
  intro I₁ I₂ I₃ r₁ r₂ r₃ _ _ _ μ hμ Y S N Z Γ₁ Γ₂ C U₁ U₂ U₃ _ _ _
  dsimp only
  have hrel : ∀ X₁ X₂ : Tensor3 I₁ I₂ I₃,
      (inner3 Γ₁ (Y - X₁ - S - N) + inner3 Γ₂ (X₁ - Z) +
        (μ / 2) * (frobNorm3 (Y - X₁ - S - N) ^ 2 + frobNorm3 (X₁ - Z) ^ 2) ≤
       inner3 Γ₁ (Y - X₂ - S - N) + inner3 Γ₂ (X₂ - Z) +
        (μ / 2) * (frobNorm3 (Y - X₂ - S - N) ^ 2 + frobNorm3 (X₂ - Z) ^ 2)) ↔
      (μ * frobNorm3 (X₁ - fun i j k =>
          (1 / 2 : ℝ) * (Y i j k - S i j k - N i j k + Z i j k + (Γ₁ i j k - Γ₂ i j k) / μ)) ^ 2 ≤
       μ * frobNorm3 (X₂ - fun i j k =>
          (1 / 2 : ℝ) * (Y i j k - S i j k - N i j k + Z i j k + (Γ₁ i j k - Γ₂ i j k) / μ)) ^ 2) := by
    intro X₁ X₂
    have hA : ∀ X : Tensor3 I₁ I₂ I₃, Y - X - S - N = (Y - S - N) - X := by
      intro X; funext i j k; simp only [Pi.sub_apply]; ring
    rw [hA X₁, hA X₂]
    have hdiff := x_subproblem_diff μ hμ (Y - S - N) Z Γ₁ Γ₂ X₁ X₂
    dsimp only at hdiff
    have hM : (fun i j k => (1 / 2 : ℝ) * ((Y - S - N) i j k + Z i j k + (Γ₁ i j k - Γ₂ i j k) / μ)) =
        (fun i j k => (1 / 2 : ℝ) * (Y i j k - S i j k - N i j k + Z i j k + (Γ₁ i j k - Γ₂ i j k) / μ)) := by
      funext i j k; simp only [Pi.sub_apply]
    rw [hM] at hdiff
    constructor <;> intro h <;> linarith
  constructor <;> intro h C' U₁' U₂' U₃' h1 h2 h3
  · exact (hrel _ _).mp (h C' U₁' U₂' U₃' h1 h2 h3)
  · exact (hrel _ _).mpr (h C' U₁' U₂' U₃' h1 h2 h3)

private theorem z_quad_expand {I₁ I₂ I₃ : ℕ} (μ : ℝ)
    (Dw : Tensor3 I₁ I₂ I₃ →ₗ[ℝ] Block3 I₁ I₂ I₃)
    (DwAdj : Block3 I₁ I₂ I₃ →ₗ[ℝ] Tensor3 I₁ I₂ I₃)
    (hadj : ∀ U V, innerBlock (Dw U) V = inner3 U (DwAdj V))
    (X Γ₂ Z H : Tensor3 I₁ I₂ I₃) (F Γ₃ : Block3 I₁ I₂ I₃) :
    let obj (W : Tensor3 I₁ I₂ I₃) : ℝ :=
      inner3 Γ₂ (X - W) + innerBlock Γ₃ (Dw W - F) +
      (μ / 2) * (frobNorm3 (X - W) ^ 2 + frobNormBlock (Dw W - F) ^ 2)
    let R : Tensor3 I₁ I₂ I₃ :=
      μ • Z + μ • DwAdj (Dw Z) - (μ • X + μ • DwAdj F + Γ₂ - DwAdj Γ₃)
    obj (Z + H) - obj Z =
      inner3 H R + (μ / 2) * (inner3 H H + innerBlock (Dw H) (Dw H)) := by
  dsimp only
  rw [frobNorm3_sq, frobNorm3_sq, frobNormBlock_sq, frobNormBlock_sq]
  have hadd : Dw (Z + H) = Dw Z + Dw H := map_add Dw Z H
  rw [hadd]
  have h1 : innerBlock Γ₃ (Dw H) = inner3 H (DwAdj Γ₃) := by
    have := hadj H Γ₃
    rw [← this]
    unfold innerBlock inner3
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h2 : innerBlock (Dw Z) (Dw H) = inner3 H (DwAdj (Dw Z)) := by
    have := hadj H (Dw Z)
    rw [← this]
    unfold innerBlock inner3
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h3 : innerBlock F (Dw H) = inner3 H (DwAdj F) := by
    have := hadj H F
    rw [← this]
    unfold innerBlock inner3
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hsplit3 : inner3 H (μ • Z + μ • DwAdj (Dw Z) - (μ • X + μ • DwAdj F + Γ₂ - DwAdj Γ₃)) =
      μ * inner3 H Z + μ * inner3 H (DwAdj (Dw Z)) -
      μ * inner3 H X - μ * inner3 H (DwAdj F) - inner3 H Γ₂ + inner3 H (DwAdj Γ₃) := by
    unfold inner3
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit3, ← h1, ← h2, ← h3]
  have hpart1 :
      (inner3 Γ₂ (X - (Z + H)) + (μ / 2) * inner3 (X - (Z + H)) (X - (Z + H))) -
      (inner3 Γ₂ (X - Z) + (μ / 2) * inner3 (X - Z) (X - Z)) =
      μ * inner3 H Z - μ * inner3 H X - inner3 H Γ₂ + (μ / 2) * inner3 H H := by
    unfold inner3
    simp only [Pi.add_apply, Pi.sub_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have hpart2 :
      (innerBlock Γ₃ (Dw Z + Dw H - F) + (μ / 2) * innerBlock (Dw Z + Dw H - F) (Dw Z + Dw H - F)) -
      (innerBlock Γ₃ (Dw Z - F) + (μ / 2) * innerBlock (Dw Z - F) (Dw Z - F)) =
      innerBlock Γ₃ (Dw H) + μ * innerBlock (Dw Z) (Dw H) - μ * innerBlock F (Dw H) +
      (μ / 2) * innerBlock (Dw H) (Dw H) := by
    unfold innerBlock inner3
    simp only [Pi.add_apply, Pi.sub_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  linarith

theorem prove_claim_2 : claim_2 := by
  intro I₁ I₂ I₃ μ hμ Dw DwAdj hadj X Γ₂ F Γ₃ Z
  dsimp only
  constructor
  · intro hmin
    set R : Tensor3 I₁ I₂ I₃ :=
      μ • Z + μ • DwAdj (Dw Z) - (μ • X + μ • DwAdj F + Γ₂ - DwAdj Γ₃) with hRdef
    have hR0 : inner3 R R = 0 := by
      by_contra hne
      have hpos : 0 < inner3 R R := lt_of_le_of_ne (inner3_self_nonneg R) (Ne.symm hne)
      set Q : ℝ := (μ / 2) * (inner3 R R + innerBlock (Dw R) (Dw R)) with hQdef
      have hQpos : 0 < Q := by
        have hbn := innerBlock_self_nonneg (Dw R)
        nlinarith
      set t : ℝ := inner3 R R / (2 * Q) with htdef
      have htpos : 0 < t := div_pos hpos (by linarith)
      have hexp := z_quad_expand μ Dw DwAdj hadj X Γ₂ Z ((-t) • R) F Γ₃
      dsimp only at hexp
      have hge : 0 ≤ (inner3 Γ₂ (X - (Z + (-t) • R)) + innerBlock Γ₃ (Dw (Z + (-t) • R) - F) +
          (μ / 2) * (frobNorm3 (X - (Z + (-t) • R)) ^ 2 + frobNormBlock (Dw (Z + (-t) • R) - F) ^ 2)) -
        (inner3 Γ₂ (X - Z) + innerBlock Γ₃ (Dw Z - F) +
          (μ / 2) * (frobNorm3 (X - Z) ^ 2 + frobNormBlock (Dw Z - F) ^ 2)) :=
        sub_nonneg.mpr (hmin (Z + (-t) • R))
      rw [hexp] at hge
      have hlin : inner3 ((-t) • R) R = -t * inner3 R R := by
        unfold inner3
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
      have hquad1 : inner3 ((-t) • R) ((-t) • R) = t ^ 2 * inner3 R R := by
        unfold inner3
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
      have hquad2 : innerBlock (Dw ((-t) • R)) (Dw ((-t) • R)) = t ^ 2 * innerBlock (Dw R) (Dw R) := by
        rw [map_smul]
        unfold innerBlock inner3
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [← hRdef, hlin, hquad1, hquad2] at hge
      have hval : -t * inner3 R R + (μ / 2) * (t ^ 2 * inner3 R R + t ^ 2 * innerBlock (Dw R) (Dw R)) =
          -(inner3 R R) ^ 2 / (4 * Q) := by
        have hQne : Q ≠ 0 := ne_of_gt hQpos
        rw [htdef]
        have : (μ / 2) * ((inner3 R R / (2 * Q)) ^ 2 * inner3 R R +
            (inner3 R R / (2 * Q)) ^ 2 * innerBlock (Dw R) (Dw R)) =
            (inner3 R R / (2 * Q)) ^ 2 * Q := by
          rw [hQdef]; ring
        rw [this]
        field_simp [hQne]
        ring
      rw [hval] at hge
      have hneg : -(inner3 R R) ^ 2 / (4 * Q) < 0 := by
        apply div_neg_of_neg_of_pos
        · nlinarith
        · linarith
      linarith
    exact sub_eq_zero.mp (inner3_self_eq_zero R hR0)
  · intro heq W
    have hexp := z_quad_expand μ Dw DwAdj hadj X Γ₂ Z (W - Z) F Γ₃
    dsimp only at hexp
    have hZW : Z + (W - Z) = W := by funext i j k; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [hZW, heq, sub_self] at hexp
    have hzero : inner3 (W - Z) 0 = 0 := by
      unfold inner3
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [hzero] at hexp
    have h1 := inner3_self_nonneg (W - Z)
    have h2 := innerBlock_self_nonneg (Dw (W - Z))
    nlinarith

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have hinst := h 1 1 1 Nat.one_pos Nat.one_pos Nat.one_pos 1 1 1 1 1
    zero_lt_one zero_lt_one zero_le_one zero_le_one zero_le_one 0 0 0
  dsimp only at hinst
  have hDZ : diff3D (I₁ := 1) (I₂ := 1) (I₃ := 1) 1 1 1 0 = 0 := by
    funext d i j k
    fin_cases d <;> simp [diff3D]
  rw [hDZ] at hinst
  have hFstar : applyBlock3 (softThreshPrinted (1 / 1))
      ((0 : Block3 1 1 1) + (1 / 1 : ℝ) • (0 : Block3 1 1 1)) =
      fun _ _ _ _ => (1 : ℝ) := by
    funext d i j k
    simp [applyBlock3, softThreshPrinted]
  rw [hFstar] at hinst
  rw [frobNormBlock_sq, frobNormBlock_sq] at hinst
  unfold l1NormBlock l1Norm3 innerBlock inner3 at hinst
  simp [Fin.sum_univ_three, Fin.sum_univ_one] at hinst
  norm_num at hinst

private theorem softThreshIntended_1d (τ μ a g f : ℝ) (hτ : 0 < τ) (hμ : 0 < μ) :
    let y : ℝ := a + g / μ
    let fs : ℝ := softThreshIntended (τ / μ) y
    τ * |fs| + g * (a - fs) + (μ / 2) * (a - fs) ^ 2 ≤
    τ * |f| + g * (a - f) + (μ / 2) * (a - f) ^ 2 := by
  dsimp only
  set Δ : ℝ := τ / μ with hΔdef
  have hΔ : 0 < Δ := div_pos hτ hμ
  have hμne : μ ≠ 0 := ne_of_gt hμ
  have hτeq : τ = μ * Δ := by rw [hΔdef]; field_simp [hμne]
  suffices h1d :
      Δ * |softThreshIntended Δ (a + g / μ)| + (1 / 2 : ℝ) * (softThreshIntended Δ (a + g / μ) - (a + g / μ)) ^ 2 ≤
      Δ * |f| + (1 / 2 : ℝ) * (f - (a + g / μ)) ^ 2 by
    have hmul : μ * (Δ * |softThreshIntended Δ (a + g / μ)| +
        (1 / 2 : ℝ) * (softThreshIntended Δ (a + g / μ) - (a + g / μ)) ^ 2) ≤
      μ * (Δ * |f| + (1 / 2 : ℝ) * (f - (a + g / μ)) ^ 2) :=
      mul_le_mul_of_nonneg_left h1d (le_of_lt hμ)
    have hid : ∀ x : ℝ,
        τ * |x| + g * (a - x) + (μ / 2) * (a - x) ^ 2 -
        μ * (Δ * |x| + (1 / 2 : ℝ) * (x - (a + g / μ)) ^ 2) =
        g * a + (μ / 2) * a ^ 2 - (μ / 2) * (a + g / μ) ^ 2 := by
      intro x
      rw [hτeq]
      field_simp [hμne]
      ring
    linarith [hid (softThreshIntended Δ (a + g / μ)), hid f]
  set y : ℝ := a + g / μ
  unfold softThreshIntended
  by_cases h1 : y > Δ
  · rw [if_pos h1]
    have hpos : 0 < y - Δ := sub_pos.mpr h1
    rw [abs_of_pos hpos]
    have habs : f ≤ |f| := le_abs_self f
    nlinarith [sq_nonneg (f - (y - Δ))]
  · rw [if_neg h1]
    by_cases h2 : y < -Δ
    · rw [if_pos h2]
      have hneg : y + Δ < 0 := by linarith
      rw [abs_of_neg hneg]
      have habs : -f ≤ |f| := neg_le_abs f
      nlinarith [sq_nonneg (f - (y + Δ))]
    · rw [if_neg h2, abs_zero]
      have hy1 : y ≤ Δ := le_of_not_gt h1
      have hy2 : -Δ ≤ y := le_of_not_gt h2
      have hfy : f * y ≤ Δ * |f| := by
        calc f * y ≤ |f * y| := le_abs_self _
          _ = |f| * |y| := abs_mul f y
          _ ≤ |f| * Δ := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hy2, hy1⟩) (abs_nonneg f)
          _ = Δ * |f| := mul_comm _ _
      nlinarith [sq_nonneg f]

theorem prove_claim_4 : claim_4 := by
  intro I₁ I₂ I₃ _ _ _ τ μ w₁ w₂ w₃ hτ hμ _ _ _ Z Γ₃
  dsimp only
  intro F
  rw [frobNormBlock_sq, frobNormBlock_sq]
  unfold l1NormBlock l1Norm3 innerBlock inner3 applyBlock3
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  have h1d := softThreshIntended_1d τ μ (diff3D w₁ w₂ w₃ Z d i j k) (Γ₃ d i j k) (F d i j k) hτ hμ
  dsimp only at h1d
  have harg : diff3D w₁ w₂ w₃ Z d i j k + 1 / μ * Γ₃ d i j k =
      diff3D w₁ w₂ w₃ Z d i j k + Γ₃ d i j k / μ := by ring
  rw [harg]
  nlinarith

theorem prove_claim_5 : claim_5 := by
  intro I₁ I₂ I₃ lam μ hμ Y X N Γ₁ S
  dsimp only
  have hrel : ∀ T₁ T₂ : Tensor3 I₁ I₂ I₃,
      (lam * l1Norm3 T₁ + inner3 Γ₁ (Y - X - T₁ - N) + (μ / 2) * frobNorm3 (Y - X - T₁ - N) ^ 2 ≤
       lam * l1Norm3 T₂ + inner3 Γ₁ (Y - X - T₂ - N) + (μ / 2) * frobNorm3 (Y - X - T₂ - N) ^ 2) ↔
      (lam * l1Norm3 T₁ + (μ / 2) * frobNorm3 (T₁ - (Y - X - N + (1 / μ) • Γ₁)) ^ 2 ≤
       lam * l1Norm3 T₂ + (μ / 2) * frobNorm3 (T₂ - (Y - X - N + (1 / μ) • Γ₁)) ^ 2) := by
    intro T₁ T₂
    have hdiff :
        (inner3 Γ₁ (Y - X - T₁ - N) + (μ / 2) * frobNorm3 (Y - X - T₁ - N) ^ 2) -
        (inner3 Γ₁ (Y - X - T₂ - N) + (μ / 2) * frobNorm3 (Y - X - T₂ - N) ^ 2) =
        ((μ / 2) * frobNorm3 (T₁ - (Y - X - N + (1 / μ) • Γ₁)) ^ 2) -
        ((μ / 2) * frobNorm3 (T₂ - (Y - X - N + (1 / μ) • Γ₁)) ^ 2) := by
      rw [frobNorm3_sq, frobNorm3_sq, frobNorm3_sq, frobNorm3_sq]
      unfold inner3
      have hμne : μ ≠ 0 := ne_of_gt hμ
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      field_simp [hμne]
      ring
    constructor <;> intro h <;> linarith
  constructor <;> intro h T
  · exact (hrel S T).mp (h T)
  · exact (hrel S T).mpr (h T)

theorem prove_claim_6 : claim_6 := by
  intro I₁ I₂ I₃ β μ hβ hμ Y X S Γ₁ N
  dsimp only
  set Nstar : Tensor3 I₁ I₂ I₃ := (1 / (μ + 2 * β)) • (μ • (Y - X - S) + Γ₁) with hNdef
  have hden : 0 < μ + 2 * β := by linarith
  have hdenne : μ + 2 * β ≠ 0 := ne_of_gt hden
  have hdiff : ∀ W₁ W₂ : Tensor3 I₁ I₂ I₃,
      (β * frobNorm3 W₁ ^ 2 + inner3 Γ₁ (Y - X - S - W₁) + (μ / 2) * frobNorm3 (Y - X - S - W₁) ^ 2) -
      (β * frobNorm3 W₂ ^ 2 + inner3 Γ₁ (Y - X - S - W₂) + (μ / 2) * frobNorm3 (Y - X - S - W₂) ^ 2) =
      (β + μ / 2) * frobNorm3 (W₁ - Nstar) ^ 2 - (β + μ / 2) * frobNorm3 (W₂ - Nstar) ^ 2 := by
    intro W₁ W₂
    rw [frobNorm3_sq, frobNorm3_sq, frobNorm3_sq, frobNorm3_sq, frobNorm3_sq, frobNorm3_sq]
    unfold inner3
    simp only [hNdef, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    field_simp [hdenne]
    ring
  have hequiv :
      (∀ W : Tensor3 I₁ I₂ I₃,
        β * frobNorm3 N ^ 2 + inner3 Γ₁ (Y - X - S - N) + (μ / 2) * frobNorm3 (Y - X - S - N) ^ 2 ≤
        β * frobNorm3 W ^ 2 + inner3 Γ₁ (Y - X - S - W) + (μ / 2) * frobNorm3 (Y - X - S - W) ^ 2) ↔
      (∀ W : Tensor3 I₁ I₂ I₃,
        (β + μ / 2) * frobNorm3 (N - Nstar) ^ 2 ≤ (β + μ / 2) * frobNorm3 (W - Nstar) ^ 2) := by
    constructor <;> intro h W <;> linarith [h W, hdiff N W]
  refine ⟨hequiv, ?_⟩
  rw [hequiv]
  constructor
  · intro h
    have h0 := h Nstar
    rw [sub_self, frobNorm3_sq, frobNorm3_sq] at h0
    have hz : inner3 (0 : Tensor3 I₁ I₂ I₃) 0 = 0 := by
      unfold inner3
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [hz, mul_zero] at h0
    have hnn := inner3_self_nonneg (N - Nstar)
    have hcoeff : 0 < β + μ / 2 := by linarith
    have heq0 : inner3 (N - Nstar) (N - Nstar) = 0 := by nlinarith
    exact sub_eq_zero.mp (inner3_self_eq_zero (N - Nstar) heq0)
  · intro hEq W
    rw [hEq, sub_self, frobNorm3_sq, frobNorm3_sq]
    have hz : inner3 (0 : Tensor3 I₁ I₂ I₃) 0 = 0 := by
      unfold inner3
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [hz, mul_zero]
    exact mul_nonneg (by linarith) (inner3_self_nonneg (W - Nstar))

theorem prove_claim_7 : claim_7 := by
  intro I₁ I₂ I₃ r₁ r₂ r₃ _ _ _ μ hμ Y S Z Γ₁ Γ₂ C U₁ U₂ U₃ _ _ _
  dsimp only
  have hrel : ∀ X₁ X₂ : Tensor3 I₁ I₂ I₃,
      (inner3 Γ₁ (Y - X₁ - S) + inner3 Γ₂ (X₁ - Z) +
        (μ / 2) * (frobNorm3 (Y - X₁ - S) ^ 2 + frobNorm3 (X₁ - Z) ^ 2) ≤
       inner3 Γ₁ (Y - X₂ - S) + inner3 Γ₂ (X₂ - Z) +
        (μ / 2) * (frobNorm3 (Y - X₂ - S) ^ 2 + frobNorm3 (X₂ - Z) ^ 2)) ↔
      (μ * frobNorm3 (X₁ - fun i j k =>
          (1 / 2 : ℝ) * (Y i j k - S i j k + Z i j k + (Γ₁ i j k - Γ₂ i j k) / μ)) ^ 2 ≤
       μ * frobNorm3 (X₂ - fun i j k =>
          (1 / 2 : ℝ) * (Y i j k - S i j k + Z i j k + (Γ₁ i j k - Γ₂ i j k) / μ)) ^ 2) := by
    intro X₁ X₂
    have hA : ∀ X : Tensor3 I₁ I₂ I₃, Y - X - S = (Y - S) - X := by
      intro X; funext i j k; simp only [Pi.sub_apply]; ring
    rw [hA X₁, hA X₂]
    have hdiff := x_subproblem_diff μ hμ (Y - S) Z Γ₁ Γ₂ X₁ X₂
    dsimp only at hdiff
    have hM : (fun i j k => (1 / 2 : ℝ) * ((Y - S) i j k + Z i j k + (Γ₁ i j k - Γ₂ i j k) / μ)) =
        (fun i j k => (1 / 2 : ℝ) * (Y i j k - S i j k + Z i j k + (Γ₁ i j k - Γ₂ i j k) / μ)) := by
      funext i j k; simp only [Pi.sub_apply]
    rw [hM] at hdiff
    constructor <;> intro h <;> linarith
  constructor <;> intro h C' U₁' U₂' U₃' h1 h2 h3
  · exact (hrel _ _).mp (h C' U₁' U₂' U₃' h1 h2 h3)
  · exact (hrel _ _).mpr (h C' U₁' U₂' U₃' h1 h2 h3)

theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  have hinst := h 1 1 1 Nat.one_pos Nat.one_pos Nat.one_pos 1 1 zero_lt_one zero_lt_one 0 0 0 0
  dsimp only at hinst
  have hSstar : applyTensor3 (softThreshPrinted (1 / 1))
      ((0 : Tensor3 1 1 1) - 0 + (1 / 1 : ℝ) • (0 : Tensor3 1 1 1)) =
      fun _ _ _ => (1 : ℝ) := by
    funext i j k
    simp [applyTensor3, softThreshPrinted]
  rw [hSstar] at hinst
  rw [frobNorm3_sq, frobNorm3_sq] at hinst
  unfold l1Norm3 inner3 at hinst
  simp [Fin.sum_univ_one] at hinst
  norm_num at hinst

theorem prove_claim_9 : claim_9 := by
  intro I₁ I₂ I₃ _ _ _ lam μ hlam hμ Y X Γ₁
  dsimp only
  intro S
  rw [frobNorm3_sq, frobNorm3_sq]
  unfold l1Norm3 inner3 applyTensor3
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  have h1d := softThreshIntended_1d lam μ (Y i j k - X i j k) (Γ₁ i j k) (S i j k) hlam hμ
  dsimp only at h1d
  have harg : Y i j k - X i j k + 1 / μ * Γ₁ i j k = Y i j k - X i j k + Γ₁ i j k / μ := by ring
  rw [harg]
  nlinarith

end Audit.A2670
