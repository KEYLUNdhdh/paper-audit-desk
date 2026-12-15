import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s6

def Vec : Type := ℕ → ℝ

def extVec {N : ℕ} (v : Fin N → ℝ) : Vec :=
  fun k => if h : k < N then v ⟨k, h⟩ else 0

noncomputable def densPVec (N n : ℕ) (hat col : ℕ → ℝ) (y ty : Vec) : ℝ :=
  (∏ i ∈ Finset.range (N - 1), Real.exp (-(ty (i + 1) / y i))) *
    ∏ j ∈ Finset.range N,
      (Real.Gamma (hat n + col j))⁻¹ * ((y j / ty j) ^ (hat n + col j)) *
        Real.exp (-(y j / ty j)) / ty j

noncomputable def densLVec (N : ℕ) (col : ℕ → ℝ) (y x : Vec) : ℝ :=
  (∏ ℓ ∈ Finset.range (N - 1), (x ℓ / y ℓ) ^ (col (N - 1) - col ℓ)) *
    Real.exp (-(∑ ℓ ∈ Finset.range (N - 1), (x ℓ / y ℓ + y (ℓ + 1) / x ℓ))) *
    ∏ ℓ ∈ Finset.range (N - 1), (x ℓ)⁻¹

noncomputable def densL1 (N n : ℕ) (hat col : ℕ → ℝ) (y tx : Vec) (t1 : ℝ) : ℝ :=
  (Real.Gamma (hat n + col (N - 1)))⁻¹ *
    (((y 0 + tx 0) / t1) ^ (hat n + col (N - 1))) *
    Real.exp (-((y 0 + tx 0) / t1)) / t1

noncomputable def transformVec (N : ℕ) (x y tx : Vec) (t1 : ℝ) : Vec :=
  fun k =>
    if k = 0 then t1
    else if k + 1 = N then
      y (N - 1) * y (N - 2) * tx (N - 2) /
        (x (N - 2) * (y (N - 2) + tx (N - 2)))
    else if k + 1 < N then
      (y (k - 1) * tx (k - 1) / x (k - 1)) *
        ((y k + tx k) / (y (k - 1) + tx (k - 1)))
    else 0

def claim_1 : Prop :=
  ∀ (N n : ℕ) (hat col : ℕ → ℝ),
    1 ≤ n → 2 ≤ N → N ≤ n →
    (∀ m j, 0 < hat m + col j) →
    ∀ y : Vec, (∀ i, i < N → 0 < y i) →
    ∀ f : Vec → Vec → ℝ,
      (∫ a : Fin (N - 1) → ℝ, ∫ b : Fin N → ℝ,
        densPVec N n hat col y (extVec b) *
          densLVec N col (extVec b) (extVec a) *
          f (extVec a) (extVec b)
        ∂MeasureTheory.volume ∂MeasureTheory.volume) =
      ∫ xh : Fin (N - 1) → ℝ,
        densLVec N col y (extVec xh) *
          (∫ a : Fin (N - 1) → ℝ, ∫ t1 : ℝ,
            densPVec (N - 1) n hat col (extVec xh) (extVec a) *
              densL1 N n hat col y (extVec a) t1 *
              f (extVec a) (transformVec N (extVec xh) y (extVec a) t1)
            ∂MeasureTheory.volume ∂MeasureTheory.volume)
        ∂MeasureTheory.volume

end Audit.A3546s6
