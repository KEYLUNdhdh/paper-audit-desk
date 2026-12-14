import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2670s3

def Tensor3 (n m p : Nat) : Type :=
  Fin n → Fin m → Fin p → ℝ

def inner3 {n m p : Nat} (X Y : Tensor3 n m p) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin p, X i j k * Y i j k

def l1Norm3 {n m p : Nat} (X : Tensor3 n m p) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin p, |X i j k|

def squaredFrobenius3 {n m p : Nat} (X : Tensor3 n m p) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin p, (X i j k) ^ 2

def sub3 {n m p : Nat} (X Y : Tensor3 n m p) : Tensor3 n m p :=
  fun i j k => X i j k - Y i j k

def add3 {n m p : Nat} (X Y : Tensor3 n m p) : Tensor3 n m p :=
  fun i j k => X i j k + Y i j k

def scale3 {n m p : Nat} (a : ℝ) (X : Tensor3 n m p) : Tensor3 n m p :=
  fun i j k => a * X i j k

noncomputable def softThreshold3 {n m p : Nat}
    (delta : ℝ) (X : Tensor3 n m p) : Tensor3 n m p :=
  fun i j k =>
    if X i j k > delta then
      X i j k - delta
    else if X i j k < delta then
      X i j k + delta
    else
      0

def isArgMin3 {n m p : Nat}
    (objective : Tensor3 n m p → ℝ) (F : Tensor3 n m p) : Prop :=
  ∀ G : Tensor3 n m p, objective G ≥ objective F

noncomputable def claim_1 : Prop :=
  ∀ (n m p : Nat) (k : Nat) (tau mu : ℝ)
    (ZNext GammaPrev : Tensor3 n m p)
    (Dw : Tensor3 n m p → Tensor3 n m p),
    tau > 0 → mu > 0 →
    ∃ FNext : Tensor3 n m p,
      isArgMin3
        (fun F =>
          tau * l1Norm3 F +
            inner3 GammaPrev (sub3 (Dw ZNext) F) +
            (mu / 2) * squaredFrobenius3 (sub3 (Dw ZNext) F))
        FNext ∧
      FNext =
        softThreshold3 (tau / mu)
          (add3 (Dw ZNext) (scale3 (1 / mu) GammaPrev))

end Audit.A2670s3
