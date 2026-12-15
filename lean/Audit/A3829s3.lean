import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s3

noncomputable def diagMat {S A : Type} [DecidableEq S] [DecidableEq A] (dBeta : S -> ℝ) (beta : S -> A -> ℝ) : Matrix (S × A) (S × A) ℝ :=
  Matrix.diagonal fun x => dBeta x.1 * beta x.1 x.2

def featMat {S A : Type} {m : ℕ} (feat : S -> A -> Fin m -> ℝ) : Matrix (S × A) (Fin m) ℝ :=
  fun x j => feat x.1 x.2 j

noncomputable def projMat {S A : Type} {m : ℕ} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] (dBeta : S -> ℝ) (beta : S -> A -> ℝ) (feat : S -> A -> Fin m -> ℝ) : Matrix (S × A) (S × A) ℝ :=
  featMat feat * ((Matrix.transpose (featMat feat) * diagMat dBeta beta * featMat feat)⁻¹ * Matrix.transpose (featMat feat))

noncomputable def numOf {S A : Type} {m : ℕ} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] (dBeta : S -> ℝ) (beta : S -> A -> ℝ) (feat : S -> A -> Fin m -> ℝ) (bell : S -> A -> ℝ) : ℝ :=
  ∑ x, (Matrix.mulVec (Matrix.transpose (diagMat dBeta beta)) (Matrix.mulVec (projMat dBeta beta feat - 1) fun x => bell x.1 x.2)) x

noncomputable def denOf {S A : Type} {m : ℕ} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] (dBeta : S -> ℝ) (beta : S -> A -> ℝ) (piPol : S -> A -> ℝ) (feat : S -> A -> Fin m -> ℝ) : ℝ :=
  ∑ x, (Matrix.mulVec (Matrix.transpose (diagMat dBeta beta)) (Matrix.mulVec (projMat dBeta beta feat) (Matrix.mulVec (diagMat dBeta beta) fun x => (piPol x.1 x.2 - beta x.1 x.2) / beta x.1 x.2))) x

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] (m : ℕ) (gamma : ℝ),
    0 < gamma -> gamma < 1 ->
    ∀ (dBeta : S -> ℝ) (beta piPol : S -> A -> ℝ) (feat : S -> A -> Fin m -> ℝ) (w : Fin m -> ℝ)
      (Qhat Qtab : ℕ -> S -> A -> ℝ) (Vhat Vtab : ℕ -> S -> ℝ) (bell : ℕ -> S -> A -> ℝ) (alpha : ℕ -> ℝ),
      (∀ s a, Qhat 0 s a = ∑ j, w j * feat s a j) ->
      IsUnit (Matrix.transpose (featMat feat) * diagMat dBeta beta * featMat feat).det ->
      (∀ k s, Vhat k s = ∑ a, piPol s a * Qhat k s a) ->
      (∀ k s, Vtab k s = ∑ a, piPol s a * Qtab k s a) ->
      ∀ k, alpha k ≥ max (numOf dBeta beta feat (bell k) / denOf dBeta beta piPol feat) 0 ->
        (∑ s, dBeta s * Vhat (k + 1) s = ∑ s, dBeta s * ∑ a, piPol s a * Qhat (k + 1) s a) ∧
        (∑ s, dBeta s * Vtab (k + 1) s = ∑ s, dBeta s * ∑ a, piPol s a * Qtab (k + 1) s a) ∧
        ∑ s, dBeta s * Vhat (k + 1) s ≤ ∑ s, dBeta s * Vtab (k + 1) s

end Audit.A3829s3
