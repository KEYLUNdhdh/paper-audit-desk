import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3908s11

noncomputable def Bmat (N p k : ℕ) : Matrix (Fin (N * p + 1)) (Fin (N * p + 1)) ℝ :=
  Matrix.of fun i j =>
    if (i.val + 1 = (k - 1) * p + 1 ∨ i.val + 1 = k * p + 1) ∧ i = j then 1
    else if (k - 1) * p + 1 < i.val + 1 ∧ i.val + 1 < k * p + 1 ∧ i = j then 2
    else if (j.val + 1 = (i.val + 1) + 1 ∨ (i.val + 1) = (j.val + 1) + 1) ∧ (k - 1) * p + 1 ≤ i.val + 1 ∧ i.val + 1 ≤ k * p + 1 ∧ (k - 1) * p + 1 ≤ j.val + 1 ∧ j.val + 1 ≤ k * p + 1 then -1
    else 0

noncomputable def Emat (N p a b : ℕ) : Matrix (Fin (N * p + 1)) (Fin (N * p + 1)) ℝ :=
  Matrix.of fun i j => if i.val + 1 = a ∧ j.val + 1 = b then 1 else 0

noncomputable def Akfun (N p k : ℕ) : Matrix (Fin (N * p + 1)) (Fin (N * p + 1)) ℝ :=
  if k = 1 then Bmat N p 1 + Emat N p 1 1
  else if k = N then Bmat N p k + Emat N p (N * p + 1) (N * p + 1)
  else Bmat N p k

noncomputable def Amat (N p : ℕ) : Matrix (Fin (N * p + 1)) (Fin (N * p + 1)) ℝ :=
  Matrix.of fun i j =>
    if i = j then 2
    else if j.val + 1 = (i.val + 1) + 1 ∨ (i.val + 1) = (j.val + 1) + 1 then -1
    else 0

noncomputable def bvec (N p : ℕ) : Fin (N * p + 1) → ℝ :=
  fun i => if i.val = 0 then 1 else 0

noncomputable def bkfun (N p k : ℕ) : Fin (N * p + 1) → ℝ :=
  if k = 1 then bvec N p else fun _ => 0

noncomputable def tildew (N p : ℕ) : Fin (N * p + 1) → ℝ :=
  fun i => if i.val < p + 1 then 1 else 0

noncomputable def wstarfun (N p : ℕ) : Fin (N * p + 1) → ℝ :=
  fun i => 1 - ((i.val + 1 : ℕ) : ℝ) / ((N * p + 2 : ℕ) : ℝ)

noncomputable def Fglobal (N p : ℕ) (μ : ℝ) (w : Fin (N * p + 1) → ℝ) : ℝ :=
  (1 / (2 * (N : ℝ))) * ((∑ i, w i * Matrix.mulVec (Amat N p) w i) - 2 * (∑ i, bvec N p i * w i)) + (μ / 2) * ‖w‖ ^ 2

def claim_1 : Prop :=
  ∀ (N p : ℕ) (μ : ℝ), 1 < p → 1 < N → 0 < μ →
    ((∀ k : ℕ, 1 ≤ k → k ≤ N → (Akfun N p k).PosSemidef ∧ ∀ x : Fin (N * p + 1) → ℝ, ‖Matrix.mulVec (Akfun N p k) x‖ ≤ 4 * ‖x‖) ∧
    ((∀ k : ℕ, 2 ≤ k → k ≤ N - 1 → (Akfun N p k).rank = p) ∧ (Akfun N p 1).rank = p + 1 ∧ (Akfun N p N).rank = p + 1) ∧
    ((∀ k : ℕ, 1 ≤ k → k ≤ N → ∃ Xk : Matrix (Fin (Akfun N p k).rank) (Fin (N * p + 1)) ℝ, Akfun N p k = Matrix.transpose Xk * Xk ∧ ∀ (row : Fin (Akfun N p k).rank) (col : Fin (N * p + 1)), ¬ ((k - 1) * p + 1 ≤ col.val + 1 ∧ col.val + 1 ≤ k * p + 1) → Xk row col = 0) ∧
    Amat N p = ∑ k ∈ Finset.Icc 1 N, Akfun N p k ∧
    ∃ X : Matrix (Fin (N * p + 2)) (Fin (N * p + 1)) ℝ, Amat N p = Matrix.transpose X * X) ∧
    ((wstarfun N p = Matrix.mulVec (Amat N p)⁻¹ (bvec N p)) ∧
    (∀ i : Fin (N * p + 1), wstarfun N p i = 1 - ((i.val + 1 : ℕ) : ℝ) / ((N * p + 2 : ℕ) : ℝ)) ∧
    (∀ w : Fin (N * p + 1) → ℝ, Fglobal N p μ (wstarfun N p) ≤ Fglobal N p μ w) ∧
    (∀ X1 : Matrix (Fin (Akfun N p 1).rank) (Fin (N * p + 1)) ℝ, Akfun N p 1 = Matrix.transpose X1 * X1 → Matrix.mulVec (Akfun N p 1) (tildew N p) = Matrix.mulVec (Matrix.transpose X1 * X1) (tildew N p) ∧ Matrix.mulVec (Akfun N p 1) (tildew N p) = bkfun N p 1)))

end Audit.A3908s11
