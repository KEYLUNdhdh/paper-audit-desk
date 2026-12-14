import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3462s1

def egrlWord (K : Type) [Field K] (n k : ℕ) (α : Fin n → K) (v : Fin n → K) (b : K)
    (M : Matrix (Fin 2) (Fin 2) K) (f : Polynomial K) : Fin (n + 3) → K :=
  fun i =>
    if h : i.val < n then
      v ⟨i.val, h⟩ * Polynomial.eval (α ⟨i.val, h⟩) f
    else if i.val = n then
      f.coeff (k - 2) * M 0 0 + f.coeff (k - 1) * M 1 0
    else if i.val = n + 1 then
      f.coeff (k - 2) * M 0 1 + f.coeff (k - 1) * M 1 1
    else
      b * f.coeff 0

def EGRLCode (K : Type) [Field K] (n k : ℕ) (α : Fin n → K) (v : Fin n → K) (b : K)
    (M : Matrix (Fin 2) (Fin 2) K) : Set (Fin (n + 3) → K) :=
  {c | ∃ f : Polynomial K, f.natDegree < k ∧ c = egrlWord K n k α v b M f}

def uTerm (K : Type) [Field K] (n : ℕ) (α : Fin n → K) (i : Fin n) : K :=
  ∏ j ∈ Finset.univ.filter (fun j => j ≠ i), (α i - α j)⁻¹

noncomputable def sMat (K : Type) [Field K] (n : ℕ) (α : Fin n → K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then 0
    else if i = 1 ∧ j = 1 then -∑ t, α t
    else -1

noncomputable def rMat (K : Type) [Field K] (n : ℕ) (α : Fin n → K)
    (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.transpose (sMat K n α) * (Matrix.transpose M)⁻¹

noncomputable def hEgrl (K : Type) [Field K] (n k : ℕ) (α : Fin n → K) (v : Fin n → K) (b : K)
    (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin (n - k + 3)) (Fin (n + 3)) K :=
  Matrix.of fun r c =>
    if r.val = 0 then
      if c.val < n then
        1
      else if c.val = n + 2 then
        -b⁻¹ * ∑ i, v i
      else
        0
    else if r.val ≤ n - k then
      if h : c.val < n then
        uTerm K n α ⟨c.val, h⟩ / v ⟨c.val, h⟩ * (α ⟨c.val, h⟩) ^ (r.val - 1)
      else
        0
    else if r.val = n - k + 1 then
      if h : c.val < n then
        uTerm K n α ⟨c.val, h⟩ / v ⟨c.val, h⟩ * (α ⟨c.val, h⟩) ^ (n - k)
      else if c.val = n then
        rMat K n α M 0 0
      else if c.val = n + 1 then
        rMat K n α M 0 1
      else
        0
    else
      if h : c.val < n then
        uTerm K n α ⟨c.val, h⟩ / v ⟨c.val, h⟩ * (α ⟨c.val, h⟩) ^ (n - k + 1)
      else if c.val = n then
        rMat K n α M 1 0
      else if c.val = n + 1 then
        rMat K n α M 1 1
      else
        0

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (n k : ℕ) (α : Fin n → K) (v : Fin n → K)
    (b : K) (M : Matrix (Fin 2) (Fin 2) K),
    Function.Injective α →
    b ≠ 0 →
    (∀ i, v i ≠ 0) →
    IsUnit M.det →
    4 ≤ k →
    k ≤ n - 1 →
    (∀ x : Fin (n + 3) → K,
      (Matrix.mulVec (hEgrl K n k α v b M) x = 0 ↔ x ∈ EGRLCode K n k α v b M)) ∧
    ((hEgrl K n k α v b M).rank = n + 3 - k)

end Audit.A3462s1
