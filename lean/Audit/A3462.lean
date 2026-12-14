import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3462

noncomputable def uu (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (α : Fin n → F) (i : Fin n) : F :=
  ∏ j : Fin n, if j = i then 1 else (α i - α j)⁻¹

noncomputable def genMat (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n k : ℕ) (α : Fin n → F) (v : Fin n → F) (b : F)
    (M : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin k) (Fin (n + 3)) F :=
  fun i j =>
    if hj : j.val < n then
      v ⟨j.val, hj⟩ * (α ⟨j.val, hj⟩) ^ i.val
    else if j.val = n then
      if i.val = k - 2 then M 0 0 else if i.val = k - 1 then M 1 0 else 0
    else if j.val = n + 1 then
      if i.val = k - 2 then M 0 1 else if i.val = k - 1 then M 1 1 else 0
    else
      if i.val = 0 then b else 0

noncomputable def parMat (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n k : ℕ) (α : Fin n → F) (v : Fin n → F) (b : F)
    (M : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin (n - k + 3)) (Fin (n + 3)) F :=
  fun i j =>
    if hi : i.val = 0 then
      if hj : j.val < n then 1
      else if j.val = n + 2 then -(b⁻¹ * (∑ s : Fin n, v s)) else 0
    else
      let S : F := ∑ s : Fin n, α s
      let A : Matrix (Fin 2) (Fin 2) F := fun a c =>
        if a = 0 ∧ c = 0 then 0 else if a = 0 ∧ c = 1 then -1
        else if a = 1 ∧ c = 0 then -1 else -S
      let R : Matrix (Fin 2) (Fin 2) F := A * (M.transpose)⁻¹
      let pw : ℕ := i.val - 1
      if hj : j.val < n then
        (uu F n α ⟨j.val, hj⟩ / v ⟨j.val, hj⟩) * (α ⟨j.val, hj⟩) ^ pw
      else if j.val = n then
        if pw = n - k then R 0 0 else if pw = n - k + 1 then R 1 0 else 0
      else if j.val = n + 1 then
        if pw = n - k then R 0 1 else if pw = n - k + 1 then R 1 1 else 0
      else 0

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  ∀ (n k : ℕ) (hk4 : 4 ≤ k) (hkn : k ≤ n - 1),
  ∀ (α : Fin n → F) (ha : Function.Injective α),
  ∀ (v : Fin n → F) (hv : ∀ i, v i ≠ 0),
  ∀ (b : F) (hb : b ≠ 0),
  ∀ (M : Matrix (Fin 2) (Fin 2) F) (hM : M.det ≠ 0),
  (genMat F n k α v b M) * (parMat F n k α v b M).transpose = 0 ∧
  (parMat F n k α v b M).rank = n + 3 - k

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  letI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hz := h (ZMod 7) 5 4 (by norm_num) (by norm_num)
      ![(1 : ZMod 7), 2, 3, 4, 5] (by decide)
      ![(1 : ZMod 7), 1, 1, 1, 1] (by intro i; fin_cases i <;> norm_num)
      (1 : ZMod 7) (by norm_num)
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) (by simp)
  have he := congrArg (fun A => A 1 0) hz.1
  norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Fin.prod_univ_succ, genMat, parMat, uu] at he
  exact (by decide : (15 : ZMod 7) ≠ 0) he

end Audit.A3462
