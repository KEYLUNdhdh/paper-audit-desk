import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3462s1

noncomputable def RmatEGRL {F : Type} [Field F] (n : ℕ) (α : Fin n → F)
    (M : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 2) (Fin 2) F :=
  (Matrix.of ![![0, -1], ![-1, -∑ i, α i]]).transpose * (M.transpose)⁻¹

noncomputable def HEGRL {F : Type} [Field F] (n k : ℕ) (α v : Fin n → F) (b : F)
    (M : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin (n - k + 3)) (Fin (n + 3)) F :=
  fun r c =>
    if hr : r.val = 0 then
      if hc : c.val < n then 1
      else if hc2 : c.val = n + 2 then -b⁻¹ * ∑ i, v i
      else 0
    else if hc : c.val < n then
      let i : Fin n := ⟨c.val, hc⟩
      ((∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹ / v i) * (α i) ^ (r.val - 1)
    else if hc2 : c.val = n + 2 then 0
    else if hr2 : r.val = n - k + 1 then
      RmatEGRL n α M ⟨0, by omega⟩ ⟨c.val - n, by have hcc := c.isLt; omega⟩
    else if hr3 : r.val = n - k + 2 then
      RmatEGRL n α M ⟨1, by omega⟩ ⟨c.val - n, by have hcc := c.isLt; omega⟩
    else 0

def InEGRL {F : Type} [Field F] (n k : ℕ) (α v : Fin n → F) (b : F)
    (M : Matrix (Fin 2) (Fin 2) F) (c : Fin (n + 3) → F) : Prop :=
  ∃ f : ℕ → F,
    (∀ j, k ≤ j → f j = 0) ∧
    (∀ i : Fin n,
      c ⟨i.val, by have hi := i.isLt; omega⟩ =
        v i * ∑ j ∈ Finset.range k, f j * (α i) ^ j) ∧
    c ⟨n, by omega⟩ = f (k - 2) * M 0 0 + f (k - 1) * M 1 0 ∧
    c ⟨n + 1, by omega⟩ = f (k - 2) * M 0 1 + f (k - 1) * M 1 1 ∧
    c ⟨n + 2, by omega⟩ = b * f 0

def claim_1 : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] (n k : ℕ)
    (α v : Fin n → F) (b : F) (M : Matrix (Fin 2) (Fin 2) F),
    (∃ p s : ℕ, Nat.Prime p ∧ 0 < s ∧ Fintype.card F = p ^ s) →
    Function.Injective α →
    b ≠ 0 →
    (∀ i, v i ≠ 0) →
    IsUnit M →
    4 ≤ k →
    k ≤ n - 1 →
    Matrix.rank (HEGRL n k α v b M) = n - k + 3 ∧
    ∀ c : Fin (n + 3) → F,
      InEGRL n k α v b M c ↔
        Matrix.mulVec (HEGRL n k α v b M) c = 0

end Audit.A3462s1
