import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3137s3

def fullC {𝕜 : Type} [Field 𝕜] {r n : ℕ} (Cp : Matrix (Fin r) (Fin (n - r)) 𝕜) :
    Matrix (Fin r) (Fin n) 𝕜 :=
  fun i j => if h : j.val < r then (if i.val = j.val then 1 else 0)
    else Cp i ⟨j.val - r, by have hj := j.isLt; omega⟩

def fullS {𝕜 : Type} [Field 𝕜] {m r : ℕ} (Sp : Matrix (Fin m) (Fin (r - 1)) 𝕜) :
    Matrix (Fin m) (Fin r) 𝕜 :=
  fun i j => if h : j.val = 0 then (if i.val = 0 then 1 else 0)
    else Sp i ⟨j.val - 1, by have hj := j.isLt; omega⟩

noncomputable def rankWeight {𝕜 E : Type} [Field 𝕜] [Field E] [Algebra 𝕜 E] {n : ℕ}
    (v : Fin n → E) : ℕ :=
  Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range v))

def claim_1 : Prop :=
  ∀ (𝕜 E : Type) [Field 𝕜] [Finite 𝕜] [Field E] [Algebra 𝕜 E],
  ∀ (m n k r : ℕ) (α : E) (H : Matrix (Fin (n - k - 1)) (Fin n) E),
  ∀ (Cc : Submodule E (Fin n → E)) (y ev : Fin n → E),
    LinearIndependent 𝕜 (fun i : Fin m => α ^ i.val) →
    Submodule.span 𝕜 (Set.range (fun i : Fin m => α ^ i.val)) = ⊤ →
    Module.finrank E Cc = k →
    (∀ v : Fin n → E, Matrix.vecMul v H.transpose = 0 ↔
      v ∈ Cc ⊔ Submodule.span E {y}) →
    (∃ c ∈ Cc, y = c + ev) →
    rankWeight (𝕜 := 𝕜) (E := E) ev = r →
    (∀ c ∈ Cc, ∀ e2 : Fin n → E, rankWeight (𝕜 := 𝕜) (E := E) e2 = r →
      y = c + e2 → e2 = ev) →
    {Cp : Matrix (Fin r) (Fin (n - r)) 𝕜 |
      ((fullC Cp).map (algebraMap 𝕜 E) * H.transpose).rank < r} =
    {Cp : Matrix (Fin r) (Fin (n - r)) 𝕜 |
      ∃ Sp : Matrix (Fin m) (Fin (r - 1)) 𝕜,
        Matrix.vecMul
          (Matrix.vecMul
            (Matrix.vecMul (fun i : Fin m => α ^ i.val)
              ((fullS Sp).map (algebraMap 𝕜 E)))
            ((fullC Cp).map (algebraMap 𝕜 E)))
          H.transpose = 0}

end Audit.A3137s3
