import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s16

def hermitianGram {F : Type*} [Field F] (conj : F → F) {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Matrix (Fin k) (Fin k) F :=
  G * (Matrix.map G conj).transpose

def hermitianLCD {F : Type*} [Field F] (conj : F → F) {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Prop :=
  (hermitianGram conj G).det ≠ 0

def blockGenerator {F : Type*} [Field F] {k n : ℕ}
    (hkn : k ≤ n) (P : Matrix (Fin k) (Fin (n - k)) F) (α : F) :
    Matrix (Fin k) (Fin n) F :=
  Matrix.of fun i j =>
    if h : (j : ℕ) < k then
      if (i : ℕ) = (j : ℕ) then 1 else 0
    else
      P i ⟨(j : ℕ) - k, by omega⟩ * α

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] (q : ℕ) (conj : F → F)
    (hconj_ring : ∀ x y : F,
      conj (x + y) = conj x + conj y ∧
      conj (x * y) = conj x * conj y)
    (hconj_id : ∀ x : F, conj (conj x) = x)
    (hconj_one : conj 1 = 1)
    (hcard : Fintype.card F = q * q)
    (hconj_eq : ∀ x : F, conj x = x ^ q)
    (n k d : ℕ)
    (hkn : k ≤ n)
    (P : Matrix (Fin k) (Fin (n - k)) F)
    (hk : k ≤ q - 2),
    ∃ α : F, α ≠ 0 ∧ hermitianLCD conj (blockGenerator hkn P α)

end Audit.A3454s16
