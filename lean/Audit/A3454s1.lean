import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s1

def wt {F : Type} [Field F] [DecidableEq F] {n : ℕ} (v : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

def hasParams {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (k d : ℕ) : Prop :=
  Module.finrank F C = k ∧
  (∀ v ∈ C, v ≠ 0 → d ≤ wt v) ∧
  (k = 0 ∨ ∃ v ∈ C, v ≠ 0 ∧ wt v = d)

def isMDS {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (k : ℕ) : Prop :=
  ∀ v ∈ C, v ≠ 0 → n + 1 ≤ wt v + k

def euclidOrth {F : Type} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (b : Fin n → F) : Prop :=
  ∀ c ∈ C, ∑ i, b i * c i = 0

def hermOrth {F : Type} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (τ : F → F) (b : Fin n → F) : Prop :=
  ∀ c ∈ C, ∑ i, b i * τ (c i) = 0

def isGen {F : Type} [Field F] {n k : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (C : Submodule F (Fin n → F)) : Prop :=
  ∀ v, v ∈ C ↔ ∃ x : Fin k → F, v = (fun j => ∑ i, x i * G i j)

def claim_1 : Prop :=
  ∀ (p q m n k d : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F],
    p.Prime → 0 < m → q = p ^ m → Fintype.card F = q →
    ∀ (C : Submodule F (Fin n → F)) (τ : F → F),
      (∀ x, τ x = x ^ q) → hasParams C k d →
      (isMDS C k ↔
        (∀ b, euclidOrth C b → b ≠ 0 → n + 1 ≤ wt b + (n - k))) ∧
      (isMDS C k ↔
        (∀ b, hermOrth C τ b → b ≠ 0 → n + 1 ≤ wt b + (n - k))) ∧
      (isMDS C k ↔
        ∀ (G : Matrix (Fin k) (Fin n) F), isGen G C →
          ∀ s : Finset (Fin n), s.card = k →
            LinearIndependent F (fun (j : s) i => G i j.val))

end Audit.A3454s1
