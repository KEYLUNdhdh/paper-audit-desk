import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s2

def genCode {F : Type*} [Field F] {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range fun i => G i)

def eucLCD {F : Type*} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) : Prop :=
  ∀ c ∈ C, (∀ d ∈ C, ∑ i, c i * d i = 0) → c = 0

def hermLCD {F : Type*} [Field F] {n : ℕ} (σ : F ≃+* F) (C : Submodule F (Fin n → F)) : Prop :=
  ∀ c ∈ C, (∀ d ∈ C, ∑ i, c i * σ (d i) = 0) → c = 0

def claim_1 : Prop :=
  (∀ (p m n k : ℕ), p.Prime → 0 < m →
    ∀ (F : Type*) [Field F] [Fintype F], Fintype.card F = p ^ m →
    ∀ (C : Submodule F (Fin n → F)) (G : Matrix (Fin k) (Fin n) F),
    genCode G = C → Module.finrank F C = k →
    (eucLCD C ↔ (G * G.transpose).det ≠ 0)) ∧
  (∀ (p m n k : ℕ), p.Prime → 0 < m →
    ∀ (F : Type*) [Field F] [Fintype F], Fintype.card F = (p ^ m) ^ 2 →
    ∀ (σ : F ≃+* F) (C : Submodule F (Fin n → F)) (G : Matrix (Fin k) (Fin n) F),
    genCode G = C → Module.finrank F C = k →
    (hermLCD σ C ↔ (G * (G.map σ).transpose).det ≠ 0))

end Audit.A3454s2
