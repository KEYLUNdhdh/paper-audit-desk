import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s2

def euclLCD {n : ℕ} {F : Type} [Field F] (C : Submodule F (Fin n → F)) : Prop :=
  ∀ x ∈ C, (∀ y ∈ C, ∑ i, x i * y i = 0) → x = 0
def hermLCD {n : ℕ} {F : Type} [Field F] (tau : F ≃+* F) (C : Submodule F (Fin n → F)) : Prop :=
  ∀ x ∈ C, (∀ y ∈ C, ∑ i, x i * tau (y i) = 0) → x = 0
def generatedBy {n k : ℕ} {F : Type} [Field F] (G : Matrix (Fin k) (Fin n) F) (C : Submodule F (Fin n → F)) : Prop :=
  Submodule.span F (Set.range fun i => fun j => G i j) = C
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] (tau : F ≃+* F), (∀ x : F, tau (tau x) = x) →
  ∀ (n k : ℕ) (G : Matrix (Fin k) (Fin n) F) (C : Submodule F (Fin n → F)),
    generatedBy G C → Module.finrank F ↥C = k →
    (euclLCD C ↔ Matrix.det (G * Matrix.transpose G) ≠ 0) ∧
    (hermLCD tau C ↔ Matrix.det (G * Matrix.transpose (G.map fun x => tau x)) ≠ 0)

end Audit.A3454s2
