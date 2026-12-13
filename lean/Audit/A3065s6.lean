import Mathlib

set_option autoImplicit false

namespace Audit.A3065s6

def reach {n m : ℕ} (S : Set (Matrix (Fin n) (Fin n) ℂ)) (I : Matrix (Fin n) (Fin m) ℂ) : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ {y | ∃ P ∈ Algebra.adjoin ℂ S, ∃ v : Fin m → ℂ, P.mulVec (I.mulVec v) = y}
def stabN {n r1 r2 r3 : ℕ} (B1 B2 B3 : Matrix (Fin n) (Fin n) ℂ) (I12 : Matrix (Fin n) (Fin r3) ℂ) (I13 : Matrix (Fin n) (Fin r2) ℂ) (I23 : Matrix (Fin n) (Fin r1) ℂ) : Prop := reach {B1, B2, B3} I12 ⊔ reach {B1, B2, B3} I13 ⊔ reach {B1, B2, B3} I23 = ⊤
def d3Fun {n r1 r2 r3 : ℕ} (B1 B2 B3 : Matrix (Fin n) (Fin n) ℂ) (I12 : Matrix (Fin n) (Fin r3) ℂ) (I13 : Matrix (Fin n) (Fin r2) ℂ) (I23 : Matrix (Fin n) (Fin r1) ℂ) (x : (Fin n → ℂ) × (Fin n → ℂ) × (Fin n → ℂ) × (Fin r3 → ℂ) × (Fin r2 → ℂ) × (Fin r1 → ℂ)) : Fin n → ℂ := B1.mulVec x.1 + B2.mulVec x.2.1 + B3.mulVec x.2.2.1 + I12.mulVec x.2.2.2.1 + I13.mulVec x.2.2.2.2.1 + I23.mulVec x.2.2.2.2.2
def claim_1 : Prop := ∀ (n r1 r2 r3 : ℕ) (B1 B2 B3 : Matrix (Fin n) (Fin n) ℂ) (I12 : Matrix (Fin n) (Fin r3) ℂ) (I13 : Matrix (Fin n) (Fin r2) ℂ) (I23 : Matrix (Fin n) (Fin r1) ℂ), stabN B1 B2 B3 I12 I13 I23 → Function.Surjective (d3Fun B1 B2 B3 I12 I13 I23)

end Audit.A3065s6
