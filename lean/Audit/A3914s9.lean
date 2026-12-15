import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s9

def PaperCharacter {G : Type} [AddCommGroup G] (χ : G → ℂ) : Prop :=
  χ 0 = 1 ∧ (∀ x y : G, χ (x + y) = χ x * χ y) ∧ ∀ x : G, χ x ≠ 0
def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], (∀ g : G, g + g = 0) →
    Nat.card {χ : G → ℂ // PaperCharacter χ} = Nat.card G ∧
    (∀ χ ψ : G → ℂ, PaperCharacter χ → PaperCharacter ψ →
      (∑ g : G, χ g * ψ g) = if χ = ψ then (Fintype.card G : ℂ) else 0) ∧
    (∀ χ ψ : {χ : G → ℂ // PaperCharacter χ}, χ ≠ ψ →
      (∑ g : G, (χ.1 g).re * (ψ.1 g).re) = 0) ∧
    LinearIndependent ℝ
      (fun χ : {χ : G → ℂ // PaperCharacter χ} => fun g : G => (χ.1 g).re) ∧
    Submodule.span ℝ
      (Set.range
        (fun χ : {χ : G → ℂ // PaperCharacter χ} => fun g : G => (χ.1 g).re)) = ⊤

end Audit.A3914s9
