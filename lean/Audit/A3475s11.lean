import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s11

def claim_1 : Prop :=
  ∀ (F : Type) [Fintype F] [Field F] (n : ℕ) (q : ℕ)
    (φ ψ : F → F) (g h : F → F),
    (∀ x y : F, φ (x + y) = φ x + φ y) →
    (∀ x y : F, ψ (x + y) = ψ x + ψ y) →
    (∀ x : F, x ∈ Set.range ψ → h x ≠ 0) →
    let f : F → F := fun x => h (ψ x) * φ x + g (ψ x)
    let k : F → F := fun x => h x * φ x + ψ (g x)
    (Function.Bijective f ↔
      ((∀ x : F, φ x = 0 → ψ x = 0) ∧
       (∀ x : F, ψ x = 0 → φ x = 0) ∧
       (∀ x y : F, x ∈ Set.range ψ → y ∈ Set.range ψ →
          k x = k y → x = y) ∧
       (∀ z : F, z ∈ Set.range ψ → ∃ x : F,
          x ∈ Set.range ψ ∧ k x = z)))

end Audit.A3475s11
