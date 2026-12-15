import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3048s5

def claim_1 : Prop :=
  ∀ (n : ℕ) (p : ℕ) (hp : Nat.Prime p) (hpn : p = 2 * n - 1),
    let G := ZMod p
    (∀ (X : Finset G)
      (hXne : X ≠ ∅)
      (hXproper : (X : Set G) ≠ Set.univ)
      (χ : G → ℂ)
      (hχ : ∀ g h : G, χ (g + h) = χ g * χ h)
      (hχunit : ∀ g : G, ‖χ g‖ = 1),
      X.sum χ ≠ 0) ∧
    (∀ (Q : G → ℂ)
      (hQidem : ∀ g : G, Q g * Q g = Q g)
      (hQsa : ∀ g : G, star (Q g) = Q g)
      (hQnotzero : ∃ g : G, Q g ≠ 0)
      (hQnotone : ∃ g : G, Q g ≠ 1),
      Submodule.span ℂ {f : G → ℂ | ∃ k : G, f = fun g => Q (g - k)} = ⊤)

end Audit.A3048s5
