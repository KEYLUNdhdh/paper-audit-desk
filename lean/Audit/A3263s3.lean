import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3263s3

def Comm (G : Type) [Group G] (x y : G) : G :=
  x⁻¹ * y⁻¹ * x * y

def PresentedByD4 (G : Type) [Group G] : Prop :=
  ∃ x y : G,
    x ^ 2 = 1 ∧
    y ^ 4 = 1 ∧
    y * x = x * y ^ 3 ∧
    (∀ g : G, ∃ a b : ℕ, g = x ^ a * y ^ b)

def PresentedByQ (G : Type) [Group G] : Prop :=
  ∃ x y : G,
    x ^ 2 = y ^ 2 ∧
    x ^ 4 = 1 ∧
    y ^ 4 = 1 ∧
    y⁻¹ * x * y = x⁻¹ ∧
    (∀ g : G, ∃ a b : ℕ, g = x ^ a * y ^ b)

def PresentedByM (p : ℕ) (G : Type) [Group G] : Prop :=
  ∃ x y z : G,
    x ^ p = 1 ∧
    y ^ p = 1 ∧
    z ^ p = 1 ∧
    Comm G x z = 1 ∧
    Comm G x y = 1 ∧
    Comm G x y = z ∧
    (∀ g : G, ∃ a b c : ℕ, g = x ^ a * y ^ b * z ^ c)

def PresentedByM3 (p : ℕ) (G : Type) [Group G] : Prop :=
  ∃ x y : G,
    x ^ (p ^ 2) = 1 ∧
    y ^ p = 1 ∧
    y⁻¹ * x * y = x ^ (1 + p) ∧
    (∀ g : G, ∃ a b : ℕ, g = x ^ a * y ^ b)

def claim_1 : Prop :=
  ∀ p : ℕ, p.Prime →
    ∀ (G : Type) [Group G] [Fintype G],
      Nat.card G = p ^ 3 →
      (∃ a b : G, a * b ≠ b * a) →
      ((p = 2 →
          (PresentedByD4 G ∨ PresentedByQ G)) ∧
       (p ≠ 2 →
          (PresentedByM p G ∨ PresentedByM3 p G)))

end Audit.A3263s3
