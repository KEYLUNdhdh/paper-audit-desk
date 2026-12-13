import Mathlib

set_option autoImplicit false

namespace Audit.A3021s1

def IsSimpleLieProp (G : Type*) [LieRing G] [LieAlgebra ℂ G] : Prop :=
  ∀ I : LieSubalgebra ℂ G,
    (∀ x ∈ I, ∀ y : G, ⁅y, x⁆ ∈ I) → I = ⊥ ∨ I = ⊤

def IsCartanProp (G : Type*) [LieRing G] [LieAlgebra ℂ G]
    (H : LieSubalgebra ℂ G) : Prop :=
  (∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) ∧
    ∀ x : G, (∀ y ∈ H, ⁅x, y⁆ ∈ H) → x ∈ H

def IsBilinearSymmInvariantProp (G : Type*) [LieRing G] [LieAlgebra ℂ G]
    (B : G → G → ℂ) : Prop :=
  (∀ x y z : G, B (x + y) z = B x z + B y z) ∧
  (∀ x y z : G, B x (y + z) = B x y + B x z) ∧
  (∀ (c : ℂ) (x y : G), B (c • x) y = c * B x y) ∧
  (∀ (c : ℂ) (x y : G), B x (c • y) = c * B x y) ∧
  (∀ x y : G, B x y = B y x) ∧
  ∀ x y z : G, B ⁅x, y⁆ z = B x ⁅y, z⁆

def IsNondegenerateProp (G : Type*) [AddCommGroup G] [Module ℂ G]
    (B : G → G → ℂ) : Prop :=
  ∀ x : G, (∀ y : G, B x y = 0) → x = 0

def IsAntiLinearInvolutionProp (G : Type*) [AddCommGroup G] [Module ℂ G]
    (ω : G → G) : Prop :=
  (∀ x y : G, ω (x + y) = ω x + ω y) ∧
  (∀ (c : ℂ) (x : G), ω (c • x) = (starRingEnd ℂ c) • ω x) ∧
  Function.Bijective ω ∧
  ∀ x : G, ω (ω x) = x

def claim_1 : Prop :=
  ∀ (G : Type*) [LieRing G] [LieAlgebra ℂ G] [FiniteDimensional ℂ G]
    [Nontrivial G],
    IsSimpleLieProp G →
    ∀ (H : LieSubalgebra ℂ G),
      IsCartanProp G H →
      ∀ (B : G → G → ℂ),
        IsBilinearSymmInvariantProp G B →
        IsNondegenerateProp G B →
        ∀ θ : G,
          B θ θ = 2 →
          ∀ (ι : Type*) [Fintype ι]
            (e f hh : ι → G) (ω₀ : G → G),
            IsAntiLinearInvolutionProp G ω₀ →
            (∀ i : ι, ω₀ (e i) = -f i) →
            (∀ i : ι, ω₀ (f i) = -e i) →
            (∀ i : ι, ω₀ (hh i) = -hh i) →
            ∀ x y : G,
              starRingEnd ℂ (B (ω₀ x) (ω₀ y)) = B x y

end Audit.A3021s1
