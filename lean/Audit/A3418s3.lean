import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3418s3

def IsSubspace (F : Type) [Field F] (V : Type) [AddCommGroup V] [Module F V]
    (S : Set V) : Prop :=
  ∃ B : Submodule F V, S = B

def BohrSpaceWith (F : Type) [Field F] (V : Type) [AddCommGroup V] [Module F V]
    (Γ : Submodule F (Module.Dual F V)) (S : Set V) : Prop :=
  S = {x : V | ∀ f ∈ Γ, f x = 0}

def BohrSpace (F : Type) [Field F] (V : Type) [AddCommGroup V] [Module F V]
    (S : Set V) : Prop :=
  ∃ Γ : Submodule F (Module.Dual F V), BohrSpaceWith F V Γ S

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F]
    (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (n : Nat) (hfinrank : Module.finrank F V = n),
    Module.finrank F V = n →
      (∀ (B : Submodule F V),
        ∃ Γ : Submodule F (Module.Dual F V), BohrSpaceWith F V Γ B) →
      ∀ (S : Set V),
        BohrSpace F V S ↔ IsSubspace F V S ∧
          (∀ (B : Submodule F V), B = S →
            ∃ Γ : Submodule F (Module.Dual F V),
              BohrSpaceWith F V Γ S ∧
              Nat.card S =
                (Fintype.card F) ^ (n - Module.finrank F Γ))

end Audit.A3418s3
