import Mathlib

set_option autoImplicit false

namespace Audit.A3307s71

open Filter

def rightShiftSet (G : Type) [Group G] (A : Set G) (g : G) : Set G :=
  {h | h * g ∈ A}

def leftShiftSet (G : Type) [Group G] (A : Set G) (g : G) : Set G :=
  {h | g * h ∈ A}

def ultraRightShiftSet (G : Type) [Group G] (A : Set G) (p : Ultrafilter G) : Set G :=
  {g | leftShiftSet G A g ∈ p}

def claim_1 : Prop :=
  ∀ (G : Type) [Group G] (A : Set G) (g : G),
    rightShiftSet G A g = ultraRightShiftSet G A (pure g)

end Audit.A3307s71
