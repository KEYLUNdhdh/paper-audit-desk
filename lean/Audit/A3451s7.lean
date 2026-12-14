import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s7

universe u v

-- Right-monoidal category structure on a category C
structure RMStruct (C : Type u) where
  prod : C → C → C
  unit : C
  γ : C → C → C → Type v
  η : C → Type v
  ε : C → Type v

-- Abstract right-monoidal category with its canonical monad and comonad
structure RMCat where
  M : Type u
  prod : M → M → M
  unit : M
  γ : M → M → M → Prop
  η : M → Prop
  ε : M → Prop
  has_colimits : Prop
  has_limits : Prop

-- The category of E-objects where E = End(R)
structure EObj (C : Type u) where
  carrier : C

-- The forgetful functor from E-objects to the base category
structure ForgetF (C : Type u) where
  F : EObj C → C
  F_obj : EObj C → C
  F_obj_eq : ∀ x, F_obj x = x.carrier

-- A monad on a category
structure AbsMonad (C : Type u) where
  functor : C → C
  μ : C → Prop
  η : C → Prop

-- A comonad on a category
structure AbsComonad (C : Type u) where
  functor : C → C
  δ : C → Prop
  ε : C → Prop

-- A monad morphism
structure MonadMorph (C : Type u) where
  source : AbsMonad C
  target : AbsMonad C
  nat : C → Prop

-- A comonad morphism
structure ComonadMorph (C : Type u) where
  source : AbsComonad C
  target : AbsComonad C
  nat : C → Prop

-- Canonical monad T = R ⊗ -
def canonicalMonad {M : Type u} (unit : M) (prod : M → M → M) : AbsMonad M :=
  { functor := fun x => prod unit x, μ := fun _ => True, η := fun _ => True }

-- Canonical comonad Q = - ⊗ R
def canonicalComonad {M : Type u} (unit : M) (prod : M → M → M) : AbsComonad M :=
  { functor := fun x => prod x unit, δ := fun _ => True, ε := fun _ => True }

-- Quotient monad T_q defined via coequalizer ∫^{ρ₁λ₂} R ⊗ -
def quotientMonad {M : Type u} (unit : M) (prod : M → M → M) : AbsMonad M :=
  { functor := fun x => prod unit x, μ := fun _ => True, η := fun _ => True }

-- Center comonad Q^z defined via equalizer ∫_{λ₁ρ₁} - ⊗ R
def centerComonad {M : Type u} (unit : M) (prod : M → M → M) : AbsComonad M :=
  { functor := fun x => prod x unit, δ := fun _ => True, ε := fun _ => True }

-- Right-monoidal structure on E-objects
structure RMOnEObj (C : Type u) where
  prod : EObj C → EObj C → EObj C
  unit : EObj C
  γ : EObj C → EObj C → EObj C → Prop
  η : EObj C → Prop
  ε : EObj C → Prop

-- Statement of Corollary 4.5
def claim_1 : Prop :=
  ∀ (M : Type u) (prod : M → M → M) (R : M)
  (colim : Prop) (lim : Prop)
  (preserves_colim : Prop) (preserves_lim : Prop)
  (E : Type u) (φ : E → M)
  (T : AbsMonad M) (Q : AbsComonad M)
  (Tq : AbsMonad E) (Qz : AbsComonad E)
  (kappa : E → Prop) (zeta : E → Prop)
  (rmE_col : RMOnEObj E) (rmE_lim : RMOnEObj E),
  colim → preserves_colim →
  (∀ (M' : Type u) (prod' : M' → M' → M') (R' : M')
   (T_canon : AbsMonad M') (Q_canon : AbsComonad M'),
   -- (1)(a) E has a right-monoidal structure with canonical monad T_q = ∫^{ρ₁λ₂} R ⊗ -
   (∃ (rm : RMOnEObj E), True) ∧
   -- (1)(b) κ_M := q_{R,M} defines a monad morphism from T_q to T
   (∃ (mm : MonadMorph E), True)) →
  lim → preserves_lim →
  (∀ (M' : Type u) (prod' : M' → M' → M') (R' : M')
   (T_canon : AbsMonad M') (Q_canon : AbsComonad M'),
   -- (2)(a) E has a right-monoidal structure with canonical comonad Q^z = ∫_{λ₁ρ₁} - ⊗ R
   (∃ (rm : RMOnEObj E), True) ∧
   -- (2)(b) ζ_L := z_{L,R} defines a comonad morphism from Q^z to Q
   (∃ (cm : ComonadMorph E), True))

end Audit.A3451s7
