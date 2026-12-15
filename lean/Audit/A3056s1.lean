import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3056s1

structure FMod (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [moduleA : Module A carrier]
  [moduleK : Module K carrier]
  [scalarTower : IsScalarTower K A carrier]
  [finDim : FiniteDimensional K carrier]

instance instAddCommGroupCarrier {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    (M : FMod K A) : AddCommGroup M.carrier :=
  M.addCommGroup

instance instModuleACarrier {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    (M : FMod K A) : Module A M.carrier :=
  M.moduleA

instance instModuleKCarrier {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    (M : FMod K A) : Module K M.carrier :=
  M.moduleK

instance instIsScalarTowerCarrier {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    (M : FMod K A) : IsScalarTower K A M.carrier :=
  M.scalarTower

instance instFiniteDimensionalCarrier {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    (M : FMod K A) : FiniteDimensional K M.carrier :=
  M.finDim

def biprodObj {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    (M N : FMod K A) : FMod K A where
  carrier := M.carrier × N.carrier

def zeroObj {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    [FiniteDimensional K A] : FMod K A where
  carrier := Fin 0 → A

def IsIso {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    (M N : FMod K A) : Prop :=
  Nonempty (M.carrier ≃ₗ[A] N.carrier)

def IsExactSeq {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    {M P N : FMod K A} (f : M.carrier →ₗ[A] P.carrier)
    (g : P.carrier →ₗ[A] N.carrier) : Prop :=
  (∀ x, g (f x) = 0) ∧ ∀ p, g p = 0 → ∃ m, f m = p

def IsReplete {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    (S : Set (FMod K A)) : Prop :=
  ∀ {M N : FMod K A}, M ∈ S → IsIso M N → N ∈ S

def ClosedQuot {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    (S : Set (FMod K A)) : Prop :=
  ∀ {M N : FMod K A} (f : M.carrier →ₗ[A] N.carrier),
    Function.Surjective f → M ∈ S → N ∈ S

def ClosedExt {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    (S : Set (FMod K A)) : Prop :=
  ∀ {M P N : FMod K A} (f : M.carrier →ₗ[A] P.carrier)
    (g : P.carrier →ₗ[A] N.carrier),
    Function.Injective f → Function.Surjective g → IsExactSeq f g →
    M ∈ S → N ∈ S → P ∈ S

inductive GenPred {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    [FiniteDimensional K A] (W : Set (FMod K A)) : FMod K A → Prop
  | mem {M : FMod K A} : M ∈ W → GenPred W M
  | zero : GenPred W zeroObj
  | biprod {M N : FMod K A} :
      GenPred W M → GenPred W N → GenPred W (biprodObj M N)
  | quotient {M N : FMod K A} (f : M.carrier →ₗ[A] N.carrier)
      (hf : Function.Surjective f) : GenPred W M → GenPred W N

inductive FiltPred {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    (C : Set (FMod K A)) : FMod K A → Prop
  | mem {M : FMod K A} : M ∈ C → FiltPred C M
  | ext {M P N : FMod K A} (f : M.carrier →ₗ[A] P.carrier)
      (g : P.carrier →ₗ[A] N.carrier) (hf : Function.Injective f)
      (hg : Function.Surjective g) (hex : IsExactSeq f g) :
      FiltPred C M → FiltPred C N → FiltPred C P

def genSet {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    [FiniteDimensional K A] (W : Set (FMod K A)) : Set (FMod K A) :=
  {M | GenPred W M}

def filtSet {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    (C : Set (FMod K A)) : Set (FMod K A) :=
  {M | FiltPred C M}

def ClosedKernel {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    (W : Set (FMod K A)) : Prop :=
  ∀ {X Y : FMod K A} (f : X.carrier →ₗ[A] Y.carrier),
    X ∈ W → Y ∈ W → ∃ Z : FMod K A, Z ∈ W ∧
      ∃ g : Z.carrier →ₗ[A] X.carrier, Function.Injective g ∧
        (∀ z, f (g z) = 0) ∧ ∀ x, f x = 0 → ∃ z, g z = x

def ClosedCokernel {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    (W : Set (FMod K A)) : Prop :=
  ∀ {X Y : FMod K A} (f : X.carrier →ₗ[A] Y.carrier),
    X ∈ W → Y ∈ W → ∃ Z : FMod K A, Z ∈ W ∧
      ∃ q : Y.carrier →ₗ[A] Z.carrier, Function.Surjective q ∧
        (∀ x, q (f x) = 0) ∧ ∀ y, q y = 0 → ∃ x, f x = y

def IsWide {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    (W : Set (FMod K A)) : Prop :=
  IsReplete W ∧ ClosedExt W ∧ ClosedKernel W ∧ ClosedCokernel W

def IsTorsionClass {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    (T : Set (FMod K A)) : Prop :=
  IsReplete T ∧ ClosedQuot T ∧ ClosedExt T

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (A : Type) [Ring A] [Algebra K A]
    [FiniteDimensional K A] (W : Set (FMod K A)),
    IsWide W → IsTorsionClass (filtSet (genSet W))

end Audit.A3056s1
