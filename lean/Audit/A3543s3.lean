import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s3

def IsSerreSubcategory {𝒜 : Type} (SubObj QuotObj ExtRel : 𝒜 → 𝒜 → Prop)
    (Y : Set 𝒜) : Prop :=
  (∀ a ∈ Y, ∀ b : 𝒜, SubObj b a → b ∈ Y) ∧
  (∀ a ∈ Y, ∀ b : 𝒜, QuotObj a b → b ∈ Y) ∧
  (∀ a ∈ Y, ∀ b ∈ Y, ∀ c : 𝒜, ExtRel a b → c ∈ Y)

def RightOrthogonal {𝒜 : Type} (HomZero Ext1 : 𝒜 → 𝒜 → Prop)
    (Y : Set 𝒜) : Set 𝒜 :=
  {a : 𝒜 | ∀ y ∈ Y, HomZero y a ∧ Ext1 y a}

def LeftOrthogonal {𝒜 : Type} (HomZero Ext1 : 𝒜 → 𝒜 → Prop)
    (Y : Set 𝒜) : Set 𝒜 :=
  {a : 𝒜 | ∀ y ∈ Y, HomZero a y ∧ Ext1 a y}

def IsRightAdjoint {𝒜 Q : Type} (Hom : 𝒜 → 𝒜 → Type) (HomQ : Q → Q → Type)
    (F : 𝒜 → Q) (G : Q → 𝒜) : Prop :=
  ∀ (a : 𝒜) (q : Q), Nonempty (HomQ (F a) q ≃ Hom a (G q))

def IsLeftAdjoint {𝒜 Q : Type} (Hom : 𝒜 → 𝒜 → Type) (HomQ : Q → Q → Type)
    (G : Q → 𝒜) (F : 𝒜 → Q) : Prop :=
  ∀ (q : Q) (a : 𝒜), Nonempty (Hom a (G q) ≃ HomQ (F a) q)

def FullyFaithfulOn {𝒜 Q : Type} (Hom : 𝒜 → 𝒜 → Type) (HomQ : Q → Q → Type)
    (S : Set 𝒜) (F : 𝒜 → Q) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, Nonempty (Hom a b ≃ HomQ (F a) (F b))

def IsEquivalenceOn {𝒜 Q : Type} (S : Set 𝒜) (F : 𝒜 → Q) : Prop :=
  Function.Bijective (fun x : {x : 𝒜 // x ∈ S} => F x.1)

def QuasiInverseOn {𝒜 Q : Type} (Hom : 𝒜 → 𝒜 → Type) (HomQ : Q → Q → Type)
    (S : Set 𝒜) (F : 𝒜 → Q) (G : Q → 𝒜) : Prop :=
  IsRightAdjoint Hom HomQ F G ∧
  (∀ a ∈ S, G (F a) = a) ∧
  (∀ q : Q, ∃ a ∈ S, F a = q)

def claim_1 : Prop :=
  ∀ (𝒜 Q : Type) (Hom : 𝒜 → 𝒜 → Type) (HomQ : Q → Q → Type)
    (HomZero Ext1 SubObj QuotObj ExtRel : 𝒜 → 𝒜 → Prop)
    (Y : Set 𝒜) (jStar : 𝒜 → Q),
    IsSerreSubcategory SubObj QuotObj ExtRel Y →
    (FullyFaithfulOn Hom HomQ (RightOrthogonal HomZero Ext1 Y) jStar ∧
     FullyFaithfulOn Hom HomQ (LeftOrthogonal HomZero Ext1 Y) jStar) ∧
    ((IsEquivalenceOn (RightOrthogonal HomZero Ext1 Y) jStar ↔
       ∃ jUnd : Q → 𝒜, IsRightAdjoint Hom HomQ jStar jUnd) ∧
     ((∃ jUnd : Q → 𝒜, IsRightAdjoint Hom HomQ jStar jUnd) →
       ∃ jUnd : Q → 𝒜,
         QuasiInverseOn Hom HomQ (RightOrthogonal HomZero Ext1 Y) jStar jUnd)) ∧
    ((IsEquivalenceOn (LeftOrthogonal HomZero Ext1 Y) jStar ↔
       ∃ jBang : Q → 𝒜, IsLeftAdjoint Hom HomQ jBang jStar) ∧
     ((∃ jBang : Q → 𝒜, IsLeftAdjoint Hom HomQ jBang jStar) →
       ∃ jBang : Q → 𝒜,
         (IsLeftAdjoint Hom HomQ jBang jStar) ∧
         (∀ a ∈ LeftOrthogonal HomZero Ext1 Y, jBang (jStar a) = a) ∧
         (∀ q : Q, ∃ a ∈ LeftOrthogonal HomZero Ext1 Y, jStar a = q)))

end Audit.A3543s3
