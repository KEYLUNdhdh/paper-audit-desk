import Mathlib

set_option autoImplicit false

namespace Audit.A3254s16

def pointSet {F : Type*} [Field F] [DecidableEq F] (A : Finset F) (Ls : Finset (F × F)) : Finset (F × F × F) :=
  A ×ˢ Ls

def planeParamSet {F : Type*} [Field F] [DecidableEq F] (A : Finset F) (Ls : Finset (F × F)) : Finset (F × F × F) :=
  A ×ˢ Ls

def edgeSet {F : Type*} [Field F] [DecidableEq F] (A : Finset F) (Ls : Finset (F × F)) : Finset ((F × F × F) × (F × F × F)) :=
  ((A ×ˢ Ls) ×ˢ (A ×ˢ Ls)).filter (fun p => p.1.1 * p.1.2.1 + p.1.2.2 = p.2.1 * p.2.2.1 + p.2.2.2)

def incidPairSet {F : Type*} [Field F] [DecidableEq F] (A : Finset F) (Ls : Finset (F × F)) : Finset ((F × F × F) × (F × F × F)) :=
  ((pointSet A Ls) ×ˢ (planeParamSet A Ls)).filter (fun p => p.2.2.1 * p.1.1 + p.2.2.2 = p.2.1 * p.1.2.1 + p.1.2.2)

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [DecidableEq F] (A : Finset F) (Ls : Finset (F × F)) (a n : ℕ),
    A.card = a → Ls.card = n →
    (pointSet A Ls).card = a * n ∧
    (planeParamSet A Ls).card = a * n ∧
    (edgeSet A Ls).card = (incidPairSet A Ls).card

end Audit.A3254s16
