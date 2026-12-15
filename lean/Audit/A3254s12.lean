import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s12

noncomputable def incidences {F : Type*} [Field F] (P : Finset (F × F)) (L : Finset (AffineSubspace F (F × F))) : ℕ := by
  classical
  exact ((P ×ˢ L).filter fun ql => ql.1 ∈ ql.2).card
noncomputable def pointSet (F : Type*) [Field F] (a c : ℤ) : Finset (F × F) := by
  classical
  exact (Finset.Icc (1 : ℤ) a ×ˢ Finset.Icc (1 : ℤ) (2 * a * c)).image fun ij => ((ij.1 : F), (ij.2 : F))
def lineOf {F : Type*} [Field F] (s t : F) : AffineSubspace F (F × F) :=
  AffineSubspace.mk' (0, t) (Submodule.span F ({(1, s)} : Set (F × F)))
noncomputable def lineSet (F : Type*) [Field F] (a c : ℤ) : Finset (AffineSubspace F (F × F)) := by
  classical
  exact (Finset.Icc (1 : ℤ) c ×ˢ Finset.Icc (1 : ℤ) (a * c)).image fun st => lineOf (st.1 : F) (st.2 : F)
def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] (a c : ℤ),
    (∀ p : ℕ, Nat.Prime p → CharP F p → 2 * a * c < (p : ℤ)) →
    ((pointSet F a c).card : ℤ) = 2 * a ^ 2 * c ∧
    ((lineSet F a c).card : ℤ) = a * c ^ 2 ∧
    (∀ l ∈ lineSet F a c, (((pointSet F a c : Set (F × F)) ∩ (l : Set (F × F))).ncard : ℤ) = a) ∧
    (incidences (pointSet F a c) (lineSet F a c) : ℤ) = a ^ 2 * c ^ 2

end Audit.A3254s12
