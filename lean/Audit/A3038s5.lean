import Mathlib

set_option autoImplicit false

namespace Audit.A3038s5

def prodFinset {d : Nat} (Xfam : Fin d → Finset Nat) : Finset (Fin d → Nat) :=
  Fintype.piFinset Xfam

def xbarFinset {d : Nat} (Xfam : Fin d → Finset Nat) (T : Finset (Fin d)) :
    Finset (Fin d → Nat × Nat) :=
  (Fintype.piFinset fun i => (Xfam i) ×ˢ (Xfam i)).filter
    fun y => ∀ i, i ∉ T → (y i).2 = (y i).1

def projCard {d : Nat} (Xfam : Fin d → Finset Nat) (S : Finset (Fin d)) : Nat :=
  ((prodFinset Xfam).image fun x i => if i ∈ S then x i else 0).card

def hatEmpty {d : Nat} (Xfam : Fin d → Finset Nat) (S : Finset (Fin d))
    (barx : Fin d → Nat × Nat) : Finset (Fin d → Nat) :=
  (prodFinset Xfam).filter fun x =>
    (∀ i, i ∈ S → (x i = (barx i).1 ∨ x i = (barx i).2)) ∧
    (∀ i, i ∉ S → x i = (barx i).1)

def hatSet {d : Nat} (Xfam : Fin d → Finset Nat) (U T : Finset (Fin d))
    (barx : Fin d → Nat × Nat) : Set (Fin d → Nat × Nat) :=
  {y | y ∈ xbarFinset Xfam T ∧
    (∀ i, i ∈ U → i ∉ T → ((y i).1 = (barx i).1 ∨ (y i).1 = (barx i).2)) ∧
    (∀ i, ¬ (i ∈ U ∧ i ∉ T) → y i = barx i)}

def dFval {d : Nat} (Xfam : Fin d → Finset Nat) (S : Finset (Fin d))
    (F : (Fin d → Nat) → ZMod 2) (barx : Fin d → Nat × Nat) : ZMod 2 :=
  if (hatEmpty Xfam S barx).card = 2 ^ S.card then
    ∑ x ∈ hatEmpty Xfam S barx, F x
  else 0

def XbarPt {d : Nat} (Xfam : Fin d → Finset Nat) (T : Finset (Fin d)) : Type :=
  {y : Fin d → Nat × Nat // y ∈ xbarFinset Xfam T}

def GSset {d : Nat} (Xfam : Fin d → Finset Nat) (Zf : Finset (Fin d → Nat))
    (S : Finset (Fin d)) : Set (XbarPt Xfam S → ZMod 2) :=
  {g | ∃ F : (Fin d → Nat) → ZMod 2,
    ∀ pt : XbarPt Xfam S, g pt = dFval Xfam S F pt.1}

structure ARSData {d : Nat} (Xfam : Fin d → Finset Nat) where
  Grp : Finset (Fin d) → Type
  instGrp : ∀ T, AddCommGroup (Grp T)
  finGrp : ∀ T, Finite (Grp T)
  Y : ∀ T : Finset (Fin d), Set (Fin d → Nat × Nat)
  Y0 : ∀ T : Finset (Fin d), Set (Fin d → Nat × Nat)
  Fmap : ∀ T : Finset (Fin d), (Fin d → Nat × Nat) → Grp T
  hsub : ∀ T, Y0 T ⊆ Y T ∧ Y T ⊆ ↑(xbarFinset Xfam T)
  hker : ∀ T, ∀ y ∈ Y T, (letI := instGrp T; Fmap T y = 0) ↔ y ∈ Y0 T
  hYeq : ∀ U, U.Nonempty →
    Y U = {y | y ∈ xbarFinset Xfam U ∧
      ∀ T, T ⊂ U → ∀ z ∈ hatSet Xfam U T y, z ∈ Y0 T}
  hadd : ∀ (U : Finset (Fin d)) (s : Fin d), s ∈ U →
    ∀ x1 x2 x3, x1 ∈ Y U → x2 ∈ Y U → x3 ∈ Y U →
    (∀ i, i ≠ s → x1 i = x2 i ∧ x1 i = x3 i) →
    ∀ p1 p2 p3 : Nat, x1 s = (p1, p2) → x2 s = (p2, p3) → x3 s = (p1, p3) →
    (letI := instGrp U; Fmap U x1 + Fmap U x2 = Fmap U x3)

def badG {d : Nat} (Xfam : Fin d → Finset Nat) (S : Finset (Fin d))
    (a ε : Real) : Set (XbarPt Xfam S → ZMod 2) :=
  {g | g ∈ GSset Xfam (prodFinset Xfam) S ∧
    ∃ Zf : Finset (Fin d → Nat), Zf ⊆ prodFinset Xfam ∧
    ∃ F : (Fin d → Nat) → ZMod 2,
    ∃ Astr : ARSData Xfam,
    ∃ ZbarS : Set (Fin d → Nat × Nat), ZbarS ⊆ ↑(xbarFinset Xfam S) ∧
    (∃ pt : Fin d → Nat, ∀ x ∈ Zf, ∀ i, i ∉ S → x i = pt i) ∧
    (∀ T, T ⊆ S → (Nat.card (Astr.Grp T) : Real) ≤ a) ∧
    (∀ pt : XbarPt Xfam S, pt.1 ∈ ZbarS →
      hatEmpty Xfam S pt.1 ⊆ Zf ∧ dFval Xfam S F pt.1 = g pt) ∧
    ZbarS = {barx | barx ∈ xbarFinset Xfam S ∧
      ∀ T, T ⊂ S → ∃ y ∈ hatSet Xfam S T barx, y ∈ Astr.Y0 T} ∧
    (∀ x : Fin d → Nat, x ∈ Zf ↔ (fun i => (x i, x i)) ∈ Astr.Y0 ∅) ∧
    (((Zf.filter fun x => F x = 1).card : Real) >
      0.5 * (Zf.card : Real) + ε * (projCard Xfam S : Real) ∨
     ((Zf.filter fun x => F x = 1).card : Real) <
      0.5 * (Zf.card : Real) - ε * (projCard Xfam S : Real))}

def claim_1 : Prop :=
  ∃ A : Real, 0 < A ∧
    ∀ (d : Nat) (Xfam : Fin d → Finset Nat),
      (∀ i, (Xfam i).Nonempty) →
      (∀ i j, i ≠ j → Disjoint (Xfam i) (Xfam j)) →
      ∀ (S : Finset (Fin d)) (hS : S.Nonempty), 2 ≤ S.card →
      ∀ a ε : Real, 2 ≤ a → 0 < ε → ε < a⁻¹ →
        (Real.log ((S.inf' hS fun i => (Xfam i).card : Nat) : Real) ≥
          A * (6 : Real) ^ S.card * Real.log ε⁻¹) →
        ((Set.ncard (badG Xfam S a ε) : Real) /
          (Set.ncard (GSset Xfam (prodFinset Xfam) S) : Real) ≤
          Real.exp (- (projCard Xfam S : Real) *
            (((S.inf' hS fun i => (Xfam i).card : Nat) : Real) ^
              (-1 / 2 : Real))))

end Audit.A3038s5
