import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s56

def suppFin {k : ℕ} {F : Type*} [Zero F] [DecidableEq F] (v : Fin k → F) : Finset (Fin k) :=
  Finset.univ.filter (fun i => ¬ v i = 0)

def hw {k : ℕ} {F : Type*} [Zero F] [DecidableEq F] (v : Fin k → F) : ℕ :=
  (suppFin v).card

def IsCanonical {F : Type*} [Field F] [DecidableEq F] {k r d : ℕ}
    (P : Fin k ⊕ Fin (k / r) ⊕ Fin (d - 2) → Fin k → F) : Prop :=
  r ∣ k ∧ r < k ∧ 2 ≤ d ∧
  (∀ i, P (Sum.inl i) = fun j => if j = i then 1 else 0) ∧
  (∀ i, hw (P (Sum.inr (Sum.inl i))) = r) ∧
  (∀ i, hw (P (Sum.inr (Sum.inr i))) = k) ∧
  (Finset.univ.biUnion (fun i => suppFin (P (Sum.inr (Sum.inl i)))) = Finset.univ) ∧
  (∀ i j, i ≠ j → Disjoint (suppFin (P (Sum.inr (Sum.inl i)))) (suppFin (P (Sum.inr (Sum.inl j)))))

def IsSystematic {F : Type*} [Field F] [DecidableEq F] {k r d : ℕ}
    (P : Fin k ⊕ Fin (k / r) ⊕ Fin (d - 2) → Fin k → F) : Prop :=
  ∀ i, P (Sum.inl i) = fun j => if j = i then 1 else 0

def HasInformationLocality {F : Type*} [Field F] [DecidableEq F] {k r d : ℕ}
    (P : Fin k ⊕ Fin (k / r) ⊕ Fin (d - 2) → Fin k → F) : Prop :=
  ∀ i, ∃ (R : Finset (Fin k ⊕ Fin (k / r) ⊕ Fin (d - 2))) (coeff : (Fin k ⊕ Fin (k / r) ⊕ Fin (d - 2)) → F),
    R.card ≤ r ∧ P (Sum.inl i) = ∑ j ∈ R, coeff j • P j

def HasDistance {F : Type*} [Field F] [DecidableEq F] {k r d : ℕ}
    (P : Fin k ⊕ Fin (k / r) ⊕ Fin (d - 2) → Fin k → F) : Prop :=
  ∀ S : Finset (Fin k ⊕ Fin (k / r) ⊕ Fin (d - 2)),
    Module.finrank F (Submodule.span F (P '' ↑S)) ≤ k - 1 →
    S.card ≤ Fintype.card (Fin k ⊕ Fin (k / r) ⊕ Fin (d - 2)) - d

def IsPyramid {F : Type*} [Field F] [DecidableEq F] {k r d : ℕ}
    (P : Fin k ⊕ Fin (k / r) ⊕ Fin (d - 2) → Fin k → F) : Prop :=
  IsCanonical P ∧
  ∃ B : Fin (k / r) → Finset (Fin k),
    (∀ i, suppFin (P (Sum.inr (Sum.inl i))) = B i) ∧
    (∀ i, (B i).card = r) ∧
    (Finset.univ.biUnion B = Finset.univ) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i, suppFin (P (Sum.inr (Sum.inr i))) = Finset.univ)

def claim_1 : Prop :=
  (∀ {F : Type*} [Field F] [DecidableEq F] {k r d : ℕ}
      (P : Fin k ⊕ Fin (k / r) ⊕ Fin (d - 2) → Fin k → F),
      IsCanonical P → IsSystematic P ∧ HasInformationLocality P) ∧
  (∀ {k r d : ℕ}, r ∣ k → r < k → 2 ≤ d →
      ∃ P : Fin k ⊕ Fin (k / r) ⊕ Fin (d - 2) → Fin k → ℚ,
        IsPyramid P ∧ HasDistance P ∧
        Fintype.card (Fin k ⊕ Fin (k / r) ⊕ Fin (d - 2)) = k + k / r + d - 2) ∧
  (∀ {F : Type*} [Field F] [DecidableEq F] {k r d : ℕ}
      (P : Fin k ⊕ Fin (k / r) ⊕ Fin (d - 2) → Fin k → F),
      IsCanonical P → r < k →
      ∀ (i : Fin (k / r)) (j : Fin (d - 2)),
        P (Sum.inr (Sum.inl i)) ≠ P (Sum.inr (Sum.inr j)) ∧
        hw (P (Sum.inr (Sum.inl i))) ≠ hw (P (Sum.inr (Sum.inr j))))

end Audit.A3759s56
