import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s27

def suppOf {m : ℕ} {F : Type} [DecidableEq F] [Zero F] (v : Fin m → F) : Finset (Fin m) :=
  Finset.univ.filter (fun i => v i ≠ 0)

def wtOf {m : ℕ} {F : Type} [DecidableEq F] [Zero F] (v : Fin m → F) : ℕ :=
  (suppOf v).card

def HasLocAt {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {F : Type} [Field F]
    (pts : ι → Fin k → F) (i : ι) (r : ℕ) : Prop :=
  ∃ R : Finset ι, ∃ coeff : ι → F,
    R.card = r ∧ i ∉ R ∧ pts i = ∑ j ∈ R, coeff j • pts j

def LocEquals {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {F : Type} [Field F]
    (pts : ι → Fin k → F) (i : ι) (r : ℕ) : Prop :=
  HasLocAt pts i r ∧ ∀ s : ℕ, s < r → ¬ HasLocAt pts i s

def basisVec {k : ℕ} {F : Type} [Field F] [DecidableEq F] (i : Fin k) : Fin k → F :=
  fun j => if j = i then 1 else 0

def allPts {k h : ℕ} {F : Type} [Field F] [DecidableEq F]
    (cpar : Fin h → Fin k → F) : Fin k ⊕ Fin h → Fin k → F :=
  fun x => match x with
    | Sum.inl i => basisVec i
    | Sum.inr j => cpar j

def claim_1 : Prop :=
  ∀ (k h : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (cpar : Fin h → Fin k → F) (Gamma : Fin h → Finset (Fin k)),
    (∀ j : Fin h, suppOf (cpar j) = Gamma j) →
    ∀ j : Fin h,
      (∃ r ≤ wtOf (cpar j), LocEquals (allPts cpar) (Sum.inr j) r) ∧
      wtOf (cpar j) = (Gamma j).card

end Audit.A3759s27
